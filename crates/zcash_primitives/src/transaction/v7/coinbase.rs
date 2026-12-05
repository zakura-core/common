//! The ZIP 248 coinbase bundle.

use alloc::vec::Vec;
use core::fmt;
use corez::io::{self, Read, Write};

use blake2b_simd::Hash as Blake2bHash;
use zcash_protocol::{
    consensus::BlockHeight,
    encoding::{CompactSize, MAX_COMPACT_SIZE, Vector},
    value::Zatoshis,
};

use super::digest::hasher;
use crate::encoding::{ReadBytesExt, WriteBytesExt};

/// The ZIP 235 contribution is 60% of gross fees, rounded down to whole zatoshis.
pub(crate) fn nsm_fee_contribution(fees: Zatoshis) -> Zatoshis {
    // Six times MAX_MONEY fits in u64, and the contribution is at most the gross fees.
    Zatoshis::const_from_u64(fees.into_u64() * 6 / 10)
}

/// T.3.1 `coinbase_effects_digest`.
const COINBASE_PERSONALIZATION: &[u8; 16] = b"ZTxIdCoinbasHash";

/// The maximum length of `coinbaseData`.
pub const MAX_COINBASE_DATA_LEN: usize = 94;

/// A ZIP 248 lockbox identifier, which keys a coinbase bundle's lockbox deposits.
///
/// Encoded as a `compactSize`, so every value is at most [`MAX_COMPACT_SIZE`]. Decoding
/// accepts any such identifier, as ZIP 248 requires of parsers; that it is assigned in the Lockbox Identifier
/// Registry is a consensus rule, which
/// [`TransactionData::check_v7_transaction_rules`](crate::transaction::TransactionData::check_v7_transaction_rules)
/// checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LockboxId(u32);

impl LockboxId {
    /// The Deferred Dev Fund Lockbox of ZIP 2001, recipient identifier `DEFERRED_POOL`.
    pub const DEFERRED_POOL: Self = Self(0);
    /// The Future Dev and Legal Defense Fund Lockbox of ZIP 1018, recipient identifier
    /// `FDLDF_POOL`. It is assigned whether or not ZIP 1018 activates.
    pub const FDLDF_POOL: Self = Self(1);

    /// Constructs a lockbox identifier, or returns `None` if `id` is above
    /// [`MAX_COMPACT_SIZE`], which the `compactSize` reader rejects.
    pub const fn new(id: u32) -> Option<Self> {
        if id <= MAX_COMPACT_SIZE {
            Some(Self(id))
        } else {
            None
        }
    }

    /// Returns the value of this lockbox identifier.
    pub const fn id(self) -> u32 {
        self.0
    }

    /// Returns whether the Lockbox Identifier Registry assigns this identifier.
    pub(crate) fn is_assigned(self) -> bool {
        self <= Self::FDLDF_POOL
    }
}

/// The part of a block subsidy that funding streams deposit into one lockbox.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LockboxDeposit {
    /// The lockbox that receives the deposit.
    pub lockbox_id: LockboxId,
    /// The value deposited, which is not zero.
    pub value: Zatoshis,
}

/// A miner's signal on one subject of a poll.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MinerSignal {
    /// The subject of the signal.
    pub signal_code: u8,
    /// The miner's level of support for the subject.
    pub level_of_support: u8,
}

/// The signals a miner gives in response to one poll.
///
/// Consensus assigns no meaning to the signals beyond their encoding rules; the Miner
/// Sentiment Polling draft ZIP specifies their use.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinerPoll {
    signals: Vec<MinerSignal>,
    poll_digest: [u8; 16],
}

impl MinerPoll {
    /// Constructs a poll response from signals in strictly ascending order of
    /// `signal_code`, which implies there are at most 256.
    pub fn new(signals: Vec<MinerSignal>, poll_digest: [u8; 16]) -> Result<Self, CoinbaseError> {
        validate_signal_codes(signals.iter().map(|s| s.signal_code))?;
        Ok(Self {
            signals,
            poll_digest,
        })
    }

    /// Returns the signals, in ascending order of `signal_code`.
    pub fn signals(&self) -> &[MinerSignal] {
        &self.signals
    }

    /// Returns the digest identifying the poll that the signals respond to.
    pub fn poll_digest(&self) -> &[u8; 16] {
        &self.poll_digest
    }
}

/// A violation of the coinbase bundle's encoding or bundle-local rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum CoinbaseError {
    /// `blockHeight` is zero.
    BlockHeightOutOfRange,
    /// The lockbox deposits total more than `blockSubsidy`.
    LockboxExceedsSubsidy,
    /// The lockbox deposits are not in strictly ascending order of lockbox identifier.
    UnorderedLockboxDeposits,
    /// A lockbox deposit has zero value; it is encoded by omitting the deposit instead.
    ZeroLockboxDeposit,
    /// `coinbaseData` is longer than [`MAX_COINBASE_DATA_LEN`] bytes.
    CoinbaseDataTooLong,
    /// The signals are not in strictly ascending order of `signal_code`.
    UnorderedMinerSignals,
    /// A poll response has no signals; it is encoded by omitting the poll instead.
    EmptyMinerPoll,
}

impl fmt::Display for CoinbaseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BlockHeightOutOfRange => write!(f, "coinbase blockHeight is out of range"),
            Self::LockboxExceedsSubsidy => {
                write!(f, "coinbase lockbox deposits exceed its blockSubsidy")
            }
            Self::UnorderedLockboxDeposits => write!(
                f,
                "lockbox deposits are not in strictly ascending order of lockbox identifier"
            ),
            Self::ZeroLockboxDeposit => write!(f, "a lockbox deposit has zero value"),
            Self::CoinbaseDataTooLong => write!(
                f,
                "coinbaseData is longer than {MAX_COINBASE_DATA_LEN} bytes"
            ),
            Self::UnorderedMinerSignals => {
                write!(f, "miner signals are not in strictly ascending order")
            }
            Self::EmptyMinerPoll => write!(f, "a miner poll response needs at least one signal"),
        }
    }
}

impl core::error::Error for CoinbaseError {}

/// The effecting data of a coinbase bundle, whose presence makes a v7 transaction a
/// coinbase transaction.
///
/// It replaces the coinbase input of earlier transaction versions, and carries the block
/// height that input encoded. A coinbase bundle has no authorizing data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoinbaseBundle {
    block_height: BlockHeight,
    block_subsidy: Zatoshis,
    lockbox_deposits: Vec<LockboxDeposit>,
    coinbase_data: Vec<u8>,
    miner_poll: Option<MinerPoll>,
}

impl CoinbaseBundle {
    /// Constructs a coinbase bundle, checking the ZIP 248 rules on its fields: the lockbox
    /// deposits are in strictly ascending order of lockbox identifier, none is zero, and
    /// they total at most the block subsidy.
    ///
    /// Whether the fields match the block that contains the transaction is checked by
    /// consensus, not here.
    pub fn new(
        block_height: BlockHeight,
        block_subsidy: Zatoshis,
        lockbox_deposits: Vec<LockboxDeposit>,
        coinbase_data: Vec<u8>,
        miner_poll: Option<MinerPoll>,
    ) -> Result<Self, CoinbaseError> {
        validate_fields(
            block_height,
            block_subsidy,
            &lockbox_deposits,
            coinbase_data.len(),
        )?;
        Ok(Self {
            block_height,
            block_subsidy,
            lockbox_deposits,
            coinbase_data,
            miner_poll,
        })
    }

    /// Returns the height of the block in which the transaction is mined.
    pub fn block_height(&self) -> BlockHeight {
        self.block_height
    }

    /// Returns the block subsidy for that block.
    pub fn block_subsidy(&self) -> Zatoshis {
        self.block_subsidy
    }

    /// Returns the parts of the block subsidy deposited into lockboxes, in strictly
    /// ascending order of lockbox identifier.
    pub fn lockbox_deposits(&self) -> &[LockboxDeposit] {
        &self.lockbox_deposits
    }

    /// Returns the total of the lockbox deposits.
    pub(crate) fn lockbox_total(&self) -> Zatoshis {
        lockbox_total(&self.lockbox_deposits)
            .expect("the deposits total at most the block subsidy, which is a valid amount")
    }

    /// Returns the data chosen by the miner.
    pub fn coinbase_data(&self) -> &[u8] {
        &self.coinbase_data
    }

    /// Returns the miner's response to a poll, if any.
    pub fn miner_poll(&self) -> Option<&MinerPoll> {
        self.miner_poll.as_ref()
    }

    /// Reads and validates a typed coinbase bundle.
    pub(crate) fn read(reader: &mut &[u8]) -> io::Result<Self> {
        let mut raw_deposits = Vec::new();
        let fields = EncodedCoinbase::read(reader, |id, value| raw_deposits.push((id, value)))?;
        if fields.poll_digest.is_some() {
            validate_signal_codes(fields.signals.iter().map(|s| s[0])).map_err(invalid)?;
        }
        let block_height = fields.block_height.into();
        let block_subsidy = amount(fields.block_subsidy)?;
        let lockbox_deposits = raw_deposits
            .into_iter()
            .map(|(id, value)| {
                Ok(LockboxDeposit {
                    lockbox_id: LockboxId(id),
                    value: amount(value)?,
                })
            })
            .collect::<io::Result<Vec<_>>>()?;
        validate_fields(
            block_height,
            block_subsidy,
            &lockbox_deposits,
            fields.coinbase_data.len(),
        )
        .map_err(invalid)?;
        Ok(Self {
            block_height,
            block_subsidy,
            lockbox_deposits,
            coinbase_data: fields.coinbase_data.to_vec(),
            miner_poll: fields.poll_digest.map(|poll_digest| MinerPoll {
                signals: fields
                    .signals
                    .iter()
                    .map(|&[signal_code, level_of_support]| MinerSignal {
                        signal_code,
                        level_of_support,
                    })
                    .collect(),
                poll_digest,
            }),
        })
    }

    /// Writes the coinbase effecting data.
    pub(crate) fn write<W: Write>(&self, mut writer: W) -> io::Result<()> {
        writer.write_u32_le(self.block_height.into())?;
        writer.write_u64_le(self.block_subsidy.into_u64())?;
        Vector::write(&mut writer, &self.lockbox_deposits, |w, d| {
            let id = usize::try_from(d.lockbox_id.0)
                .expect("lockbox identifiers are u32 values, which fit in usize");
            CompactSize::write(&mut *w, id)?;
            w.write_u64_le(d.value.into_u64())
        })?;
        Vector::write(&mut writer, &self.coinbase_data, |w, b| w.write_all(&[*b]))?;
        match &self.miner_poll {
            None => CompactSize::write(&mut writer, 0),
            Some(poll) => {
                Vector::write(&mut writer, &poll.signals, |w, s| {
                    w.write_all(&[s.signal_code, s.level_of_support])
                })?;
                writer.write_all(&poll.poll_digest)
            }
        }
    }

    /// T.3.1: `coinbase_effects_digest`, which hashes the fields in their encoding.
    pub(crate) fn effects_digest(&self) -> Blake2bHash {
        let mut h = hasher(COINBASE_PERSONALIZATION);
        self.write(&mut h)
            .expect("writing to a hash state cannot fail");
        h.finalize()
    }
}

/// The fields needed to delimit a coinbase payload, before consensus checks.
struct EncodedCoinbase<'a> {
    block_height: u32,
    block_subsidy: u64,
    coinbase_data: &'a [u8],
    signals: &'a [[u8; 2]],
    poll_digest: Option<[u8; 16]>,
}

impl<'a> EncodedCoinbase<'a> {
    /// Reads the fields, passing the identifier and value of each lockbox deposit to
    /// `deposit` as it is read.
    fn read(reader: &mut &'a [u8], mut deposit: impl FnMut(u32, u64)) -> io::Result<Self> {
        let block_height = reader.read_u32_le()?;
        let block_subsidy = reader.read_u64_le()?;
        let deposits: usize = CompactSize::read_t(&mut *reader)?;
        for _ in 0..deposits {
            let id = CompactSize::read_t(&mut *reader)?;
            let value = reader.read_u64_le()?;
            deposit(id, value);
        }
        let data_len = CompactSize::read_t(&mut *reader)?;
        let coinbase_data = reader
            .split_off(..data_len)
            .ok_or(io::ErrorKind::UnexpectedEof)?;
        let count = CompactSize::read_t::<_, usize>(&mut *reader)?;
        let signal_len = count.checked_mul(2).ok_or(io::ErrorKind::InvalidInput)?;
        let signal_bytes = reader
            .split_off(..signal_len)
            .ok_or(io::ErrorKind::UnexpectedEof)?;
        let (signals, _) = signal_bytes.as_chunks::<2>();
        let poll_digest = if signals.is_empty() {
            None
        } else {
            let mut digest = [0; 16];
            reader.read_exact(&mut digest)?;
            Some(digest)
        };
        Ok(Self {
            block_height,
            block_subsidy,
            coinbase_data,
            signals,
            poll_digest,
        })
    }
}

/// T.3.1 hashes the canonical wire fields, including both CompactSize prefixes.
pub(super) fn encoded_effects_digest(reader: &mut &[u8]) -> io::Result<Blake2bHash> {
    let bytes = *reader;
    EncodedCoinbase::read(&mut *reader, |_, _| ())?;
    let mut h = hasher(COINBASE_PERSONALIZATION);
    h.write_all(&bytes[..bytes.len() - reader.len()])?;
    Ok(h.finalize())
}

fn validate_signal_codes(codes: impl ExactSizeIterator<Item = u8>) -> Result<(), CoinbaseError> {
    if codes.len() == 0 {
        return Err(CoinbaseError::EmptyMinerPoll);
    }
    if !codes.is_sorted_by(|a, b| a < b) {
        return Err(CoinbaseError::UnorderedMinerSignals);
    }
    Ok(())
}

fn validate_fields(
    block_height: BlockHeight,
    block_subsidy: Zatoshis,
    lockbox_deposits: &[LockboxDeposit],
    data_len: usize,
) -> Result<(), CoinbaseError> {
    if u32::from(block_height) == 0 {
        return Err(CoinbaseError::BlockHeightOutOfRange);
    }
    if !lockbox_deposits.is_sorted_by(|a, b| a.lockbox_id < b.lockbox_id) {
        return Err(CoinbaseError::UnorderedLockboxDeposits);
    }
    if lockbox_deposits.iter().any(|d| d.value.is_zero()) {
        return Err(CoinbaseError::ZeroLockboxDeposit);
    }
    if lockbox_total(lockbox_deposits).is_none_or(|total| total > block_subsidy) {
        return Err(CoinbaseError::LockboxExceedsSubsidy);
    }
    if data_len > MAX_COINBASE_DATA_LEN {
        return Err(CoinbaseError::CoinbaseDataTooLong);
    }
    Ok(())
}

/// Returns the total of `deposits`, or `None` if it exceeds `MAX_MONEY`.
fn lockbox_total(deposits: &[LockboxDeposit]) -> Option<Zatoshis> {
    deposits.iter().map(|d| d.value).sum()
}

fn amount(value: u64) -> io::Result<Zatoshis> {
    Zatoshis::from_u64(value)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "coinbase value is out of range"))
}

fn invalid(error: CoinbaseError) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error)
}

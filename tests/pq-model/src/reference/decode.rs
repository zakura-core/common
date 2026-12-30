//! A reader of the wire encoding. It checks only what an encoding must have to stand for
//! some [`Transaction`]; [`Transaction::broken_rules`] checks the rest.

use super::*;

/// The largest number that a compact size may hold.
const MAX_SIZE: usize = 0x0200_0000;

/// Why bytes stand for no transaction of this model.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(feature = "histories", derive(serde::Serialize))]
pub enum Malformed {
    /// It has no PQ shielded bundle, so other code decides about it.
    OutOfScope,
    Version,
    Truncated,
    TrailingBytes,
    /// A size that is not in its shortest form, or is too large.
    Size,
    /// A map that is out of order, or that does not match the others.
    Maps,
    ZeroDelta,
    /// A bundle that no PQ shielded transaction has.
    ForeignBundle,
    MissingAuthorization,
    Tag,
    SighashInfo,
    PqScheme,
    EmptyTransparent,
    /// A withdrawal is not a root and two nullifiers.
    WithdrawalLength,
}

use Malformed::*;

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], Malformed> {
        let (head, rest) = self.0.split_at_checked(n).ok_or(Truncated)?;
        self.0 = rest;
        Ok(head)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], Malformed> {
        Ok(self.take(N)?.try_into().expect("it took this many"))
    }

    fn u32(&mut self) -> Result<u32, Malformed> {
        self.array().map(u32::from_le_bytes)
    }

    fn i64(&mut self) -> Result<i64, Malformed> {
        self.array().map(i64::from_le_bytes)
    }

    fn size(&mut self) -> Result<usize, Malformed> {
        let [first] = self.array()?;
        let (n, least) = match first {
            0xfd => (u64::from(u16::from_le_bytes(self.array()?)), 0xfd),
            0xfe => (u64::from(self.u32()?), 0x1_0000),
            0xff => (u64::from_le_bytes(self.array()?), 0x1_0000_0000),
            byte => (u64::from(byte), 0),
        };
        let n = usize::try_from(n).map_err(|_| Size)?;
        match n as u64 >= least && n <= MAX_SIZE {
            true => Ok(n),
            false => Err(Size),
        }
    }

    fn prefixed(&mut self) -> Result<Vec<u8>, Malformed> {
        let n = self.size()?;
        Ok(self.take(n)?.to_vec())
    }

    fn id(&mut self) -> Result<Id, Malformed> {
        Ok((self.size()? as u32, self.size()? as u32))
    }

    /// Reads a counted list. A count past the end fails at its first missing item.
    fn list<T>(
        &mut self,
        mut item: impl FnMut(&mut Self) -> Result<T, Malformed>,
    ) -> Result<Vec<T>, Malformed> {
        let count = self.size()?;
        (0..count).map(|_| item(self)).collect()
    }

    fn end(self) -> Result<(), Malformed> {
        match self.0 {
            [] => Ok(()),
            _ => Err(TrailingBytes),
        }
    }
}

/// Whether the types of a map are in strictly increasing order.
fn ordered(ids: &[Id]) -> bool {
    ids.windows(2).all(|pair| pair[0].0 < pair[1].0)
}

impl Transaction {
    pub fn decode(bytes: &[u8]) -> Result<Self, Malformed> {
        Self::decode_with_tags(bytes, |tag| match tag {
            1 => Ok(false),
            3 => Ok(true),
            _ => Err(Tag),
        })
    }

    pub(crate) fn decode_with_tags(
        bytes: &[u8],
        is_key_switch: fn(u8) -> Result<bool, Malformed>,
    ) -> Result<Self, Malformed> {
        let mut r = Reader(bytes);
        if r.u32()? != V7_HEADER || r.u32()? != V7_VERSION_GROUP {
            return Err(Version);
        }
        let (branch, expiry) = (r.u32()?, r.u32()?);
        if branch == 0 {
            return Err(Version);
        }
        let deltas = r.list(|r| Ok((r.id()?, r.i64()?)))?;
        let entry = |r: &mut Reader<'_>| Ok((r.id()?, r.prefixed()?));
        let effects: Vec<(Id, Vec<u8>)> = r.list(entry)?;
        let auth: Vec<(Id, Vec<u8>)> = r.list(entry)?;
        r.end()?;

        let maps = [
            deltas.iter().map(|entry| entry.0).collect::<Vec<_>>(),
            effects.iter().map(|entry| entry.0).collect(),
            auth.iter().map(|entry| entry.0).collect(),
        ];
        if deltas.iter().any(|(_, value)| *value == 0) {
            return Err(ZeroDelta);
        }
        let variants_agree = (maps.iter().flatten())
            .all(|id| (maps.iter().flatten()).all(|other| id.0 != other.0 || id.1 == other.1));
        let paired = maps[2].iter().all(|id| maps[1].contains(id));
        if !maps.iter().all(|map| ordered(map)) || !variants_agree || !paired {
            return Err(Maps);
        }
        if !(maps.iter().flatten()).any(|id| [SAPLING, ORCHARD, IRONWOOD].contains(id)) {
            return Err(OutOfScope);
        }

        let mut tx = Self {
            branch,
            expiry,
            deltas,
            transparent: None,
            sapling: None,
            orchard: None,
            ironwood: None,
        };
        for (id, bytes) in &effects {
            let auth = auth.iter().find(|entry| entry.0 == *id);
            let auth = auth.map(|(_, bytes)| Reader(bytes));
            let effects = Reader(bytes);
            match *id {
                TRANSPARENT => tx.transparent = Some(transparent(effects, auth)?),
                SAPLING => tx.sapling = Some(sapling(effects, auth.ok_or(MissingAuthorization)?)?),
                ORCHARD => tx.orchard = Some(orchard(effects, auth.ok_or(MissingAuthorization)?)?),
                IRONWOOD => {
                    tx.ironwood = Some(ironwood(
                        effects,
                        auth.ok_or(MissingAuthorization)?,
                        is_key_switch,
                    )?);
                }
                _ => return Err(ForeignBundle),
            }
        }
        Ok(tx)
    }
}

fn transparent(mut r: Reader<'_>, auth: Option<Reader<'_>>) -> Result<Transparent, Malformed> {
    let input = |r: &mut Reader<'_>| {
        Ok(Input {
            prevout: r.array()?,
            sequence: r.u32()?,
            script: vec![],
        })
    };
    let mut bundle = Transparent {
        inputs: r.list(input)?,
        outputs: r.list(|r| {
            Ok(LegacyOutput {
                value: r.i64()?,
                script: r.prefixed()?,
            })
        })?,
        pq_inputs: r.list(input)?,
        pq_outputs: r.list(|r| {
            let value = r.i64()?;
            if r.array()? != [0, 1] {
                return Err(PqScheme);
            }
            Ok(PqCoin {
                value,
                commitment: r.array()?,
            })
        })?,
        lock_time: 0,
        shared: false,
    };
    if !bundle.has_inputs() {
        r.end()?;
        return match (
            bundle.outputs.is_empty() && bundle.pq_outputs.is_empty(),
            auth,
        ) {
            (true, _) => Err(EmptyTransparent),
            (false, None) => Ok(bundle),
            (false, Some(_)) => Err(TrailingBytes),
        };
    }
    bundle.lock_time = r.u32()?;
    r.end()?;

    let mut auth = auth.ok_or(MissingAuthorization)?;
    for input in &mut bundle.inputs {
        if auth.prefixed()? != [0] {
            return Err(SighashInfo);
        }
        input.script = auth.prefixed()?;
    }
    let mut variants = vec![];
    for input in &mut bundle.pq_inputs {
        variants.push(auth.prefixed()?);
        input.script = auth.prefixed()?;
    }
    auth.end()?;
    bundle.shared = variants.first().is_some_and(|variant| *variant == [1]);
    match variants.iter().all(|v| *v == [u8::from(bundle.shared)]) {
        true => Ok(bundle),
        false => Err(SighashInfo),
    }
}

fn sapling(mut r: Reader<'_>, auth: Reader<'_>) -> Result<Sapling, Malformed> {
    if r.0.len() != 3 * 32 {
        return Err(WithdrawalLength);
    }
    Ok(Sapling {
        root: r.array()?,
        nullifiers: [r.array()?, r.array()?],
        proof: auth.0.to_vec(),
    })
}

fn proofs(r: &mut Reader<'_>, count: usize) -> Result<Vec<Vec<u8>>, Malformed> {
    (0..count).map(|_| r.prefixed()).collect()
}

fn orchard(mut r: Reader<'_>, mut auth: Reader<'_>) -> Result<Orchard, Malformed> {
    let spends = r.list(|r| {
        let mut nullifiers = [[0; 32]; ORCHARD_INPUTS];
        for nullifier in &mut nullifiers {
            *nullifier = r.array()?;
        }
        Ok(Spend {
            nullifiers,
            balance: r.i64()?,
        })
    })?;
    r.end()?;
    let bundle = Orchard {
        anchor: auth.array()?,
        proofs: proofs(&mut auth, spends.len())?,
        spends,
    };
    auth.end()?;
    Ok(bundle)
}

fn ironwood(
    mut r: Reader<'_>,
    mut auth: Reader<'_>,
    is_key_switch: fn(u8) -> Result<bool, Malformed>,
) -> Result<Ironwood, Malformed> {
    let mut joinsplits = r.list(|r| {
        let (inputs, outputs) = (r.size()?, r.size()?);
        Ok(JoinSplit {
            nullifiers: (0..inputs).map(|_| r.array()).collect::<Result<_, _>>()?,
            balance: r.i64()?,
            outputs: (0..outputs)
                .map(|_| {
                    Ok(Output {
                        cmx: r.array()?,
                        epk: r.array()?,
                        enc: r.take(ENC)?.to_vec(),
                        out: r.array()?,
                        payload: vec![],
                    })
                })
                .collect::<Result<_, _>>()?,
        })
    })?;
    let [tag] = r.array()?;
    let commitment = is_key_switch(tag)?.then(|| r.array()).transpose()?;
    for output in joinsplits.iter_mut().flat_map(|js| &mut js.outputs) {
        output.payload = r.take(PAYLOAD)?.to_vec();
    }
    r.end()?;
    let bundle = Ironwood {
        anchor: auth.array()?,
        proofs: proofs(&mut auth, joinsplits.len())?,
        approval: match commitment {
            None => None,
            Some(_) => Some(auth.prefixed()?),
        },
        joinsplits,
        commitment,
    };
    auth.end()?;
    Ok(bundle)
}

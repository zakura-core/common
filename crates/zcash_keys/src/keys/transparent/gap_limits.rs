//! Types and operations specific to generation of transparent addresses using a "gap limit"
//! strategy, as described by [`BIP 44`].
//!
//! [`BIP 44`]: https://github.com/bitcoin/bips/blob/master/bip-0044.mediawiki

use alloc::vec::Vec;
use core::hash::Hash;
#[cfg(feature = "zip32-addresses")]
use core::ops::Range;

use crate::{address::Address, keys::AddressGenerationError};
use transparent::{
    address::TransparentAddress,
    keys::{NonHardenedChildIndex, TransparentKeyScope},
};
#[cfg(feature = "zip32-addresses")]
use {
    crate::keys::{UnifiedAddressRequest, UnifiedFullViewingKey, UnifiedIncomingViewingKey},
    transparent::keys::{IncomingViewingKey, NonHardenedChildRange},
    zcash_address::unified::Typecode,
    zip32::DiversifierIndex,
};

/// Configuration for gap limits used in transparent address management.
///
/// A "gap limit" is the number of consecutive unused addresses that the wallet will generate
/// before stopping. This concept comes from BIP-44 HD wallet standards: when scanning for
/// funds, the wallet generates addresses sequentially and stops when it encounters a "gap"
/// of unused addresses equal to this limit. In recovery, a wallet will discover funds
/// belonging to generated addresses. Note that order of operations matters; if a wallet scans
/// blocks for transparent outputs instead of querying the UTXO set, out-of-order scanning may
/// result in funds not being found; as a result, wallets should still fall back to making
/// temporally unlinkable, private queries to the UTXO set for each address controlled by the
/// wallet at any time that a gap in scanned blocks is introduced by out-of-order scanning.
///
/// In Zcash, we define individual gap limits for the following address types:
/// - **External addresses**: Addresses shared with external parties.
/// - **Internal (change) addresses**: Used for transparent change outputs.
/// - **Ephemeral addresses**: Used for single-use purposes like ZIP-320 TEX address transfers.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct GapLimits {
    external: u32,
    internal: u32,
    ephemeral: u32,
}

impl GapLimits {
    /// Constructs a new `GapLimits` value from its constituent parts.
    ///
    /// The gap limits recommended for use with this crate are supplied by the [`Default`]
    /// implementation for this type.
    ///
    /// This constructor is only available under the `unstable` feature, as it is not recommended
    /// for general use.
    #[cfg(any(test, feature = "test-dependencies", feature = "unstable"))]
    pub fn new(external: u32, internal: u32, ephemeral: u32) -> Self {
        Self {
            external,
            internal,
            ephemeral,
        }
    }

    /// Returns the gap limit for external-scoped addresses.
    pub fn external(&self) -> u32 {
        self.external
    }

    /// Returns the gap limit for internal-scoped addresses.
    pub fn internal(&self) -> u32 {
        self.internal
    }

    /// Returns the gap limit for ephemeral-scoped addresses.
    pub fn ephemeral(&self) -> u32 {
        self.ephemeral
    }

    /// Returns the gap limit for the given transparent key scope, or `None` if the key scope is
    /// one for which gap limits are not managed by this type.
    pub fn limit_for(&self, scope: TransparentKeyScope) -> Option<u32> {
        match scope {
            TransparentKeyScope::EXTERNAL => Some(self.external()),
            TransparentKeyScope::INTERNAL => Some(self.internal()),
            TransparentKeyScope::EPHEMERAL => Some(self.ephemeral()),
            _ => None,
        }
    }
}

/// The default gap limits supported by this implementation are:
///
/// - external addresses: 10
/// - transparent internal (change) addresses: 5
/// - ephemeral addresses: 10
///
/// These limits are chosen with the following rationale:
/// - At present, many wallets query light wallet servers with a set of addresses, because querying
///   for each address independently and in a fashion that is not susceptible to clustering via
///   timing correlation leads to undesirable delays in discovery of received funds. As such, it is
///   desirable to minimize the number of addresses that can be "linked", i.e. understood by the
///   light wallet server to all belong to the same wallet.
/// - For transparent change addresses it is always expected that an address will receive funds
///   immediately following its generation except in the case of wallet failure.
/// - For externally-scoped transparent addresses and ephemeral addresses, it is desirable to use a
///   slightly larger gap limit to account for addresses that were shared with counterparties never
///   having been used. However, we don't want to use the full 20-address gap limit space because
///   it's possible that in the future, changes to the light wallet protocol will obviate the need to
///   query for UTXOs in a fashion that links those addresses to one another. In such a
///   circumstance, the gap limit will be adjusted upward and address rotation should then choose
///   an address that is outside the current gap limit; after that change, newly generated
///   addresses will not be exposed as linked in the view of the light wallet server.
impl Default for GapLimits {
    fn default() -> Self {
        Self {
            external: 10,
            internal: 5,
            ephemeral: 10,
        }
    }
}

/// A trait providing wallet storage operations required for transparent address gap limit
/// management.
///
/// Implementations let gap-limit address generation query and update the
/// wallet's transparent address state independently of a storage backend.
pub trait AddressStore {
    /// The type of errors produced by the wallet storage backend.
    type Error;

    /// A wallet-internal account identifier.
    type AccountRef: Copy + Eq + Hash;

    /// Returns the transparent address index at the start of the first gap of at least `gap_limit`
    /// indices in the given account, considering only addresses derived for the specified key scope.
    ///
    /// Returns `Ok(None)` if the gap would start at an index greater than the maximum valid
    /// non-hardened transparent child index.
    fn find_gap_start(
        &self,
        account_ref: Self::AccountRef,
        key_scope: TransparentKeyScope,
        gap_limit: u32,
    ) -> Result<Option<NonHardenedChildIndex>, Self::Error>;

    /// Persists a range of derived transparent addresses to the wallet storage.
    ///
    /// Each entry in the list contains the wallet-level address, the raw transparent address,
    /// and the child index from which the address was derived.
    fn store_address_range(
        &mut self,
        account_id: Self::AccountRef,
        key_scope: TransparentKeyScope,
        list: Vec<(Address, TransparentAddress, NonHardenedChildIndex)>,
    ) -> Result<(), Self::Error>;

    /// Returns whether every child index in `range` already has a stored address of this
    /// scope for the account.
    ///
    /// Gap regeneration is idempotent, so a store that can answer this lets
    /// [`generate_gap_addresses`] skip deriving a gap limit's worth of unified addresses
    /// whose upsert would find every one of them present - which, on a wallet that runs it
    /// after every stored transaction, was most of what the regeneration cost. The default
    /// answers `false`, which keeps the derive-and-upsert behaviour.
    fn address_range_present(
        &self,
        _account_id: Self::AccountRef,
        _key_scope: TransparentKeyScope,
        _range: core::ops::Range<NonHardenedChildIndex>,
    ) -> Result<bool, Self::Error> {
        Ok(false)
    }
}

#[cfg(feature = "zip32-addresses")]
fn generate_external_address(
    uivk: &UnifiedIncomingViewingKey,
    ua_request: UnifiedAddressRequest,
    index: NonHardenedChildIndex,
) -> Result<(Address, TransparentAddress), AddressGenerationError> {
    let transparent_address = if let Some(p2pkh) = uivk.p2pkh() {
        p2pkh.derive_address(index).map_err(|_| {
            AddressGenerationError::InvalidTransparentChildIndex(DiversifierIndex::from(index))
        })?
    } else if let Some(p2sh) = uivk.p2sh() {
        p2sh.derive_address(index).0
    } else {
        return Err(AddressGenerationError::KeyNotAvailable(Typecode::P2PKH));
    };

    // A key that has nothing but a transparent item yields a transparent-only unified
    // address, so `NoSatisfiableReceiver` here means that the key has a data item that this
    // build cannot interpret, or that the request names a pool the key does not have.
    // `InvalidSaplingDiversifierIndex` means that the key's Sapling item has no address at
    // this index. No unified address that the request allows then exists at this index, but
    // the transparent address still receives funds, and gap scanning must watch it. Record
    // the bare transparent address, which is what this function did before transparent-only
    // unified addresses existed.
    let address = match uivk.address(index.into(), ua_request) {
        Ok(ua) => Address::from(ua),
        Err(AddressGenerationError::NoSatisfiableReceiver) => Address::from(transparent_address),
        #[cfg(feature = "sapling")]
        Err(AddressGenerationError::InvalidSaplingDiversifierIndex(_)) => {
            Address::from(transparent_address)
        }
        Err(e) => return Err(e),
    };

    Ok((address, transparent_address))
}

/// Generates a list of addresses for the given range of transparent child indices.
///
/// For external-scoped addresses, a unified address is generated using the provided
/// [`UnifiedAddressRequest`]; for internal and ephemeral scopes, the raw transparent address is
/// returned.
///
/// For an account whose transparent item is a P2SH wallet policy, the external-scoped list
/// holds the P2SH addresses of that policy. Internal and ephemeral addresses are derived only
/// from a P2PKH key, so for such an account those scopes are treated as lacking a key.
///
/// Returns an empty list if the account lacks a transparent key and `require_key` is `false`.
/// Returns an error if the key is required but unavailable, or if the key scope is unsupported.
#[cfg(feature = "zip32-addresses")]
#[cfg_attr(docsrs, doc(cfg(feature = "zip32-addresses")))]
pub fn generate_address_list(
    account_uivk: &UnifiedIncomingViewingKey,
    account_ufvk: Option<&UnifiedFullViewingKey>,
    key_scope: TransparentKeyScope,
    request: UnifiedAddressRequest,
    range_to_store: Range<NonHardenedChildIndex>,
    require_key: bool,
) -> Result<Vec<(Address, TransparentAddress, NonHardenedChildIndex)>, AddressGenerationError> {
    let account_pubkey = account_ufvk.and_then(|ufvk| ufvk.p2pkh());
    let has_p2sh = account_ufvk.is_some_and(|ufvk| ufvk.p2sh().is_some());
    if account_pubkey.is_none() && !(has_p2sh && key_scope == TransparentKeyScope::EXTERNAL) {
        if matches!(
            key_scope,
            TransparentKeyScope::INTERNAL | TransparentKeyScope::EPHEMERAL
        ) && require_key
        {
            return Err(AddressGenerationError::KeyNotAvailable(Typecode::P2PKH));
        }
        // No addresses to generate
        return Ok(vec![]);
    }

    let gen_addrs = |key_scope: TransparentKeyScope, index: NonHardenedChildIndex| match (
        key_scope,
        account_pubkey,
    ) {
        (TransparentKeyScope::EXTERNAL, _) => {
            generate_external_address(account_uivk, request, index)
        }
        (TransparentKeyScope::INTERNAL, Some(account_pubkey)) => {
            let internal_address = account_pubkey
                .derive_internal_ivk()?
                .derive_address(index)?;
            Ok((Address::from(internal_address), internal_address))
        }
        (TransparentKeyScope::EPHEMERAL, Some(account_pubkey)) => {
            let ephemeral_address = account_pubkey
                .derive_ephemeral_ivk()?
                .derive_ephemeral_address(index)?;
            Ok((Address::from(ephemeral_address), ephemeral_address))
        }
        _ => Err(AddressGenerationError::UnsupportedTransparentKeyScope(
            key_scope,
        )),
    };

    NonHardenedChildRange::from(range_to_store)
        .into_iter()
        .map(|transparent_child_index| {
            let (address, transparent_address) = gen_addrs(key_scope, transparent_child_index)?;
            Ok((address, transparent_address, transparent_child_index))
        })
        .collect::<Result<Vec<_>, _>>()
}

/// Errors that can occur when generating transparent gap addresses.
#[derive(Debug)]
pub enum GapAddressesError<SE> {
    /// An error occurred in the underlying wallet storage backend.
    Storage(SE),
    /// An error occurred while deriving a transparent address.
    AddressGeneration(AddressGenerationError),
    /// The specified account was not found in the wallet database.
    AccountUnknown,
}

/// Generates transparent addresses to fill the gap for a given account and key scope.
///
/// This function queries the wallet backend (via [`AddressStore`]) to find the start
/// of the first gap of unused addresses, then generates enough addresses to maintain the
/// configured gap limit. If no gap exists (i.e., the address space is exhausted), this is a
/// no-op.
#[allow(clippy::too_many_arguments)]
#[cfg(feature = "zip32-addresses")]
#[cfg_attr(docsrs, doc(cfg(feature = "zip32-addresses")))]
pub fn generate_gap_addresses<DbT, SE>(
    wallet_db: &mut DbT,
    gap_limits: &GapLimits,
    account_id: DbT::AccountRef,
    account_uivk: &UnifiedIncomingViewingKey,
    account_ufvk: Option<&UnifiedFullViewingKey>,
    key_scope: TransparentKeyScope,
    request: UnifiedAddressRequest,
    require_key: bool,
) -> Result<(), GapAddressesError<SE>>
where
    DbT: AddressStore<Error = SE>,
{
    let gap_limit = gap_limits
        .limit_for(key_scope)
        .ok_or(GapAddressesError::AddressGeneration(
            AddressGenerationError::UnsupportedTransparentKeyScope(key_scope),
        ))?;

    if let Some(gap_start) = wallet_db
        .find_gap_start(account_id, key_scope, gap_limit)
        .map_err(GapAddressesError::Storage)?
    {
        let range = gap_start..gap_start.saturating_add(gap_limit);
        if wallet_db
            .address_range_present(account_id, key_scope, range.clone())
            .map_err(GapAddressesError::Storage)?
        {
            return Ok(());
        }
        let address_list = generate_address_list(
            account_uivk,
            account_ufvk,
            key_scope,
            request,
            range,
            require_key,
        )
        .map_err(GapAddressesError::AddressGeneration)?;
        wallet_db
            .store_address_range(account_id, key_scope, address_list)
            .map_err(GapAddressesError::Storage)?;
    }

    Ok(())
}

#[cfg(all(test, feature = "zip32-addresses"))]
mod tests {
    use alloc::vec;
    use alloc::vec::Vec;

    use transparent::keys::{
        AccountPrivKey, IncomingViewingKey, NonHardenedChildIndex, TransparentKeyScope,
    };
    use zcash_protocol::consensus::MAIN_NETWORK;
    use zip32::AccountId;

    use super::generate_address_list;
    use crate::{
        address::Address,
        keys::{TransparentFvk, UnifiedAddressRequest, UnifiedFullViewingKey},
    };

    fn index(i: u32) -> NonHardenedChildIndex {
        NonHardenedChildIndex::from_index(i).unwrap()
    }

    /// A P2SH account's external gap list holds the P2SH addresses of its wallet policy,
    /// and its internal and ephemeral scopes report the missing P2PKH key.
    #[test]
    fn p2sh_account_generates_external_gap_addresses() {
        use core::num::NonZeroU8;
        use secp256k1::{PublicKey, SecretKey};
        use transparent::{
            address::TransparentAddress,
            zip48::{P2shFullViewingKey, P2shKey},
        };
        use zcash_address::unified::Typecode;

        use crate::keys::AddressGenerationError;

        let key_info = [1u8, 2, 3]
            .iter()
            .map(|i| {
                let sk = SecretKey::from_secret_bytes([*i; 32]).unwrap();
                P2shKey::new([*i; 32], PublicKey::from_secret_key(&sk))
            })
            .collect::<Vec<_>>();
        let item = P2shFullViewingKey::new(NonZeroU8::new(2).unwrap(), key_info).unwrap();
        let ufvk = UnifiedFullViewingKey::from_p2sh(item.clone()).unwrap();
        let uivk = ufvk.to_unified_incoming_viewing_key();

        let list = generate_address_list(
            &uivk,
            Some(&ufvk),
            TransparentKeyScope::EXTERNAL,
            UnifiedAddressRequest::AllAvailableKeys,
            index(0)..index(3),
            true,
        )
        .unwrap();

        let ivk = item.to_incoming_viewing_key().unwrap();
        assert_eq!(list.len(), 3);
        for (i, (address, taddr, j)) in list.into_iter().enumerate() {
            let i = u32::try_from(i).unwrap();
            assert_eq!(j, index(i));
            assert_eq!(taddr, ivk.derive_address(index(i)).0);
            assert!(matches!(taddr, TransparentAddress::ScriptHash(_)));
            let Address::Unified(ua) = address else {
                panic!("expected a unified address");
            };
            assert_eq!(ua.transparent(), Some(&taddr));
        }

        for scope in [
            TransparentKeyScope::INTERNAL,
            TransparentKeyScope::EPHEMERAL,
        ] {
            assert!(matches!(
                generate_address_list(
                    &uivk,
                    Some(&ufvk),
                    scope,
                    UnifiedAddressRequest::AllAvailableKeys,
                    index(0)..index(3),
                    true,
                ),
                Err(AddressGenerationError::KeyNotAvailable(Typecode::P2PKH))
            ));
        }
    }

    /// A key with a P2PKH item and a data item that this build cannot interpret has no
    /// unified address, but gap scanning still records its transparent addresses.
    #[test]
    fn uninterpretable_item_does_not_stop_transparent_gap_generation() {
        let account_pubkey = AccountPrivKey::from_seed(&MAIN_NETWORK, &[7; 32], AccountId::ZERO)
            .unwrap()
            .to_account_pubkey();
        let ufvk = UnifiedFullViewingKey::from_checked_parts(
            Some(TransparentFvk::P2pkh(account_pubkey.clone())),
            #[cfg(feature = "sapling")]
            None,
            #[cfg(feature = "orchard")]
            None,
            vec![(0xBF, vec![0u8; 32])],
            None,
            None,
            vec![],
        )
        .unwrap();
        let uivk = ufvk.to_unified_incoming_viewing_key();

        let list = generate_address_list(
            &uivk,
            Some(&ufvk),
            TransparentKeyScope::EXTERNAL,
            UnifiedAddressRequest::AllAvailableKeys,
            index(0)..index(3),
            true,
        )
        .unwrap();

        let external = account_pubkey.derive_external_ivk().unwrap();
        let expected = (0..3)
            .map(|i| {
                let taddr = external.derive_address(index(i)).unwrap();
                (Address::from(taddr), taddr, index(i))
            })
            .collect::<Vec<_>>();
        assert_eq!(list, expected);
    }
}

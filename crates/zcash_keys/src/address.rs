//! Structs for handling supported address types.

use alloc::{
    boxed::Box,
    string::{String, ToString},
    vec::Vec,
};
use core::{convert::Infallible, fmt};

use transparent::address::TransparentAddress;
use zcash_address::{
    ConversionError, ToAddress, TryFromAddress, ZcashAddress,
    unified::{
        self, Container, DataTypecode, Encoding, MetadataItem, MetadataTypecode, PqReceiver,
        PqScheme, Revision, Typecode, Uitem,
    },
};
use zcash_protocol::{
    PoolType, ShieldedPool,
    consensus::{self, NetworkType},
};

use crate::encoding::{UnifiedDecodingError, UnifiedEncodingError};

#[cfg(feature = "sapling")]
use sapling::PaymentAddress;

/// An error that prevents pruning a [`UnifiedAddress`] to a set of item types.
#[derive(Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum PruneError {
    /// The address holds a MUST-understand metadata item of this type, and the
    /// requested item types do not include it.
    MustUnderstandMetadata(MetadataTypecode),
    /// The pruned address has no encoding at any revision. For example, an address whose
    /// only receiver is a short unknown item is below the minimum encoded length.
    NotRepresentable(unified::ParseError),
}

impl fmt::Display for PruneError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            PruneError::MustUnderstandMetadata(typecode) => write!(
                f,
                "Cannot remove MUST-understand metadata item with typecode {:#04X}",
                u32::from(*typecode)
            ),
            PruneError::NotRepresentable(cause) => {
                write!(f, "The pruned unified address has no encoding: {cause}")
            }
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for PruneError {}

/// A Unified Address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnifiedAddress {
    /// The decoded prefix when the address would otherwise encode with a different one.
    decoded_r2_prefix: Option<unified::R2AddressPrefix>,
    #[cfg(feature = "orchard")]
    orchard: Option<orchard::Address>,
    #[cfg(feature = "sapling")]
    sapling: Option<PaymentAddress>,
    transparent: Option<TransparentAddress>,
    /// The post-quantum transparent receiver, if any: its scheme and the commitment an output
    /// carries. An address holds at most one.
    ///
    /// It is not derived from a viewing key the way the others are, because a hash-based
    /// public key cannot be computed without the secret that generates it. A caller holding a
    /// commitment from its key pool attaches one with [`UnifiedAddress::with_pq_transparent_receiver`].
    #[cfg(feature = "hybrid-kem")]
    hybrid: Option<Box<crate::hybrid::PQHybridIronwood>>,
    pq_transparent: Option<PqReceiver>,
    unknown: Vec<(u32, Vec<u8>)>,
    expiry_height: Option<consensus::BlockHeight>,
    expiry_time: Option<u64>,
    unknown_metadata: Vec<(u32, Vec<u8>)>,
}

impl TryFrom<unified::Address> for UnifiedAddress {
    type Error = &'static str;

    fn try_from(ua: unified::Address) -> Result<Self, Self::Error> {
        Self::from_container(ua).map_err(|typecode| match typecode {
            #[cfg(feature = "hybrid-kem")]
            Typecode::PQ_HYBRID_IRONWOOD => "Invalid hybrid Ironwood receiver in Unified Address",
            Typecode::ORCHARD => "Invalid Orchard receiver in Unified Address",
            _ => "Invalid Sapling receiver in Unified Address",
        })
    }
}

impl UnifiedAddress {
    /// Constructs a [`UnifiedAddress`] from a parsed unified container.
    ///
    /// On error, returns the typecode of the first receiver whose data is not a valid
    /// receiver of its type.
    fn from_container(ua: unified::Address) -> Result<Self, Typecode> {
        #[cfg(feature = "orchard")]
        let mut orchard = None;
        #[cfg(feature = "sapling")]
        let mut sapling = None;
        let mut transparent = None;
        #[cfg(feature = "hybrid-kem")]
        let mut hybrid = None;
        let mut pq_transparent = None;

        let mut unknown: Vec<(u32, Vec<u8>)> = vec![];
        let mut expiry_height = None;
        let mut expiry_time = None;
        let mut unknown_metadata: Vec<(u32, Vec<u8>)> = vec![];

        // We can use as-parsed order here for efficiency, because we're breaking out the
        // receivers we support from the unknown receivers.
        for item in ua.items_as_parsed() {
            match item {
                Uitem::Data(unified::Receiver::Orchard(data)) => {
                    #[cfg(feature = "orchard")]
                    {
                        orchard = Some(
                            Option::from(orchard::Address::from_raw_address_bytes(data))
                                .ok_or(Typecode::ORCHARD)?,
                        );
                    }
                    #[cfg(not(feature = "orchard"))]
                    {
                        unknown.push((Typecode::ORCHARD.into(), data.to_vec()));
                    }
                }

                Uitem::Data(unified::Receiver::Sapling(data)) => {
                    #[cfg(feature = "sapling")]
                    {
                        sapling = Some(PaymentAddress::from_bytes(data).ok_or(Typecode::SAPLING)?);
                    }
                    #[cfg(not(feature = "sapling"))]
                    {
                        unknown.push((Typecode::SAPLING.into(), data.to_vec()));
                    }
                }

                Uitem::Data(unified::Receiver::P2pkh(data)) => {
                    transparent = Some(TransparentAddress::PublicKeyHash(*data));
                }

                Uitem::Data(unified::Receiver::P2sh(data)) => {
                    transparent = Some(TransparentAddress::ScriptHash(*data));
                }

                Uitem::Data(unified::Receiver::PqTransparent(receiver)) => {
                    // The decoder refuses a duplicate typecode, so there is at most one.
                    pq_transparent = Some(*receiver);
                }

                #[cfg(feature = "hybrid-kem")]
                Uitem::Data(unified::Receiver::PQHybridIronwood(receiver)) => {
                    if let Some(bytes) = receiver.inline_bytes() {
                        hybrid = Some(
                            crate::hybrid::PQHybridIronwood::from_bytes(bytes)
                                .ok_or(Typecode::PQ_HYBRID_IRONWOOD)?,
                        );
                    } else {
                        // Retain the complete wire item without exposing an ordinary
                        // Orchard receiver or a payment key for an unknown scheme.
                        unknown.push((
                            Typecode::PQ_HYBRID_IRONWOOD.into(),
                            receiver.as_bytes().to_vec(),
                        ));
                    }
                }
                // Cargo may enable receiver support in zakura-address alone.
                Uitem::Data(other) => {
                    fn opaque(item: &impl unified::Item) -> (u32, Vec<u8>) {
                        (item.typecode().into(), item.data().to_vec())
                    }
                    unknown.push(opaque(other));
                }

                Uitem::Metadata(MetadataItem::ExpiryHeight(h)) => {
                    expiry_height = Some(consensus::BlockHeight::from_u32(*h));
                }

                Uitem::Metadata(MetadataItem::ExpiryTime(t)) => {
                    expiry_time = Some(*t);
                }

                Uitem::Metadata(MetadataItem::Unknown { typecode, data }) => {
                    unknown_metadata.push((*typecode, data.clone()));
                }
            }
        }

        // A supported hybrid receiver carries the request for discovery tags itself.
        #[cfg(feature = "hybrid-kem")]
        let hybrid = hybrid.map(|receiver: crate::hybrid::PQHybridIronwood| {
            let pir_discovery = ua.r2_prefix() == Some(unified::R2AddressPrefix::PirDiscovery);
            Box::new(receiver.with_pir_discovery(pir_discovery))
        });
        #[cfg(feature = "hybrid-kem")]
        let has_hybrid = hybrid.is_some();
        #[cfg(not(feature = "hybrid-kem"))]
        let has_hybrid = false;

        let decoded_r2_prefix = ua.r2_prefix().filter(|prefix| {
            // The items do not show that an address asks for discovery tags.
            if *prefix == unified::R2AddressPrefix::PirDiscovery {
                return !has_hybrid;
            }
            // Expiry already requires Revision 2, and an unknown receiver defaults to
            // `tu` in that revision. Recording `tu` in this case would make a freshly
            // pruned address compare unequal to the same address decoded from its string.
            let needs_override = *prefix == unified::R2AddressPrefix::ShieldedOnly
                || (expiry_height.is_none() && expiry_time.is_none());
            transparent.is_none()
                && pq_transparent.is_none()
                && needs_override
                && ua
                    .items_as_parsed()
                    .iter()
                    .any(|item| matches!(item, Uitem::Data(unified::Receiver::Unknown { .. })))
        });
        Ok(Self {
            decoded_r2_prefix,
            #[cfg(feature = "orchard")]
            orchard,
            #[cfg(feature = "sapling")]
            sapling,
            transparent,
            #[cfg(feature = "hybrid-kem")]
            hybrid,
            pq_transparent,
            unknown,
            expiry_height,
            expiry_time,
            unknown_metadata,
        })
    }

    /// Constructs a Unified Address from a given set of receivers.
    ///
    /// Returns `None` if the receivers would produce an invalid Unified Address (namely,
    /// if no receiver at all is provided). At least one receiver (transparent or shielded)
    /// must be present.
    ///
    /// An address whose only receiver is transparent has an encoding only at [ZIP 316]
    /// Revision 2, as a transparent-including (`tu`) address.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn from_receivers(
        #[cfg(feature = "orchard")] orchard: Option<orchard::Address>,
        #[cfg(feature = "sapling")] sapling: Option<PaymentAddress>,
        transparent: Option<TransparentAddress>,
        expiry_height: Option<consensus::BlockHeight>,
        expiry_time: Option<u64>,
    ) -> Option<Self> {
        #[cfg(feature = "orchard")]
        let has_orchard = orchard.is_some();
        #[cfg(not(feature = "orchard"))]
        let has_orchard = false;

        #[cfg(feature = "sapling")]
        let has_sapling = sapling.is_some();
        #[cfg(not(feature = "sapling"))]
        let has_sapling = false;

        if has_orchard || has_sapling || transparent.is_some() {
            Some(Self {
                decoded_r2_prefix: None,
                #[cfg(feature = "orchard")]
                orchard,
                #[cfg(feature = "sapling")]
                sapling,
                transparent,
                #[cfg(feature = "hybrid-kem")]
                hybrid: None,
                pq_transparent: None,
                unknown: vec![],
                expiry_height,
                expiry_time,
                unknown_metadata: vec![],
            })
        } else {
            None
        }
    }

    /// Constructs a Unified Address whose only receiver is a post-quantum transparent
    /// receiver.
    ///
    /// Such an address has an encoding only at [ZIP 316] Revision 2, as a
    /// transparent-including (`tu`) address. It is the payment form of a post-quantum
    /// key, and [`zcash_address::unified::pq_lookup`] parses its metadata-free form as the
    /// string that names the key to an indexer.
    ///
    /// As with [`Self::with_pq_transparent_receiver`], the caller is responsible for the
    /// commitment being one it can still spend.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn from_pq_transparent_receiver(
        scheme: PqScheme,
        commitment: [u8; 32],
        expiry_height: Option<consensus::BlockHeight>,
        expiry_time: Option<u64>,
    ) -> Self {
        Self {
            decoded_r2_prefix: None,
            #[cfg(feature = "orchard")]
            orchard: None,
            #[cfg(feature = "sapling")]
            sapling: None,
            transparent: None,
            #[cfg(feature = "hybrid-kem")]
            hybrid: None,
            pq_transparent: Some(PqReceiver::new(scheme, commitment)),
            unknown: vec![],
            expiry_height,
            expiry_time,
            unknown_metadata: vec![],
        }
    }

    /// Constructs a standalone Revision 2 hybrid Ironwood address. It has the PIR discovery
    /// prefix (`zpir`) if the receiver requests discovery tags.
    #[cfg(feature = "hybrid-kem")]
    pub fn from_pq_hybrid_ironwood_receiver(receiver: crate::hybrid::PQHybridIronwood) -> Self {
        Self {
            decoded_r2_prefix: None,
            orchard: None,
            #[cfg(feature = "sapling")]
            sapling: None,
            transparent: None,
            hybrid: Some(Box::new(receiver)),
            pq_transparent: None,
            unknown: vec![],
            expiry_height: None,
            expiry_time: None,
            unknown_metadata: vec![],
        }
    }

    /// The supported hybrid receiver. Unknown schemes are retained in [`Self::unknown`].
    #[cfg(feature = "hybrid-kem")]
    pub fn pq_hybrid_ironwood(&self) -> Option<&crate::hybrid::PQHybridIronwood> {
        self.hybrid.as_deref()
    }

    /// Distinguish a missing receiver from a preserved one that cannot be paid: one with an
    /// unsupported scheme, or one that does not stand alone.
    #[cfg(feature = "hybrid-kem")]
    pub fn hybrid_receiver(&self) -> crate::hybrid::HybridReceiver<'_> {
        use crate::hybrid::HybridReceiver;
        match self.pq_hybrid_ironwood() {
            Some(receiver) => HybridReceiver::Supported(receiver),
            None if self
                .unknown
                .iter()
                .any(|(tc, _)| *tc == unified::hybrid::TYPECODE) =>
            {
                HybridReceiver::Unsupported
            }
            None => HybridReceiver::Absent,
        }
    }

    fn has_pq_hybrid_ironwood(&self) -> bool {
        #[cfg(feature = "hybrid-kem")]
        {
            self.hybrid.is_some()
        }
        #[cfg(not(feature = "hybrid-kem"))]
        {
            false
        }
    }

    /// Returns whether this address has an Orchard receiver.
    ///
    /// This method is available irrespective of whether the `orchard` feature flag is enabled.
    pub fn has_orchard(&self) -> bool {
        #[cfg(not(feature = "orchard"))]
        return false;
        #[cfg(feature = "orchard")]
        return self.orchard.is_some();
    }

    /// Returns the Orchard receiver within this Unified Address, if any.
    #[cfg(feature = "orchard")]
    pub fn orchard(&self) -> Option<&orchard::Address> {
        self.orchard.as_ref()
    }

    /// Returns whether this address has a Sapling receiver.
    pub fn has_sapling(&self) -> bool {
        #[cfg(not(feature = "sapling"))]
        return false;

        #[cfg(feature = "sapling")]
        return self.sapling.is_some();
    }

    /// Returns the Sapling receiver within this Unified Address, if any.
    #[cfg(feature = "sapling")]
    pub fn sapling(&self) -> Option<&PaymentAddress> {
        self.sapling.as_ref()
    }

    /// Returns whether this address has a Transparent receiver.
    pub fn has_transparent(&self) -> bool {
        self.transparent.is_some()
    }

    /// Returns the transparent receiver within this Unified Address, if any.
    pub fn transparent(&self) -> Option<&TransparentAddress> {
        self.transparent.as_ref()
    }

    /// Returns whether this address has a post-quantum transparent receiver.
    pub fn has_pq_transparent(&self) -> bool {
        self.pq_transparent.is_some()
    }

    /// Returns this address's post-quantum transparent receiver, if it has one.
    pub fn pq_transparent(&self) -> Option<(PqScheme, &[u8; 32])> {
        self.pq_transparent
            .as_ref()
            .map(|receiver| (receiver.scheme(), receiver.commitment()))
    }

    /// Returns this address with a post-quantum transparent receiver attached, replacing the
    /// one the address already carried, if any.
    ///
    /// Returns an error if the resulting receiver set is not a valid [ZIP 316] Revision 2
    /// address that a Producer may write. The post-quantum transparent ZIP lets a Producer
    /// pair a post-quantum receiver only with one Orchard receiver, so this method returns
    /// [`unified::ParseError::InvalidPqCompanion`] for an address that also holds a P2PKH,
    /// P2SH or Sapling receiver, or a receiver of unknown typecode kept from a decoded
    /// address.
    ///
    /// This is a separate step rather than an argument to [`Self::from_receivers`] because a PQ
    /// receiver is not derivable: there is no extended public key for a hash-based signature
    /// scheme, so the commitment comes from a signer-generated key pool rather than from a
    /// viewing key and a diversifier index. The caller is responsible for the commitment being
    /// one it can still spend: an address offering a receiver nobody can sign for is a way to
    /// lose money.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn with_pq_transparent_receiver(
        mut self,
        scheme: PqScheme,
        commitment: [u8; 32],
    ) -> Result<Self, unified::ParseError> {
        self.pq_transparent = Some(PqReceiver::new(scheme, commitment));
        unified::Address::try_from_items(Revision::R2, self.container_items())?;
        Ok(self)
    }

    /// Returns the set of unknown receivers of the unified address.
    pub fn unknown(&self) -> &[(u32, Vec<u8>)] {
        &self.unknown
    }

    /// Returns the expiry height metadata for this address, if present.
    pub fn expiry_height(&self) -> Option<consensus::BlockHeight> {
        self.expiry_height
    }

    /// Returns the expiry time metadata for this address, if present.
    pub fn expiry_time(&self) -> Option<u64> {
        self.expiry_time
    }

    /// Returns a copy of this address that holds only the items whose types are in
    /// `item_types`.
    ///
    /// The result omits each receiver and each SHOULD-understand metadata item whose type
    /// is not in `item_types`. Use this to share an address with fewer receivers, for
    /// example one without its transparent receiver.
    ///
    /// Returns `Ok(None)` if no receiver of this address has a type in `item_types`,
    /// because a unified address must hold at least one receiver.
    ///
    /// Returns [`PruneError::MustUnderstandMetadata`] if this address holds a [ZIP 316]
    /// MUST-understand metadata item, such as an expiry height or an expiry time, whose
    /// type is not in `item_types`. Removal of such an item changes the meaning of the
    /// address.
    ///
    /// Returns [`PruneError::NotRepresentable`] if the pruned address has no encoding at
    /// any revision.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn prune_retaining(&self, item_types: &[Typecode]) -> Result<Option<Self>, PruneError> {
        let is_requested = |typecode: u32| {
            item_types
                .iter()
                .any(|requested| requested.typecode_value() == typecode)
        };

        let must_understand_omitted = self
            .expiry_height
            .map(|_| MetadataTypecode::ExpiryHeight)
            .into_iter()
            .chain(self.expiry_time.map(|_| MetadataTypecode::ExpiryTime))
            .chain(
                self.unknown_metadata
                    .iter()
                    .map(|(typecode, _)| MetadataTypecode::Unknown(*typecode)),
            )
            .find(|typecode| typecode.is_must_understand() && !is_requested(u32::from(*typecode)));
        if let Some(typecode) = must_understand_omitted {
            return Err(PruneError::MustUnderstandMetadata(typecode));
        }

        let mut pruned = Self {
            decoded_r2_prefix: self.decoded_r2_prefix,
            #[cfg(feature = "orchard")]
            orchard: self
                .orchard
                .filter(|_| is_requested(Typecode::ORCHARD.into())),
            #[cfg(feature = "sapling")]
            sapling: self
                .sapling
                .filter(|_| is_requested(Typecode::SAPLING.into())),
            transparent: self.transparent.filter(|taddr| {
                is_requested(
                    match taddr {
                        TransparentAddress::PublicKeyHash(_) => Typecode::P2PKH,
                        TransparentAddress::ScriptHash(_) => Typecode::P2SH,
                    }
                    .into(),
                )
            }),
            #[cfg(feature = "hybrid-kem")]
            hybrid: self
                .hybrid
                .clone()
                .filter(|_| is_requested(Typecode::PQ_HYBRID_IRONWOOD.into())),
            pq_transparent: self
                .pq_transparent
                .filter(|_| is_requested(unified::PQ_FORMAT_0_TYPECODE)),
            unknown: self
                .unknown
                .iter()
                .filter(|(typecode, _)| is_requested(*typecode))
                .cloned()
                .collect(),
            expiry_height: self
                .expiry_height
                .filter(|_| is_requested(MetadataTypecode::ExpiryHeight.into())),
            expiry_time: self
                .expiry_time
                .filter(|_| is_requested(MetadataTypecode::ExpiryTime.into())),
            unknown_metadata: self
                .unknown_metadata
                .iter()
                .filter(|(typecode, _)| is_requested(*typecode))
                .cloned()
                .collect(),
        };

        if self.decoded_r2_prefix.is_some() && &pruned != self {
            // Pruning constructs a new address. Choose its prefix from the remaining items.
            pruned.decoded_r2_prefix = None;
        }
        let has_receiver = pruned.has_orchard()
            || pruned.has_pq_hybrid_ironwood()
            || pruned.has_sapling()
            || pruned.has_transparent()
            || pruned.has_pq_transparent()
            || !pruned.unknown.is_empty();
        if !has_receiver {
            return Ok(None);
        }

        // Revision 2 can encode every address that any revision can encode.
        pruned
            .to_container(Revision::R2)
            .map_err(PruneError::NotRepresentable)?;
        Ok(Some(pruned))
    }

    /// Parses a [`UnifiedAddress`] from its [ZIP 316] string encoding at any revision.
    ///
    /// # Errors
    ///
    /// - [`UnifiedDecodingError::Parse`] if the string is not a valid unified
    ///   address.
    /// - [`UnifiedDecodingError::NetworkMismatch`] if the address is for a network
    ///   other than that of `params`.
    /// - [`UnifiedDecodingError::InvalidItem`] if a receiver's data is not a valid
    ///   receiver of its type.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn decode<P: consensus::Parameters>(
        params: &P,
        address: &str,
    ) -> Result<Self, UnifiedDecodingError> {
        let (actual, _revision, ua) =
            unified::Address::decode(address).map_err(UnifiedDecodingError::Parse)?;
        let expected = params.network_type();
        if actual != expected {
            return Err(UnifiedDecodingError::NetworkMismatch { expected, actual });
        }
        Self::from_container(ua).map_err(UnifiedDecodingError::InvalidItem)
    }

    /// Serializes this [`UnifiedAddress`] as a [`ZcashAddress`] for the given network.
    ///
    /// Includes every receiver and metadata item. A PQ transparent receiver requires
    /// Revision 2. A decoded Revision 2 address also keeps its prefix when an unknown
    /// receiver leaves the choice between `zu` and `tu` ambiguous. Otherwise this uses
    /// Revision 0 when possible and falls back to Revision 2. To select receivers
    /// before encoding, use [`Self::prune_retaining`].
    pub fn to_zcash_address(&self, net: NetworkType) -> ZcashAddress {
        let preferred = if self.has_pq_hybrid_ironwood()
            || self.has_pq_transparent()
            || self.decoded_r2_prefix.is_some()
        {
            Revision::R2
        } else {
            Revision::R0
        };
        self.to_zcash_address_revision(net, preferred)
            .or_else(|_| self.to_zcash_address_revision(net, Revision::R2))
            // Every `UnifiedAddress` has at least one data item, and every unknown item
            // or metadata item it holds was accepted by a decoder. `prune_retaining`
            // returns an address only if Revision 2 can encode it. So Revision 2 can
            // always encode it.
            .expect("Revision 2 can encode every UnifiedAddress")
    }

    /// Serializes this [`UnifiedAddress`] as a [`ZcashAddress`] for the given network at
    /// the given [ZIP 316] revision.
    ///
    /// Includes every receiver and metadata item. At Revision 2, an ambiguous receiver
    /// list keeps its decoded prefix, or uses `tu` when newly constructed.
    ///
    /// Returns [`UnifiedEncodingError::NotRepresentable`] if `revision` cannot encode
    /// every receiver and metadata item of this address. [`Revision::R0`] cannot encode
    /// expiry metadata, a post-quantum transparent receiver, or an address whose only
    /// receiver is transparent; every address has a [`Revision::R2`] encoding.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn to_zcash_address_revision(
        &self,
        net: NetworkType,
        revision: Revision,
    ) -> Result<ZcashAddress, UnifiedEncodingError> {
        self.to_container(revision)
            .map(|ua| ZcashAddress::from_unified(net, ua))
            .map_err(|cause| UnifiedEncodingError::NotRepresentable { revision, cause })
    }

    /// Builds the unified container that holds every item of this address at `revision`.
    ///
    /// It applies the rules for a Consumer, so an address decoded with an unknown receiver
    /// beside its post-quantum receiver re-encodes to the same string. Outside decoding, an
    /// address gets a post-quantum receiver beside another receiver only from
    /// [`Self::with_pq_transparent_receiver`], which applies the stricter rules for a
    /// Producer.
    fn to_container(&self, revision: Revision) -> Result<unified::Address, unified::ParseError> {
        let items = self.container_items();
        let prefix = self.decoded_r2_prefix;
        #[cfg(feature = "hybrid-kem")]
        let prefix = match self.pq_hybrid_ironwood() {
            Some(r) if r.pir_discovery() => Some(unified::R2AddressPrefix::PirDiscovery),
            _ => prefix,
        };
        match (revision, prefix) {
            (Revision::R2, Some(prefix)) => unified::Address::from_decoded_r2_items(prefix, items),
            _ => unified::Address::try_from_decoded_items(revision, items),
        }
    }

    /// Returns every item of this address, as data and metadata items of a unified container.
    fn container_items(&self) -> Vec<Uitem<unified::Receiver>> {
        let items = core::iter::empty();
        #[cfg(feature = "hybrid-kem")]
        let items =
            items
                .chain(self.pq_hybrid_ironwood().map(|r| {
                    Uitem::Data(unified::Receiver::PQHybridIronwood(r.to_bytes().into()))
                }));
        items
            .chain(self.unknown.iter().map(|(typecode, data)| {
                Uitem::Data(unified::Receiver::Unknown {
                    typecode: *typecode,
                    data: data.clone(),
                })
            }))
            .chain({
                #[cfg(feature = "orchard")]
                {
                    self.orchard
                        .as_ref()
                        .map(|addr| {
                            Uitem::Data(unified::Receiver::Orchard(addr.to_raw_address_bytes()))
                        })
                        .into_iter()
                }
                #[cfg(not(feature = "orchard"))]
                {
                    core::iter::empty()
                }
            })
            .chain({
                #[cfg(feature = "sapling")]
                {
                    self.sapling
                        .as_ref()
                        .map(|pa| Uitem::Data(unified::Receiver::Sapling(pa.to_bytes())))
                        .into_iter()
                }
                #[cfg(not(feature = "sapling"))]
                {
                    core::iter::empty()
                }
            })
            .chain(self.transparent.as_ref().map(|taddr| match taddr {
                TransparentAddress::PublicKeyHash(data) => {
                    Uitem::Data(unified::Receiver::P2pkh(*data))
                }
                TransparentAddress::ScriptHash(data) => Uitem::Data(unified::Receiver::P2sh(*data)),
            }))
            .chain(
                self.pq_transparent
                    .map(|receiver| Uitem::Data(unified::Receiver::PqTransparent(receiver))),
            )
            .chain(
                self.expiry_height
                    .map(|h| Uitem::Metadata(MetadataItem::ExpiryHeight(h.into()))),
            )
            .chain(
                self.expiry_time
                    .map(|t| Uitem::Metadata(MetadataItem::ExpiryTime(t))),
            )
            .chain(self.unknown_metadata.iter().map(|(typecode, data)| {
                Uitem::Metadata(MetadataItem::Unknown {
                    typecode: *typecode,
                    data: data.clone(),
                })
            }))
            .collect()
    }

    /// Returns the string encoding of this [`UnifiedAddress`] for the given network.
    ///
    /// Uses the revision and prefix chosen by [`Self::to_zcash_address`].
    pub fn encode<P: consensus::Parameters>(&self, params: &P) -> String {
        self.to_zcash_address(params.network_type()).to_string()
    }

    /// Returns the string encoding of this [`UnifiedAddress`] for the given network at the
    /// given [ZIP 316] revision.
    ///
    /// Includes every receiver and metadata item. At Revision 2, an ambiguous receiver
    /// list keeps its decoded prefix, or uses `tu` when newly constructed.
    ///
    /// Returns [`UnifiedEncodingError::NotRepresentable`] if `revision` cannot encode
    /// every receiver and metadata item of this address. [`Revision::R0`] cannot encode
    /// expiry metadata, a post-quantum transparent receiver, or an address whose only
    /// receiver is transparent; every address has a [`Revision::R2`] encoding.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn encode_revision<P: consensus::Parameters>(
        &self,
        params: &P,
        revision: Revision,
    ) -> Result<String, UnifiedEncodingError> {
        self.to_zcash_address_revision(params.network_type(), revision)
            .map(|addr| addr.to_string())
    }

    /// Returns the set of receiver typecodes.
    pub fn receiver_types(&self) -> Vec<Typecode> {
        let result = core::iter::empty();
        #[cfg(feature = "orchard")]
        let result = result.chain(self.orchard.map(|_| Typecode::ORCHARD));
        #[cfg(feature = "hybrid-kem")]
        let result = result.chain(
            self.pq_hybrid_ironwood()
                .map(|_| Typecode::PQ_HYBRID_IRONWOOD),
        );
        #[cfg(feature = "sapling")]
        let result = result.chain(self.sapling.map(|_| Typecode::SAPLING));
        let result = result.chain(self.transparent.map(|taddr| match taddr {
            TransparentAddress::PublicKeyHash(_) => Typecode::P2PKH,
            TransparentAddress::ScriptHash(_) => Typecode::P2SH,
        }));
        let result = result.chain(
            self.pq_transparent
                .map(|_| Typecode::Data(DataTypecode::PqTransparent)),
        );
        let result = result.chain(
            self.unknown()
                .iter()
                .filter_map(|(typecode, _)| Typecode::try_from(*typecode).ok()),
        );
        result.collect()
    }

    /// Returns the set of receivers in the unified address, excluding unknown receiver types.
    ///
    /// A post-quantum transparent receiver is left out, because [`Receiver`] renders each
    /// receiver as the least-capable address that can carry it and no such address exists yet
    /// for a PQ commitment. Use [`Self::pq_transparent`] to read one.
    pub fn as_understood_receivers(&self) -> Vec<Receiver> {
        let result = core::iter::empty();
        #[cfg(feature = "orchard")]
        let result = result.chain(self.orchard.map(Receiver::Orchard));
        #[cfg(feature = "hybrid-kem")]
        let result = result.chain(self.hybrid.clone().map(Receiver::PQHybridIronwood));
        #[cfg(feature = "sapling")]
        let result = result.chain(self.sapling.map(Receiver::Sapling));
        let result = result.chain(self.transparent.map(Receiver::Transparent));
        result.collect()
    }
}

/// An enumeration of protocol-level receiver types.
///
/// While these correspond to unified address receiver types, this is a distinct type because it is
/// used to represent the protocol-level recipient of a transfer, instead of a part of an encoded
/// address.
pub enum Receiver {
    /// A hybrid Ironwood receiver always requires a Revision 2 address.
    #[cfg(feature = "hybrid-kem")]
    PQHybridIronwood(Box<crate::hybrid::PQHybridIronwood>),
    #[cfg(feature = "orchard")]
    Orchard(orchard::Address),
    #[cfg(feature = "sapling")]
    Sapling(PaymentAddress),
    Transparent(TransparentAddress),
}

impl Receiver {
    /// Converts this receiver to a [`ZcashAddress`] for the given network, using the
    /// least-capable address format that can carry it.
    ///
    /// An Orchard receiver becomes a Unified Address encoded at the given [ZIP 316]
    /// revision, a Sapling receiver becomes a Sapling address, and a transparent receiver
    /// becomes a transparent address. Every revision can encode a Unified Address with a
    /// single Orchard receiver. Hybrid receivers always use Revision 2.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    #[cfg_attr(not(feature = "orchard"), allow(unused_variables))]
    pub fn to_zcash_address_revision(
        &self,
        net: NetworkType,
        ua_revision: Revision,
    ) -> ZcashAddress {
        match self {
            #[cfg(feature = "hybrid-kem")]
            Receiver::PQHybridIronwood(r) => {
                UnifiedAddress::from_pq_hybrid_ironwood_receiver((**r).clone())
                    .to_zcash_address(net)
            }
            #[cfg(feature = "orchard")]
            Receiver::Orchard(addr) => {
                let receiver = Uitem::Data(unified::Receiver::Orchard(addr.to_raw_address_bytes()));
                let ua = unified::Address::try_from_items(ua_revision, vec![receiver]).expect(
                    "Every revision permits a unified address with a single Orchard receiver.",
                );
                ZcashAddress::from_unified(net, ua)
            }
            #[cfg(feature = "sapling")]
            Receiver::Sapling(addr) => ZcashAddress::from_sapling(net, addr.to_bytes()),
            Receiver::Transparent(TransparentAddress::PublicKeyHash(data)) => {
                ZcashAddress::from_transparent_p2pkh(net, *data)
            }
            Receiver::Transparent(TransparentAddress::ScriptHash(data)) => {
                ZcashAddress::from_transparent_p2sh(net, *data)
            }
        }
    }

    /// Converts this receiver to a [`ZcashAddress`] for the given network, using the
    /// least-capable address format that can carry it.
    ///
    /// An Orchard receiver becomes a Unified Address encoded at [ZIP 316]
    /// [`Revision::R0`], a Sapling receiver becomes a Sapling address, and a transparent
    /// receiver becomes a transparent address.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn to_zcash_address(&self, net: NetworkType) -> ZcashAddress {
        self.to_zcash_address_revision(net, Revision::R0)
    }

    /// Returns whether or not this receiver corresponds to `addr`, or is contained
    /// in `addr` when the latter is a Unified Address.
    pub fn corresponds(&self, addr: &ZcashAddress) -> bool {
        addr.matches_receiver(&match self {
            #[cfg(feature = "hybrid-kem")]
            Receiver::PQHybridIronwood(r) => {
                unified::Receiver::PQHybridIronwood(r.to_bytes().into())
            }
            #[cfg(feature = "orchard")]
            Receiver::Orchard(addr) => unified::Receiver::Orchard(addr.to_raw_address_bytes()),
            #[cfg(feature = "sapling")]
            Receiver::Sapling(addr) => unified::Receiver::Sapling(addr.to_bytes()),
            Receiver::Transparent(TransparentAddress::PublicKeyHash(data)) => {
                unified::Receiver::P2pkh(*data)
            }
            Receiver::Transparent(TransparentAddress::ScriptHash(data)) => {
                unified::Receiver::P2sh(*data)
            }
        })
    }
}

/// An address that funds can be sent to.
#[derive(Debug, PartialEq, Eq, Clone)]
pub enum Address {
    /// A Sapling payment address.
    #[cfg(feature = "sapling")]
    Sapling(Box<PaymentAddress>),

    /// A transparent address corresponding to either a public key hash or a script hash.
    Transparent(TransparentAddress),

    /// A [ZIP 316] Unified Address.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    Unified(Box<UnifiedAddress>),

    /// A [ZIP 320] transparent-source-only P2PKH address, or "TEX address".
    ///
    /// [ZIP 320]: https://zips.z.cash/zip-0320
    Tex([u8; 20]),
}

#[cfg(feature = "sapling")]
impl From<PaymentAddress> for Address {
    fn from(addr: PaymentAddress) -> Self {
        Address::Sapling(Box::new(addr))
    }
}

impl From<TransparentAddress> for Address {
    fn from(addr: TransparentAddress) -> Self {
        Address::Transparent(addr)
    }
}

impl From<UnifiedAddress> for Address {
    fn from(addr: UnifiedAddress) -> Self {
        Address::Unified(Box::new(addr))
    }
}

impl TryFromAddress for Address {
    type Error = &'static str;

    #[cfg(feature = "sapling")]
    fn try_from_sapling(
        _net: NetworkType,
        data: [u8; 43],
    ) -> Result<Self, ConversionError<Self::Error>> {
        let pa = PaymentAddress::from_bytes(&data).ok_or("Invalid Sapling payment address")?;
        Ok(pa.into())
    }

    fn try_from_unified(
        _net: NetworkType,
        ua: zcash_address::unified::Address,
    ) -> Result<Self, ConversionError<Self::Error>> {
        UnifiedAddress::try_from(ua)
            .map_err(ConversionError::User)
            .map(Address::from)
    }

    fn try_from_transparent_p2pkh(
        _net: NetworkType,
        data: [u8; 20],
    ) -> Result<Self, ConversionError<Self::Error>> {
        Ok(TransparentAddress::PublicKeyHash(data).into())
    }

    fn try_from_transparent_p2sh(
        _net: NetworkType,
        data: [u8; 20],
    ) -> Result<Self, ConversionError<Self::Error>> {
        Ok(TransparentAddress::ScriptHash(data).into())
    }

    fn try_from_tex(
        _net: NetworkType,
        data: [u8; 20],
    ) -> Result<Self, ConversionError<Self::Error>> {
        Ok(Address::Tex(data))
    }
}

impl Address {
    /// Attempts to decode an [`Address`] value from its [`ZcashAddress`] encoded representation.
    ///
    /// Returns `None` if any error is encountered in decoding. Use
    /// [`Self::try_from_zcash_address`] passing in `s.parse()?` if you need detailed
    /// error information.
    pub fn decode<P: consensus::Parameters>(params: &P, s: &str) -> Option<Self> {
        Self::try_from_zcash_address(params, s.parse::<ZcashAddress>().ok()?).ok()
    }

    /// Attempts to decode an [`Address`] value from its [`ZcashAddress`] encoded representation.
    pub fn try_from_zcash_address<P: consensus::Parameters>(
        params: &P,
        zaddr: ZcashAddress,
    ) -> Result<Self, ConversionError<&'static str>> {
        zaddr.convert_if_network(params.network_type())
    }

    /// Converts this [`Address`] to a [`ZcashAddress`].
    ///
    /// A unified address is encoded with every receiver and metadata item, at the given
    /// [ZIP 316] revision. Sapling, transparent, and TEX addresses have a single encoding
    /// and ignore `ua_revision`.
    ///
    /// Returns [`UnifiedEncodingError::NotRepresentable`] if this is a unified address
    /// that `ua_revision` cannot encode in full. [`Revision::R0`] cannot encode expiry
    /// metadata, a post-quantum transparent receiver, or an address whose only receiver
    /// is transparent; every address has a [`Revision::R2`] encoding.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn to_zcash_address_revision<P: consensus::Parameters>(
        &self,
        params: &P,
        ua_revision: Revision,
    ) -> Result<ZcashAddress, UnifiedEncodingError> {
        self.to_zcash_address_with(params.network_type(), |ua, net| {
            ua.to_zcash_address_revision(net, ua_revision)
        })
    }

    /// Converts this [`Address`] to its encoded [`ZcashAddress`] representation, using
    /// `encode_unified` to encode a unified address.
    fn to_zcash_address_with<E>(
        &self,
        net: NetworkType,
        encode_unified: impl FnOnce(&UnifiedAddress, NetworkType) -> Result<ZcashAddress, E>,
    ) -> Result<ZcashAddress, E> {
        Ok(match self {
            #[cfg(feature = "sapling")]
            Address::Sapling(pa) => ZcashAddress::from_sapling(net, pa.to_bytes()),
            Address::Transparent(addr) => match addr {
                TransparentAddress::PublicKeyHash(data) => {
                    ZcashAddress::from_transparent_p2pkh(net, *data)
                }
                TransparentAddress::ScriptHash(data) => {
                    ZcashAddress::from_transparent_p2sh(net, *data)
                }
            },
            Address::Unified(ua) => encode_unified(ua, net)?,
            Address::Tex(data) => ZcashAddress::from_tex(net, *data),
        })
    }

    /// Converts this [`Address`] to a [`ZcashAddress`].
    ///
    /// Unified addresses use the revision and prefix chosen by
    /// [`UnifiedAddress::to_zcash_address`]. Sapling, transparent, and TEX addresses
    /// have a single encoding.
    pub fn to_zcash_address<P: consensus::Parameters>(&self, params: &P) -> ZcashAddress {
        let result: Result<_, Infallible> =
            self.to_zcash_address_with(params.network_type(), |ua, net| {
                Ok(ua.to_zcash_address(net))
            });
        match result {
            Ok(addr) => addr,
            Err(e) => match e {},
        }
    }

    /// Returns the string encoding of this [`Address`].
    ///
    /// Unified addresses use the revision and prefix chosen by
    /// [`UnifiedAddress::to_zcash_address`]. Sapling, transparent, and TEX addresses
    /// have a single encoding.
    pub fn encode<P: consensus::Parameters>(&self, params: &P) -> String {
        self.to_zcash_address(params).to_string()
    }

    /// Returns the string encoding of this [`Address`].
    ///
    /// A unified address is encoded with every receiver and metadata item, at the given
    /// [ZIP 316] revision. Sapling, transparent, and TEX addresses have a single encoding
    /// and ignore `ua_revision`.
    ///
    /// Returns [`UnifiedEncodingError::NotRepresentable`] if this is a unified address
    /// that `ua_revision` cannot encode in full. [`Revision::R0`] cannot encode expiry
    /// metadata, a post-quantum transparent receiver, or an address whose only receiver
    /// is transparent; every address has a [`Revision::R2`] encoding.
    ///
    /// [ZIP 316]: https://zips.z.cash/zip-0316
    pub fn encode_revision<P: consensus::Parameters>(
        &self,
        params: &P,
        ua_revision: Revision,
    ) -> Result<String, UnifiedEncodingError> {
        self.to_zcash_address_revision(params, ua_revision)
            .map(|addr| addr.to_string())
    }

    /// Returns whether or not this [`Address`] can receive funds in the specified pool.
    pub fn can_receive_as(&self, pool_type: PoolType) -> bool {
        match self {
            #[cfg(feature = "sapling")]
            Address::Sapling(_) => {
                matches!(pool_type, PoolType::Shielded(ShieldedPool::Sapling))
            }
            Address::Transparent(_) | Address::Tex(_) => {
                matches!(pool_type, PoolType::Transparent)
            }
            Address::Unified(ua) => match pool_type {
                // A PQ receiver is left out until this crate can build an output paying one,
                // so that `can_receive_as` agrees with `to_transparent_address`.
                PoolType::Transparent => ua.has_transparent(),
                PoolType::Shielded(ShieldedPool::Sapling) => ua.has_sapling(),
                PoolType::Shielded(ShieldedPool::Orchard) => ua.has_orchard(),
                PoolType::Shielded(ShieldedPool::Ironwood) => {
                    ua.has_orchard() || ua.has_pq_hybrid_ironwood()
                }
            },
        }
    }

    /// Returns the transparent address corresponding to this address, if it is a transparent
    /// address, a Unified address with a transparent receiver, or ZIP 320 (TEX) address.
    pub fn to_transparent_address(&self) -> Option<TransparentAddress> {
        match self {
            #[cfg(feature = "sapling")]
            Address::Sapling(_) => None,
            Address::Transparent(addr) => Some(*addr),
            Address::Unified(ua) => ua.transparent().copied(),
            Address::Tex(addr_bytes) => Some(TransparentAddress::PublicKeyHash(*addr_bytes)),
        }
    }

    /// Returns the Sapling address corresponding to this address, if it is a ZIP 32-encoded
    /// Sapling address, or a Unified address with a Sapling receiver.
    #[cfg(feature = "sapling")]
    pub fn to_sapling_address(&self) -> Option<PaymentAddress> {
        match self {
            Address::Sapling(addr) => Some(**addr),
            Address::Transparent(_) => None,
            Address::Unified(ua) => ua.sapling().copied(),
            Address::Tex(_) => None,
        }
    }

    /// Returns the protocol-typed unified [`Receiver`]s of this address as a vector, ignoring the
    /// original encoding of the address.
    ///
    /// In the case that the underlying address is the [`Address::Unified`] variant, this is
    /// equivalent to [`UnifiedAddress::as_understood_receivers`] in that it does not return
    /// unknown receiver data.
    ///
    /// Note that this method eliminates the distinction between transparent addresses and the
    /// transparent receiving address for a TEX address; as such, it should only be used in cases
    /// where address uses are being detected in inspection of chain data, and NOT in any situation
    /// where a transaction sending to this address is being constructed.
    pub fn as_understood_unified_receivers(&self) -> Vec<Receiver> {
        match self {
            #[cfg(feature = "sapling")]
            Address::Sapling(addr) => vec![Receiver::Sapling(**addr)],
            Address::Transparent(addr) => vec![Receiver::Transparent(*addr)],
            Address::Unified(ua) => ua.as_understood_receivers(),
            Address::Tex(addr) => vec![Receiver::Transparent(TransparentAddress::PublicKeyHash(
                *addr,
            ))],
        }
    }
}

#[cfg(all(
    any(
        feature = "orchard",
        feature = "sapling",
        feature = "transparent-inputs"
    ),
    any(test, feature = "test-dependencies")
))]
#[cfg(feature = "zip32-addresses")]
#[cfg_attr(docsrs, doc(cfg(feature = "zip32-addresses")))]
pub mod testing {
    use proptest::prelude::*;
    use zcash_protocol::consensus::Network;

    use crate::keys::{UnifiedAddressRequest, testing::arb_unified_spending_key};

    use super::{Address, UnifiedAddress};

    #[cfg(feature = "sapling")]
    use sapling::testing::arb_payment_address;
    use transparent::address::testing::arb_transparent_addr;

    pub fn arb_unified_addr(
        params: Network,
        request: UnifiedAddressRequest,
    ) -> impl Strategy<Value = UnifiedAddress> {
        arb_unified_spending_key(params).prop_map(move |k| k.default_address(request).0)
    }

    #[cfg(feature = "sapling")]
    pub fn arb_addr(request: UnifiedAddressRequest) -> impl Strategy<Value = Address> {
        prop_oneof![
            arb_payment_address().prop_map(Address::from),
            arb_transparent_addr().prop_map(Address::Transparent),
            arb_unified_addr(Network::TestNetwork, request).prop_map(Address::from),
            proptest::array::uniform20(any::<u8>()).prop_map(Address::Tex),
        ]
    }

    #[cfg(not(feature = "sapling"))]
    pub fn arb_addr(request: UnifiedAddressRequest) -> impl Strategy<Value = Address> {
        return prop_oneof![
            arb_transparent_addr().prop_map(Address::Transparent),
            arb_unified_addr(Network::TestNetwork, request).prop_map(Address::from),
            proptest::array::uniform20(any::<u8>()).prop_map(Address::Tex),
        ];
    }
}

#[cfg(test)]
mod tests {
    use assert_matches::assert_matches;
    use transparent::address::TransparentAddress;
    use zcash_address::{
        test_vectors,
        unified::{self, Encoding, MetadataItem, MetadataTypecode, ParseError, Revision, Uitem},
    };
    use zcash_protocol::consensus::{BlockHeight, MAIN_NETWORK, NetworkType, TEST_NETWORK};

    use super::{Address, PruneError, UnifiedAddress};
    use crate::encoding::{UnifiedDecodingError, UnifiedEncodingError};

    #[cfg(all(feature = "sapling", feature = "zip32-addresses"))]
    use crate::keys::sapling;

    use zcash_address::unified::{DataTypecode, Typecode};

    #[cfg(all(
        feature = "zip32-addresses",
        any(feature = "orchard", feature = "sapling")
    ))]
    use zip32::AccountId;

    #[test]
    fn pq_transparent_receiver_survives_a_unified_address() {
        use zcash_address::unified::{
            self, Container, DataTypecode, Encoding, PqScheme, Revision, Typecode, Uitem,
        };

        use super::UnifiedAddress;
        use zcash_protocol::PoolType;

        let orchard = test_vectors::UNIFIED
            .iter()
            .find_map(|tv| tv.orchard_raw_addr)
            .expect("a test vector carries an Orchard receiver");
        let commitment = [0x5a; 32];

        // A PQ receiver arrives from an encoded address, is understood, and is rendered back.
        let parsed = unified::Address::try_from_items(
            Revision::R2,
            vec![
                Uitem::Data(unified::Receiver::Orchard(orchard)),
                Uitem::Data(unified::Receiver::PqTransparent(unified::PqReceiver::new(
                    PqScheme::Bonsai,
                    commitment,
                ))),
            ],
        )
        .expect("a PQ receiver beside a shielded one is well formed");
        let ua = UnifiedAddress::try_from(parsed.clone()).expect("the receivers are valid");

        assert!(ua.has_pq_transparent());
        assert_eq!(ua.pq_transparent(), Some((PqScheme::Bonsai, &commitment)));
        assert!(
            ua.receiver_types()
                .contains(&Typecode::Data(DataTypecode::PqTransparent))
        );
        // Nothing here builds an output paying a PQ receiver yet, so it does not make the
        // address a transparent recipient.
        assert!(!ua.has_transparent());
        assert!(!Address::from(ua.clone()).can_receive_as(PoolType::TRANSPARENT));
        // A PQ receiver has no single-receiver `Receiver` variant, so it is not an understood
        // receiver; `pq_transparent` reads it.
        assert!(
            ua.as_understood_receivers()
                .iter()
                .all(|receiver| !matches!(receiver, super::Receiver::Transparent(_)))
        );

        // The address renders at Revision 2, the only revision that defines a PQ receiver,
        // with the same items.
        let encoded = ua.encode(&MAIN_NETWORK);
        let reparsed = unified::Address::decode(&encoded)
            .map(|(_, _, address)| address)
            .expect("the rendered address decodes");
        assert_eq!(reparsed.revision(), Revision::R2);
        assert_eq!(reparsed.items_as_parsed(), parsed.items_as_parsed());
        assert_eq!(
            UnifiedAddress::try_from(reparsed).expect("the receivers are valid"),
            ua
        );
    }

    #[test]
    fn a_pq_only_address_is_a_revision_2_tu_address() {
        use alloc::string::ToString;
        use zcash_address::unified::{PqScheme, pq_lookup};
        use zcash_protocol::consensus::Parameters;

        let commitment = [0x2a; 32];
        let bare =
            UnifiedAddress::from_pq_transparent_receiver(PqScheme::Bonsai, commitment, None, None);
        let expiring = UnifiedAddress::from_pq_transparent_receiver(
            PqScheme::Bonsai,
            commitment,
            Some(BlockHeight::from_u32(3_000_000)),
            Some(1_900_000_000),
        );
        assert_eq!(
            expiring.expiry_height(),
            Some(BlockHeight::from_u32(3_000_000))
        );
        assert_eq!(expiring.expiry_time(), Some(1_900_000_000));

        // Revision 0 does not define a PQ receiver.
        assert_matches!(
            bare.to_zcash_address_revision(NetworkType::Main, Revision::R0),
            Err(UnifiedEncodingError::NotRepresentable {
                revision: Revision::R0,
                cause: ParseError::NotDefinedInRevision {
                    typecode: Typecode::Data(DataTypecode::PqTransparent),
                    revision: Revision::R0,
                },
            })
        );

        fn check<P: Parameters>(params: &P, hrp: &str, bare: &UnifiedAddress, ua: &UnifiedAddress) {
            let net = params.network_type();
            let encoded = ua.encode(params);
            assert!(encoded.starts_with(hrp), "{encoded}");

            // The address decodes back to itself, metadata included, through both the
            // Unified Address decoder and the general address decoder.
            assert_eq!(&UnifiedAddress::decode(params, &encoded).unwrap(), ua);
            let address = Address::decode(params, &encoded).expect("a PQ-only tu decodes");
            assert_matches!(&address, Address::Unified(decoded) if decoded.as_ref() == ua);

            // Every spelling names the key by the bare form.
            let lookup = pq_lookup::parse(&encoded, net).expect("a PQ-only tu is a lookup");
            assert_eq!(lookup.commitment(), &[0x2a; 32]);
            assert_eq!(lookup.canonical(), bare.encode(params));
        }

        for ua in [&bare, &expiring] {
            check(&MAIN_NETWORK, "tu1", &bare, ua);
            check(&TEST_NETWORK, "tutest1", &bare, ua);

            let regtest = ua.to_zcash_address(NetworkType::Regtest).to_string();
            assert!(regtest.starts_with("turegtest1"), "{regtest}");
            assert_eq!(
                pq_lookup::parse(&regtest, NetworkType::Regtest)
                    .unwrap()
                    .canonical(),
                bare.to_zcash_address(NetworkType::Regtest).to_string()
            );
        }
    }

    #[test]
    fn an_unknown_receiver_keeps_the_r2_prefix_and_the_orchard_fallback() {
        use unified::R2AddressPrefix::{ShieldedOnly, TransparentIncluding};
        let orchard = test_vectors::UNIFIED
            .iter()
            .find_map(|tv| tv.orchard_raw_addr)
            .unwrap();
        let items = vec![
            Uitem::Data(unified::Receiver::Orchard(orchard)),
            Uitem::Data(unified::Receiver::Unknown {
                typecode: UNASSIGNED_DATA_TYPECODE,
                data: UNKNOWN_RECEIVER_DATA.to_vec(),
            }),
        ];
        for prefix in [ShieldedOnly, TransparentIncluding] {
            let address = unified::Address::from_decoded_r2_items(prefix, items.clone()).unwrap();
            let encoded = address.encode(&NetworkType::Main);
            let wallet = UnifiedAddress::decode(&MAIN_NETWORK, &encoded).unwrap();
            #[cfg(feature = "orchard")]
            assert_eq!(wallet.orchard().unwrap().to_raw_address_bytes(), orchard);
            assert_eq!(wallet.encode(&MAIN_NETWORK), encoded);
            assert_eq!(
                wallet.encode_revision(&TEST_NETWORK, Revision::R2).unwrap(),
                address.encode(&NetworkType::Test)
            );
            let unchanged = wallet
                .prune_retaining(&wallet.receiver_types())
                .unwrap()
                .unwrap();
            assert_eq!(unchanged.encode(&MAIN_NETWORK), encoded);
            let pruned = wallet
                .prune_retaining(&[unassigned_data_typecode()])
                .unwrap()
                .unwrap();
            assert!(
                pruned
                    .encode_revision(&MAIN_NETWORK, Revision::R2)
                    .unwrap()
                    .starts_with("tu1")
            );
        }
    }

    /// ZIP 316 has a consumer ignore a receiver whose typecode it does not recognise, also
    /// beside a PQ receiver. The wallet keeps the unknown receiver and writes the address
    /// back unchanged.
    #[test]
    fn an_unknown_receiver_beside_a_pq_receiver_is_kept() {
        use zcash_address::unified::{PqReceiver, PqScheme};

        let commitment = [0x5a; 32];
        // A Producer must not write this address, so `try_from_items` refuses it.
        let encoded = unified::Address::try_from_decoded_items(
            Revision::R2,
            vec![
                Uitem::Data(unified::Receiver::PqTransparent(PqReceiver::new(
                    PqScheme::Bonsai,
                    commitment,
                ))),
                Uitem::Data(unified::Receiver::Unknown {
                    typecode: UNASSIGNED_DATA_TYPECODE,
                    data: UNKNOWN_RECEIVER_DATA.to_vec(),
                }),
            ],
        )
        .expect("a Consumer ignores an unknown receiver beside a PQ receiver")
        .encode(&NetworkType::Main);

        let ua = UnifiedAddress::decode(&MAIN_NETWORK, &encoded).expect("the address decodes");
        assert_eq!(ua.pq_transparent(), Some((PqScheme::Bonsai, &commitment)));
        assert_eq!(
            ua.unknown(),
            &[(UNASSIGNED_DATA_TYPECODE, UNKNOWN_RECEIVER_DATA.to_vec())]
        );
        assert_eq!(ua.encode(&MAIN_NETWORK), encoded);
    }

    /// The post-quantum transparent ZIP lets a Producer pair a post-quantum receiver only
    /// with an Orchard receiver. Attaching one to an address that holds a receiver of
    /// unknown typecode or a Sapling receiver therefore fails, although a decoder accepts an
    /// address that pairs a post-quantum receiver with an unknown one.
    #[test]
    fn attaching_a_pq_receiver_beside_an_unknown_or_sapling_receiver_fails() {
        use zcash_address::unified::{PqReceiver, PqScheme};

        let decode = |items: alloc::vec::Vec<Uitem<unified::Receiver>>| {
            let encoded = unified::Address::try_from_decoded_items(Revision::R2, items)
                .expect("a Consumer accepts the items")
                .encode(&NetworkType::Main);
            UnifiedAddress::decode(&MAIN_NETWORK, &encoded).expect("the address decodes")
        };
        let unknown = Uitem::Data(unified::Receiver::Unknown {
            typecode: UNASSIGNED_DATA_TYPECODE,
            data: UNKNOWN_RECEIVER_DATA.to_vec(),
        });
        let pq = Uitem::Data(unified::Receiver::PqTransparent(PqReceiver::new(
            PqScheme::Bonsai,
            [0x5a; 32],
        )));

        // An address with an unknown receiver alone, and one that pairs it with a
        // post-quantum receiver already.
        for items in [vec![unknown.clone()], vec![pq, unknown]] {
            assert_eq!(
                decode(items).with_pq_transparent_receiver(PqScheme::Bonsai, [1; 32]),
                Err(ParseError::InvalidPqCompanion(DataTypecode::Unknown(
                    UNASSIGNED_DATA_TYPECODE
                )))
            );
        }

        // A build without Sapling support carries a Sapling receiver as an unknown receiver.
        // The constructor parses it back as Sapling, which the companion rule forbids.
        let sapling = test_vectors::UNIFIED
            .iter()
            .find_map(|tv| tv.sapling_raw_addr)
            .expect("a test vector carries a Sapling receiver");
        assert_eq!(
            decode(vec![Uitem::Data(unified::Receiver::Sapling(sapling))])
                .with_pq_transparent_receiver(PqScheme::Bonsai, [1; 32]),
            Err(ParseError::InvalidPqCompanion(DataTypecode::Sapling))
        );
    }

    #[test]
    fn a_pq_receiver_is_refused_in_a_shielded_only_address() {
        // This crate's encoder never writes a PQ receiver under `zu`, so the shared vectors
        // supply one.
        let vectors: serde_json::Value =
            serde_json::from_str(zcash_address::unified::pq_lookup::TEST_VECTORS_JSON).unwrap();
        let case = vectors["cases"]
            .as_array()
            .unwrap()
            .iter()
            .find(|case| case["name"] == "pq_in_zu" && case["network"] == "main")
            .expect("mainnet pq_in_zu vector");
        let zu = case["address"].as_str().unwrap();
        assert_matches!(
            unified::Address::decode(zu),
            Err(ParseError::TransparentReceiverInR2Address)
        );
        assert!(Address::decode(&MAIN_NETWORK, zu).is_none());
    }

    /// Every shared lookup vector that a ZIP 316 parser accepts also passes this crate's
    /// strict decoder, which parses each Orchard receiver as a point on the curve. A vector
    /// with an invalid Orchard receiver would mean `ua_valid` describes the container alone.
    #[test]
    #[cfg(feature = "orchard")]
    fn valid_lookup_vectors_pass_the_strict_decoder() {
        use zcash_protocol::consensus::NetworkType;

        let vectors: serde_json::Value =
            serde_json::from_str(zcash_address::unified::pq_lookup::TEST_VECTORS_JSON).unwrap();
        let mut checked = 0;
        let mut with_orchard = 0;
        for case in vectors["cases"].as_array().unwrap() {
            if !case["ua_valid"].as_bool().unwrap() {
                continue;
            }
            let name = case["name"].as_str().unwrap();
            let net = match case["network"].as_str().unwrap() {
                "main" => NetworkType::Main,
                "test" => NetworkType::Test,
                "regtest" => NetworkType::Regtest,
                other => panic!("unknown network {other}"),
            };
            let address = case["address"].as_str().unwrap();
            let (found, _, container) = unified::Address::decode(address)
                .unwrap_or_else(|e| panic!("{name} ({net:?}): {e}"));
            assert_eq!(found, net, "{name}");
            let ua = UnifiedAddress::try_from(container)
                .unwrap_or_else(|e| panic!("{name} ({net:?}): strict decoding failed: {e}"));
            checked += 1;
            if ua.has_orchard() {
                with_orchard += 1;
            }
        }
        assert!(checked > 0);
        assert!(
            with_orchard > 0,
            "no valid vector carries an Orchard receiver"
        );
    }

    #[test]
    #[cfg(feature = "orchard")]
    fn attaching_a_pq_transparent_receiver_replaces_one_of_its_scheme() {
        use zcash_address::unified::PqScheme;

        use super::UnifiedAddress;

        let orchard_bytes = test_vectors::UNIFIED
            .iter()
            .find_map(|tv| tv.orchard_raw_addr)
            .expect("a test vector carries an Orchard receiver");
        let orchard = Option::from(orchard::Address::from_raw_address_bytes(&orchard_bytes))
            .expect("the vector's Orchard receiver is valid");

        #[cfg(feature = "sapling")]
        let ua = UnifiedAddress::from_receivers(Some(orchard), None, None, None, None)
            .expect("an Orchard receiver is a shielded receiver");
        #[cfg(not(feature = "sapling"))]
        let ua = UnifiedAddress::from_receivers(Some(orchard), None, None, None)
            .expect("an Orchard receiver is a shielded receiver");
        assert!(!ua.has_pq_transparent());

        // A second receiver of the same scheme replaces the first.
        let ua = ua
            .with_pq_transparent_receiver(PqScheme::Bonsai, [1; 32])
            .expect("Bonsai alongside Orchard is valid")
            .with_pq_transparent_receiver(PqScheme::Bonsai, [3; 32])
            .expect("replacing the Bonsai receiver keeps the address valid");
        assert_eq!(ua.pq_transparent(), Some((PqScheme::Bonsai, &[3; 32])));
        assert_eq!(ua.receiver_types().len(), 2);

        // Attaching Bonsai to an address with a legacy transparent receiver is rejected.
        #[cfg(feature = "sapling")]
        let with_p2pkh = UnifiedAddress::from_receivers(
            Some(orchard),
            None,
            Some(TransparentAddress::PublicKeyHash([0; 20])),
            None,
            None,
        )
        .unwrap();
        #[cfg(not(feature = "sapling"))]
        let with_p2pkh = UnifiedAddress::from_receivers(
            Some(orchard),
            Some(TransparentAddress::PublicKeyHash([0; 20])),
            None,
            None,
        )
        .unwrap();
        assert_eq!(
            with_p2pkh.with_pq_transparent_receiver(PqScheme::Bonsai, [9; 32]),
            Err(ParseError::InvalidPqCompanion(
                zcash_address::unified::DataTypecode::P2pkh
            ))
        );
    }

    /// Revision 0 does not define a post-quantum receiver, so encoding chooses Revision 2
    /// for an address with one and refuses an explicit request for Revision 0.
    #[test]
    #[cfg(feature = "orchard")]
    fn an_address_with_a_pq_receiver_encodes_at_revision_2() {
        use zcash_address::unified::PqScheme;

        let orchard_bytes = test_vectors::UNIFIED
            .iter()
            .find_map(|tv| tv.orchard_raw_addr)
            .expect("a test vector carries an Orchard receiver");
        let orchard = Option::from(orchard::Address::from_raw_address_bytes(&orchard_bytes))
            .expect("the vector's Orchard receiver is valid");
        #[cfg(feature = "sapling")]
        let orchard_only = UnifiedAddress::from_receivers(Some(orchard), None, None, None, None)
            .expect("an Orchard receiver is a shielded receiver");
        #[cfg(not(feature = "sapling"))]
        let orchard_only = UnifiedAddress::from_receivers(Some(orchard), None, None, None)
            .expect("an Orchard receiver is a shielded receiver");

        // An address without a PQ receiver keeps its Revision 0 encoding.
        assert!(orchard_only.encode(&MAIN_NETWORK).starts_with("u1"));

        let mixed = orchard_only
            .with_pq_transparent_receiver(PqScheme::Bonsai, [7; 32])
            .expect("Bonsai alongside Orchard is valid");
        let encoded = mixed.encode(&MAIN_NETWORK);
        assert!(encoded.starts_with("tu1"), "{encoded}");
        assert_eq!(Address::from(mixed.clone()).encode(&MAIN_NETWORK), encoded);
        assert_eq!(
            UnifiedAddress::decode(&MAIN_NETWORK, &encoded),
            Ok(mixed.clone())
        );
        assert_eq!(
            unified::Address::decode(&encoded).map(|(_, revision, _)| revision),
            Ok(Revision::R2)
        );

        assert_eq!(
            mixed.encode_revision(&MAIN_NETWORK, Revision::R0),
            Err(UnifiedEncodingError::NotRepresentable {
                revision: Revision::R0,
                cause: ParseError::NotDefinedInRevision {
                    typecode: Typecode::Data(DataTypecode::PqTransparent),
                    revision: Revision::R0,
                },
            })
        );
    }

    #[test]
    #[cfg(any(feature = "orchard", feature = "sapling"))]
    #[cfg(feature = "zip32-addresses")]
    fn ua_round_trip() {
        #[cfg(feature = "orchard")]
        let orchard = {
            let sk =
                orchard::keys::SpendingKey::from_zip32_seed(&[0; 32], 0, AccountId::ZERO).unwrap();
            let fvk = orchard::keys::FullViewingKey::from(&sk);
            Some(fvk.address_at(0u32, orchard::keys::Scope::External))
        };

        #[cfg(feature = "sapling")]
        let sapling = {
            let extsk = sapling::spending_key(&[0; 32], 0, AccountId::ZERO);
            let dfvk = extsk.to_diversifiable_full_viewing_key();
            Some(dfvk.default_address().1)
        };

        // Every encoding must retain the transparent receiver alongside the shielded ones.
        for transparent in [None, Some(TransparentAddress::PublicKeyHash([0; 20]))] {
            #[cfg(all(feature = "orchard", feature = "sapling"))]
            let ua =
                UnifiedAddress::from_receivers(orchard, sapling, transparent, None, None).unwrap();

            #[cfg(all(not(feature = "orchard"), feature = "sapling"))]
            let ua = UnifiedAddress::from_receivers(sapling, transparent, None, None).unwrap();

            #[cfg(all(feature = "orchard", not(feature = "sapling")))]
            let ua = UnifiedAddress::from_receivers(orchard, transparent, None, None).unwrap();

            let addr = Address::from(ua);
            assert_eq!(
                Address::decode(&MAIN_NETWORK, &addr.encode(&MAIN_NETWORK)),
                Some(addr.clone())
            );
            for revision in [Revision::R0, Revision::R2] {
                let addr_str = addr.encode_revision(&MAIN_NETWORK, revision).expect(
                    "a shielded address without metadata has an encoding at every revision",
                );
                assert_eq!(
                    Address::decode(&MAIN_NETWORK, &addr_str),
                    Some(addr.clone())
                );
            }
        }
    }

    #[test]
    #[cfg(not(any(feature = "orchard", feature = "sapling")))]
    fn ua_round_trip() {
        let transparent = None;
        assert_eq!(
            UnifiedAddress::from_receivers(transparent, None, None),
            None
        )
    }

    #[test]
    fn ua_parsing() {
        for tv in test_vectors::UNIFIED {
            match Address::decode(&MAIN_NETWORK, tv.unified_addr) {
                Some(Address::Unified(ua)) => {
                    assert_eq!(
                        ua.has_transparent(),
                        tv.p2pkh_bytes.is_some() || tv.p2sh_bytes.is_some()
                    );
                    #[cfg(feature = "sapling")]
                    assert_eq!(ua.has_sapling(), tv.sapling_raw_addr.is_some());
                    #[cfg(feature = "orchard")]
                    assert_eq!(ua.has_orchard(), tv.orchard_raw_addr.is_some());
                }
                Some(_) => {
                    panic!(
                        "{} did not decode to a unified address value.",
                        tv.unified_addr
                    );
                }
                None => {
                    panic!(
                        "Failed to decode unified address from test vector: {}",
                        tv.unified_addr
                    );
                }
            }
        }
    }

    #[test]
    fn r0_test_vectors_reencode_identically() {
        for tv in test_vectors::UNIFIED {
            let ua = UnifiedAddress::decode(&MAIN_NETWORK, tv.unified_addr)
                .expect("test vector is a valid unified address");
            assert_eq!(
                ua.encode_revision(&MAIN_NETWORK, Revision::R0).as_deref(),
                Ok(tv.unified_addr),
            );
            // Revision 0 can represent every test vector, so it is the compatible choice.
            assert_eq!(ua.encode(&MAIN_NETWORK), tv.unified_addr,);
        }
    }

    /// The lowest data typecode that neither ZIP 316 nor this crate assigns to a receiver
    /// type. This crate parses 0x04 as `PQ_FORMAT_0_TYPECODE`.
    const UNASSIGNED_DATA_TYPECODE: u32 = 0x06;
    /// The lowest metadata typecode in the ZIP 316 SHOULD-understand range.
    const SHOULD_UNDERSTAND_METADATA_TYPECODE: u32 = 0xC0;
    /// Payload bytes for the unknown items in the pruning tests.
    const UNKNOWN_ITEM_DATA: [u8; 4] = [0xAB; 4];
    /// Payload bytes for an unknown receiver that, alone in an address, meets the minimum
    /// encoded length.
    const UNKNOWN_RECEIVER_DATA: [u8; 32] = [0xCD; 32];
    /// Hash bytes for the P2PKH receiver in the pruning tests.
    const P2PKH_HASH: [u8; 20] = [0x11; 20];
    /// Expiry height for the pruning tests.
    const EXPIRY_HEIGHT: u32 = 3_000_000;

    /// A Revision 2 address with a P2PKH receiver, an unknown receiver that holds
    /// `receiver_data`, and an unknown SHOULD-understand metadata item.
    fn address_with_unknown_items(receiver_data: &[u8]) -> UnifiedAddress {
        let container = unified::Address::try_from_items(
            Revision::R2,
            vec![
                Uitem::Data(unified::Receiver::P2pkh(P2PKH_HASH)),
                Uitem::Data(unified::Receiver::Unknown {
                    typecode: UNASSIGNED_DATA_TYPECODE,
                    data: receiver_data.to_vec(),
                }),
                Uitem::Metadata(MetadataItem::Unknown {
                    typecode: SHOULD_UNDERSTAND_METADATA_TYPECODE,
                    data: UNKNOWN_ITEM_DATA.to_vec(),
                }),
            ],
        )
        .expect("the items form a valid Revision 2 address");
        UnifiedAddress::try_from(container).expect("the receivers are valid")
    }

    fn unassigned_data_typecode() -> Typecode {
        Typecode::try_from(UNASSIGNED_DATA_TYPECODE).unwrap()
    }

    fn should_understand_metadata_typecode() -> Typecode {
        Typecode::try_from(SHOULD_UNDERSTAND_METADATA_TYPECODE).unwrap()
    }

    #[test]
    fn prune_retaining_removes_unrequested_items() {
        let ua = address_with_unknown_items(&UNKNOWN_RECEIVER_DATA);

        let pruned = ua
            .prune_retaining(&[unassigned_data_typecode()])
            .unwrap()
            .expect("the unknown receiver remains");
        assert!(!pruned.has_transparent());
        assert_eq!(
            pruned.unknown(),
            &[(UNASSIGNED_DATA_TYPECODE, UNKNOWN_RECEIVER_DATA.to_vec())]
        );
        // The SHOULD-understand metadata item is removed, and the result round-trips.
        assert_eq!(
            UnifiedAddress::decode(&MAIN_NETWORK, &pruned.encode(&MAIN_NETWORK)),
            Ok(pruned.clone())
        );

        let pruned = ua
            .prune_retaining(&[Typecode::P2PKH])
            .unwrap()
            .expect("the transparent receiver remains");
        assert_eq!(
            pruned.transparent(),
            Some(&TransparentAddress::PublicKeyHash(P2PKH_HASH))
        );
        assert!(pruned.unknown().is_empty());
    }

    #[test]
    fn pruned_expiring_address_compares_equal_after_reloading() {
        use unified::R2AddressPrefix::ShieldedOnly;

        for expiry in [
            MetadataItem::ExpiryHeight(EXPIRY_HEIGHT),
            MetadataItem::ExpiryTime(1_700_000_000),
        ] {
            let keep = [unassigned_data_typecode(), expiry.typecode().into()];
            let remaining = vec![
                Uitem::Data(unified::Receiver::Unknown {
                    typecode: UNASSIGNED_DATA_TYPECODE,
                    data: UNKNOWN_RECEIVER_DATA.to_vec(),
                }),
                Uitem::Metadata(expiry),
            ];
            let mut items = remaining.clone();
            items.push(Uitem::Data(unified::Receiver::P2pkh(P2PKH_HASH)));
            let original = unified::Address::try_from_items(Revision::R2, items).unwrap();
            let wallet = UnifiedAddress::try_from(original).unwrap();
            let pruned = wallet.prune_retaining(&keep).unwrap().unwrap();
            let encoded = pruned.encode(&MAIN_NETWORK);
            assert!(encoded.starts_with("tu1"));
            assert_eq!(
                UnifiedAddress::decode(&MAIN_NETWORK, &encoded).unwrap(),
                pruned
            );

            let shielded =
                unified::Address::from_decoded_r2_items(ShieldedOnly, remaining).unwrap();
            let zu = shielded.encode(&NetworkType::Main);
            let wallet = UnifiedAddress::decode(&MAIN_NETWORK, &zu).unwrap();
            assert_eq!(wallet.encode(&MAIN_NETWORK), zu);
            assert_ne!(wallet, pruned);
        }
    }

    #[test]
    fn prune_retaining_to_unencodable_address_is_error() {
        let ua = address_with_unknown_items(&UNKNOWN_ITEM_DATA);
        assert_matches!(
            ua.prune_retaining(&[unassigned_data_typecode()]),
            Err(PruneError::NotRepresentable(
                ParseError::InvalidEncodedLength(_)
            ))
        );
    }

    #[test]
    fn prune_retaining_to_every_item_type_is_identity() {
        let ua = address_with_unknown_items(&UNKNOWN_RECEIVER_DATA);
        assert_eq!(
            ua.prune_retaining(&[
                Typecode::P2PKH,
                unassigned_data_typecode(),
                should_understand_metadata_typecode(),
            ]),
            Ok(Some(ua))
        );
    }

    #[test]
    fn prune_retaining_without_receivers_is_none() {
        let ua = address_with_unknown_items(&UNKNOWN_RECEIVER_DATA);
        assert_eq!(ua.prune_retaining(&[]), Ok(None));
        assert_eq!(
            ua.prune_retaining(&[should_understand_metadata_typecode()]),
            Ok(None)
        );
    }

    #[test]
    fn prune_retaining_retains_must_understand_metadata() {
        let ua = UnifiedAddress::from_receivers(
            #[cfg(feature = "orchard")]
            None,
            #[cfg(feature = "sapling")]
            None,
            Some(TransparentAddress::PublicKeyHash(P2PKH_HASH)),
            Some(BlockHeight::from_u32(EXPIRY_HEIGHT)),
            None,
        )
        .expect("a transparent-only unified address is valid");

        assert_eq!(
            ua.prune_retaining(&[Typecode::P2PKH]),
            Err(PruneError::MustUnderstandMetadata(
                MetadataTypecode::ExpiryHeight
            ))
        );
        // An address without receivers still may not drop MUST-understand metadata.
        assert_eq!(
            ua.prune_retaining(&[]),
            Err(PruneError::MustUnderstandMetadata(
                MetadataTypecode::ExpiryHeight
            ))
        );
        assert_eq!(
            ua.prune_retaining(&[Typecode::P2PKH, MetadataTypecode::ExpiryHeight.into()]),
            Ok(Some(ua))
        );
    }

    #[test]
    #[cfg(feature = "orchard")]
    #[cfg(feature = "zip32-addresses")]
    fn prune_retaining_removes_transparent_receiver() {
        let sk = orchard::keys::SpendingKey::from_zip32_seed(&[0; 32], 0, AccountId::ZERO).unwrap();
        let orchard = orchard::keys::FullViewingKey::from(&sk)
            .address_at(0u32, orchard::keys::Scope::External);
        let ua = UnifiedAddress::from_receivers(
            Some(orchard),
            #[cfg(feature = "sapling")]
            None,
            Some(TransparentAddress::PublicKeyHash(P2PKH_HASH)),
            None,
            None,
        )
        .unwrap();

        let pruned = ua
            .prune_retaining(&[Typecode::ORCHARD])
            .unwrap()
            .expect("the Orchard receiver remains");
        assert_eq!(pruned.orchard(), Some(&orchard));
        assert!(!pruned.has_transparent());
        assert_eq!(
            UnifiedAddress::decode(&MAIN_NETWORK, &pruned.encode(&MAIN_NETWORK)),
            Ok(pruned)
        );
    }

    #[test]
    fn decode_reports_structured_errors() {
        let tv = &test_vectors::UNIFIED[0];
        assert_eq!(
            UnifiedAddress::decode(&TEST_NETWORK, tv.unified_addr),
            Err(UnifiedDecodingError::NetworkMismatch {
                expected: NetworkType::Test,
                actual: NetworkType::Main,
            })
        );

        assert_matches!(
            UnifiedAddress::decode(&MAIN_NETWORK, "not an address"),
            Err(UnifiedDecodingError::Parse(_))
        );

        // An Orchard receiver whose bytes do not encode a valid Orchard address.
        const INVALID_ORCHARD_RECEIVER: [u8; 43] = [0xff; 43];
        let invalid = unified::Address::try_from_items(
            Revision::R0,
            vec![Uitem::Data(unified::Receiver::Orchard(
                INVALID_ORCHARD_RECEIVER,
            ))],
        )
        .unwrap()
        .encode(&NetworkType::Main);
        #[cfg(feature = "orchard")]
        assert_eq!(
            UnifiedAddress::decode(&MAIN_NETWORK, &invalid),
            Err(UnifiedDecodingError::InvalidItem(Typecode::ORCHARD))
        );
        #[cfg(not(feature = "orchard"))]
        assert!(UnifiedAddress::decode(&MAIN_NETWORK, &invalid).is_ok());
    }

    #[test]
    fn transparent_only_address_has_no_r0_encoding() {
        let ua = UnifiedAddress::from_receivers(
            #[cfg(feature = "orchard")]
            None,
            #[cfg(feature = "sapling")]
            None,
            Some(TransparentAddress::PublicKeyHash([0; 20])),
            None,
            None,
        )
        .expect("a transparent-only unified address is valid");

        assert_eq!(
            ua.encode_revision(&MAIN_NETWORK, Revision::R0),
            Err(UnifiedEncodingError::NotRepresentable {
                revision: Revision::R0,
                cause: ParseError::OnlyTransparent,
            })
        );
        let encoded = ua
            .encode_revision(&MAIN_NETWORK, Revision::R2)
            .expect("every address has a Revision 2 encoding");
        // Revision 2 is the only revision that can represent this address.
        assert_eq!(ua.encode(&MAIN_NETWORK), encoded);
        assert_eq!(UnifiedAddress::decode(&MAIN_NETWORK, &encoded), Ok(ua));
    }
}

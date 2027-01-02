//! Orchard's leaf and root bindings for the binary circuit, and its delegated hashes.
//!
//! Halo 2 supplies the synthesis traversal, and its BLAKE2b gadget finds the hashes
//! that it delegated. This module interprets the leaf and root regions according to
//! the JoinSplit statement, and checks the hashes against the protocol's schedule.

use alloc::{collections::BTreeMap, format, string::String, vec::Vec};

use crate::backend::halo2_gadgets::utilities::hinoki::blake2b::binary::{
    CapturedHash, CapturedHashes,
};
use crate::backend::halo2_proofs::plonk::{Circuit, ConstraintSystem};
use hinoki::{CellAddress, CircuitLayout, advice_column_index};

use super::super::{
    Config, Fp, IronwoodJoinSplit, PRF_EXPAND_PERSONALIZATION, ROOT_LIMBS, ROOT_REGION,
    bonsai_payment, payment::LEAF_REGION, row_log,
};
use super::preimages;

/// Each membership leaf hashes the commitment and rho.
pub(super) const LEAF_FIELDS: usize = 2;

/// The cells of a JoinSplit of `N` inputs that the binary circuit binds.
#[derive(Debug)]
pub(crate) struct Layout<const N: usize> {
    pub(crate) leaves: [[CellAddress; LEAF_FIELDS]; N],
    pub(crate) roots: [[CellAddress; ROOT_LIMBS]; N],
    /// Every delegated BLAKE2b call, in synthesis order.
    pub(crate) hashes: Vec<CapturedHash>,
    /// The cells of a payment's signature check, which no other statement has.
    pub(super) signature: Vec<CellAddress>,
    /// The circuit as the synthesis that found these cells left it. A key
    /// is compiled from it, so that the circuit is synthesized once.
    pub(crate) synthesized: CircuitLayout,
}

impl<const N: usize> Layout<N> {
    pub(super) fn from_circuit<const BINARY_BLAKE2B: bool>(
        circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
    ) -> Result<Self, String> {
        let config = Config::<N>::configure::<BINARY_BLAKE2B>(&mut ConstraintSystem::default());
        let lengths = preimages::lengths(N, N);
        let lengths = BINARY_BLAKE2B.then_some(&lengths[..]);
        Self::discover(row_log(N, N), circuit, &config, lengths)
    }

    /// Find the cells of a circuit over `2^k` rows that is built on `config`. If it
    /// delegates its hashes, they must have `hash_lengths`.
    pub(crate) fn discover<C: Circuit<Fp>, const M: usize>(
        k: u32,
        circuit: &C,
        config: &Config<N, M>,
        hash_lengths: Option<&[usize]>,
    ) -> Result<Self, String> {
        let mut cs = ConstraintSystem::default();
        let configured = C::configure(&mut cs);
        Self::discover_configured(k, circuit, (cs, configured), config, hash_lengths)
    }

    /// [`Self::discover`], for a circuit that is configured already:
    /// `configured` is a constraint system and what the circuit's
    /// `configure` returned for it, of which `config` is a part or a copy.
    /// The circuit is then configured once for its key.
    pub(crate) fn discover_configured<C: Circuit<Fp>, const M: usize>(
        k: u32,
        circuit: &C,
        (cs, configured): (ConstraintSystem<Fp>, C::Config),
        config: &Config<N, M>,
        hash_lengths: Option<&[usize]>,
    ) -> Result<Self, String> {
        // Every lane shares the capture columns of the first.
        let mut hashes = config.input_hashes[0]
            .binary_capture()
            .map(CapturedHashes::new);
        let mut leaves = BTreeMap::<_, Vec<CellAddress>>::new();
        let mut roots = BTreeMap::<_, Vec<CellAddress>>::new();
        let mut signature = Vec::new();
        let visit = |region: usize, name: &str, cell: CellAddress| {
            if name == LEAF_REGION {
                leaves.entry(region).or_default().push(cell);
            } else if name == ROOT_REGION {
                roots.entry(region).or_default().push(cell);
            } else if name == bonsai_payment::REGION {
                signature.push(cell);
            }
            if let Some(hashes) = &mut hashes {
                hashes.visit(region, cell);
            }
        };
        let synthesized = CircuitLayout::from_configured(k, circuit, cs, configured, visit)
            .map_err(|error| format!("recovery layout synthesis: {error:?}"))?;
        // Key generation looks for missing bindings only where the circuit requires them.
        if synthesized
            .binary_binding_context(config.membership)
            .is_none()
        {
            return Err("recovery membership cells do not require binary bindings".into());
        }
        let membership = advice_column_index(config.membership);

        let leaves: [[CellAddress; LEAF_FIELDS]; N] = leaves
            .into_values()
            .map(|mut cells| {
                cells.sort_unstable_by_key(|&(_, row)| row);
                cells
                    .try_into()
                    .map_err(|_| String::from("expected cmx and rho in each recovery leaf"))
            })
            .collect::<Result<Vec<_>, _>>()?
            .try_into()
            .map_err(|_| String::from("expected one recovery leaf per input"))?;

        let roots: [[CellAddress; ROOT_LIMBS]; N] = roots
            .into_values()
            .map(|mut cells| {
                cells.sort_unstable_by_key(|&(_, row)| row);
                cells
                    .try_into()
                    .map_err(|_| String::from("expected all limbs of each recovery root"))
            })
            .collect::<Result<Vec<_>, _>>()?
            .try_into()
            .map_err(|_| String::from("expected one recovery root per input"))?;
        if leaves
            .iter()
            .flatten()
            .chain(roots.iter().flatten())
            .any(|&(column, _)| column != membership)
        {
            return Err("recovery leaf or root cell outside the membership column".into());
        }

        // The binary circuit binds these cells in the order of their rows, which orders
        // them only within one column.
        if signature.iter().any(|&(column, _)| column != membership) {
            return Err("signature check cell outside the membership column".into());
        }
        signature.sort_unstable_by_key(|&(_, row)| row);

        let hashes = match (hashes, hash_lengths) {
            (Some(hashes), Some(lengths)) => {
                let mut hashes = hashes.finish()?;
                if hashes.len() != lengths.len() {
                    return Err("expected every delegated BLAKE2b call".into());
                }
                if hashes
                    .iter()
                    .any(|hash| hash.personalization() != PRF_EXPAND_PERSONALIZATION)
                {
                    return Err("unexpected recovery PRFexpand personalization".into());
                }
                if hashes
                    .iter()
                    .map(CapturedHash::message_bytes)
                    .ne(lengths.iter().copied())
                {
                    return Err(
                        "captured BLAKE2b lengths differ from the protocol call order".into(),
                    );
                }
                if !signature.is_empty() {
                    hashes
                        .get_mut(preimages::PAYMENT_EXTERNAL_RIVK_CALL)
                        .ok_or("missing payment external rivk")?
                        .set_suffix(bonsai_payment::RIVK_SUFFIX)?;
                }
                hashes
            }
            (None, None) => Vec::new(),
            _ => return Err("missing or unexpected recovery BLAKE2b capture".into()),
        };
        Ok(Self {
            leaves,
            roots,
            hashes,
            signature,
            synthesized,
        })
    }
}

//! Orchard's leaf and root bindings for the binary circuit, and its delegated hashes.
//!
//! Halo 2 supplies the synthesis traversal, and its BLAKE2b gadget finds the hashes
//! that it delegated. This module interprets the leaf and root regions according to
//! the recovery statement, and checks the hashes against the protocol's schedule.

use alloc::{collections::BTreeMap, format, string::String, vec::Vec};

use crate::backend::halo2_gadgets::blake2b::binary::{CapturedHash, CapturedHashes};
use crate::backend::halo2_proofs::plonk::{
    Advice, Circuit, Column, ConstraintSystem,
    hinoki::{CellAddress, CircuitLayout, advice_column_index},
};

use super::super::{
    Config, Fp, IronwoodJoinSplit, PRF_EXPAND_PERSONALIZATION, ROOT_LIMBS, ROOT_REGION,
    payment::LEAF_REGION, row_log,
};
use super::preimages;

/// Each membership leaf hashes the commitment and rho.
pub(in crate::circuit::halo2::recovery) const LEAF_FIELDS: usize = 2;

/// The cells of a JoinSplit with `N` inputs and `N` outputs that the binary
/// circuit binds.
#[derive(Debug)]
pub(in crate::circuit::halo2::recovery) struct Layout<const N: usize> {
    pub(in crate::circuit::halo2::recovery) leaves: [[CellAddress; LEAF_FIELDS]; N],
    pub(in crate::circuit::halo2::recovery) roots: [[CellAddress; ROOT_LIMBS]; N],
    /// Every delegated BLAKE2b call, in synthesis order.
    pub(in crate::circuit::halo2::recovery) hashes: Vec<CapturedHash>,
}

impl<const N: usize> Layout<N> {
    pub(super) fn from_circuit<const BINARY_BLAKE2B: bool>(
        circuit: &IronwoodJoinSplit<N, BINARY_BLAKE2B>,
    ) -> Result<Self, String> {
        let config = Config::<N>::configure::<BINARY_BLAKE2B>(&mut ConstraintSystem::default());
        let lengths = preimages::lengths(N);
        let (layout, _) = Self::discover(
            circuit,
            &config,
            BINARY_BLAKE2B.then_some(&lengths[..]),
            None,
        )?;
        Ok(layout)
    }

    /// Find the cells of a circuit built on `config`: its leaves, roots and
    /// delegated hashes, which must have `hash_lengths` when the circuit captures
    /// them, and the cells that it assigns in the region `extra`, in the given
    /// column, sorted by row.
    pub(in crate::circuit::halo2::recovery) fn discover<C: Circuit<Fp>>(
        circuit: &C,
        config: &Config<N>,
        hash_lengths: Option<&[usize]>,
        extra: Option<(&str, Column<Advice>)>,
    ) -> Result<(Self, Vec<CellAddress>), String> {
        // Every lane shares the capture columns of the first.
        let mut hashes = config.input_hashes[0]
            .binary_capture()
            .map(CapturedHashes::new);
        let mut leaves = BTreeMap::<_, Vec<CellAddress>>::new();
        let mut roots = BTreeMap::<_, Vec<CellAddress>>::new();
        let mut extra_cells = Vec::new();
        let synthesized = CircuitLayout::from_circuit(row_log(N), circuit, |region, name, cell| {
            if name == LEAF_REGION {
                leaves.entry(region).or_default().push(cell);
            } else if name == ROOT_REGION {
                roots.entry(region).or_default().push(cell);
            } else if extra.is_some_and(|(extra, _)| name == extra) {
                extra_cells.push(cell);
            }
            if let Some(hashes) = &mut hashes {
                hashes.visit(region, cell);
            }
        })
        .map_err(|error| format!("recovery layout synthesis: {error:?}"))?;
        // Key generation looks for missing bindings only where the circuit requires them.
        if synthesized
            .binary_binding_context(config.membership)
            .is_none()
        {
            return Err("recovery membership cells do not require binary bindings".into());
        }
        let membership = advice_column_index(config.membership);
        if let Some((_, column)) = extra {
            if synthesized.binary_binding_context(column).is_none() {
                return Err("extension cells do not require binary bindings".into());
            }
            let column = advice_column_index(column);
            if extra_cells
                .iter()
                .any(|&(cell_column, _)| cell_column != column)
            {
                return Err("extension cell outside its binding column".into());
            }
            extra_cells.sort_unstable_by_key(|&(_, row)| row);
        }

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
                    .map_err(|_| String::from("expected both limbs of each recovery root"))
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

        let hashes = match (hashes, hash_lengths) {
            (Some(hashes), Some(lengths)) => {
                let hashes = hashes.finish()?;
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
                hashes
            }
            (None, None) => Vec::new(),
            _ => return Err("missing or unexpected recovery BLAKE2b capture".into()),
        };
        Ok((
            Self {
                leaves,
                roots,
                hashes,
            },
            extra_cells,
        ))
    }
}

//! The `rho` of an output that takes the place of a note of a closed pool.
//!
//! Two notes with one `rho` can share a nullifier, and an Ironwood note takes its `rho`
//! from an Ironwood nullifier. A nullifier of a closed pool might equal one of those. So
//! the `rho` here is a hash of that nullifier to the x-coordinates of Pallas's quadratic
//! twist, which no Ironwood nullifier can be.

use crate::backend::ff::{FromUniformBytes, PrimeField};
use crate::backend::halo2_gadgets::{
    ecc::chip::{SimplifiedSwuConfig, twist_abscissa},
    utilities::hinoki::{
        blake2b::DIGEST_WORDS,
        hash_to_field::{hash_to_field, integers},
        reduction::{CheckedWord, ReductionConfig},
    },
};
use crate::backend::halo2_proofs::{circuit::Layouter, plonk::Error};
use crate::backend::pasta_curves::pallas::Base as Fp;
use crate::note::Rho;
use hinoki::{BinaryCircuitBuilder, BinaryWire};

use super::{
    super::ironwood_join_split::{Cell, FIELD_BYTES, WORD_BITS, WORD_BYTES},
    static_tree::Pool,
    wires::{BYTE_BITS, constants},
};

/// The group whose hash to the base field every hash to an x-coordinate uses.
pub(crate) const CURVE_ID: &str = "pallas";
/// The domain of the hash. It stands for the number of a ZIP that is not assigned yet.
const DOMAIN: &str = "z.cash:ZIP-XXXX-rho";
/// The byte length of the pool identifier in the hash.
const POOL_BYTES: usize = 8;

/// The integer that the hash from a nullifier of `pool` reduces.
pub(crate) fn integer(pool: Pool, nullifier: &[u8; FIELD_BYTES]) -> [u64; DIGEST_WORDS] {
    let mut message = pool.name().as_bytes().to_vec();
    message.resize(POOL_BYTES, 0);
    message.extend_from_slice(nullifier);
    integers(DOMAIN, CURVE_ID, &message).expect("the domain separator is short")[0]
}

/// The `rho` of the output that takes the place of the note of `pool` with `nullifier`, or
/// `None` if the hash is zero.
pub(crate) fn output_rho(pool: Pool, nullifier: &[u8; FIELD_BYTES]) -> Option<Rho> {
    let mut bytes = [0; DIGEST_WORDS * WORD_BYTES];
    for (bytes, word) in bytes
        .as_chunks_mut()
        .0
        .iter_mut()
        .zip(integer(pool, nullifier))
    {
        *bytes = word.to_le_bytes();
    }
    let rho = twist_abscissa(Fp::from_uniform_bytes(&bytes))?;
    Rho::from_bytes(&rho.to_repr()).into_option()
}

/// [`integer`] over binary wires, from the 256 bits of the nullifier.
pub(crate) fn binary_integer(
    circuit: &mut BinaryCircuitBuilder,
    pool: Pool,
    nullifier: &[BinaryWire],
) -> Result<[[BinaryWire; WORD_BITS]; DIGEST_WORDS], &'static str> {
    if nullifier.len() != FIELD_BYTES * BYTE_BITS {
        return Err("a nullifier has 256 bits");
    }
    let mut message = constants(pool.name().as_bytes());
    message.resize(POOL_BYTES * BYTE_BITS, BinaryWire::constant(false));
    message.extend_from_slice(nullifier);
    let [integer] = hash_to_field(circuit, DOMAIN, CURVE_ID, &message)?;
    Ok(integer)
}

/// The `rho` in the Pallas relation, from the words of [`integer`].
pub(crate) fn map(
    reduction: &ReductionConfig,
    swu: &SimplifiedSwuConfig,
    mut layouter: impl Layouter<Fp>,
    integer: &[CheckedWord; DIGEST_WORDS],
) -> Result<Cell, Error> {
    let u = reduction.reduce::<Fp>(layouter.namespace(|| "output rho hash"), integer)?;
    let u = reduction.base_from_words(layouter.namespace(|| "output rho hash"), &u)?;
    swu.map_to_twist(layouter.namespace(|| "output rho"), &u)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The hash takes the name of the pool as the specification writes it, with zero
    /// bytes up to eight, and then the nullifier. The domain of the hash still stands for
    /// a ZIP number, so this checks what is hashed and pins no digest.
    #[test]
    fn the_hash_takes_the_name_of_the_pool() {
        let nullifier = [7; FIELD_BYTES];
        for (pool, name) in [(Pool::Orchard, b"Orchard\0"), (Pool::Sapling, b"Sapling\0")] {
            let message = [&name[..], &nullifier].concat();
            assert_eq!(
                integer(pool, &nullifier),
                integers(DOMAIN, CURVE_ID, &message).unwrap()[0]
            );
        }
    }

    #[test]
    fn the_binary_hash_takes_a_whole_nullifier() {
        let mut circuit = BinaryCircuitBuilder::new();
        let short = vec![BinaryWire::constant(false); (FIELD_BYTES - 1) * BYTE_BITS];
        assert!(binary_integer(&mut circuit, Pool::Orchard, &short).is_err());
    }
}

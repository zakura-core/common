//! Inputs shared by the two frozen pools.
#[cfg(feature = "closed-pool-recovery")]
use super::gadget::static_tree::{CIPHERTEXT_BYTES, DEPTH, Pool, StaticLeaf, StaticPath};
use crate::ClosedPoolStatement;

#[cfg(feature = "closed-pool-recovery")]
/// Compact output data and its authentication path at the pool's final block.
#[derive(Clone, Copy)]
pub struct ClosedPoolPath {
    /// Position in the recovery tree.
    pub position: u32,
    /// Encoded ephemeral public key.
    pub epk: [u8; 32],
    /// Encrypted note plaintext through the note seed.
    pub ciphertext: [u8; CIPHERTEXT_BYTES],
    /// Siblings from the leaf upwards. Absent right subtrees have no hash.
    pub siblings: [Option<[u8; 32]>; DEPTH],
}

/// Prints nothing of the path, which says which note of the pool the wallet holds.
#[cfg(feature = "closed-pool-recovery")]
impl core::fmt::Debug for ClosedPoolPath {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ClosedPoolPath").finish_non_exhaustive()
    }
}

#[cfg(feature = "closed-pool-recovery")]
impl ClosedPoolPath {
    pub(super) fn checked(
        self,
        root: [u8; 32],
        cmx: [u8; 32],
        rho: Option<[u8; 32]>,
    ) -> Option<StaticPath> {
        let pool = if rho.is_some() {
            Pool::Orchard
        } else {
            Pool::Sapling
        };
        let path = StaticPath {
            position: self.position,
            siblings: self.siblings,
            leaf: StaticLeaf {
                cmx,
                rho,
                epk: self.epk,
                ciphertext: self.ciphertext,
            },
        };
        (path.root(pool) == Some(root)).then_some(path)
    }
}

impl ClosedPoolStatement {
    pub(super) fn valid(&self) -> bool {
        self.balance > 0 && self.nullifiers[0] != self.nullifiers[1]
    }
    /// The effects of a statement whose funded inputs have the given values. An input
    /// that is not listed is a filler without value. `None` if a funded input has no
    /// value, if the total does not fit a balance, or if the nullifiers are equal.
    #[cfg(feature = "closed-pool-recovery")]
    pub(super) fn new(root: [u8; 32], nullifiers: [[u8; 32]; 2], funded: &[u64]) -> Option<Self> {
        let total = funded
            .iter()
            .try_fold(0u64, |total, value| total.checked_add(*value))?;
        let statement = Self {
            root,
            nullifiers,
            balance: total.try_into().ok()?,
        };
        (funded.iter().all(|value| *value != 0) && statement.valid()).then_some(statement)
    }
}

/// Assert that a closed pool proof binds every part of its statement.
///
/// `verifies` checks one proof against the statement and transaction digest it gets. The
/// proof has to hold for `signed` and `digest`, and fail when any part of a root,
/// nullifier, amount or digest changes. It also has to fail for a second byte string of
/// the same field element, the value shifted by the field modulus: a nullifier with two
/// spellings could be spent once under each.
#[cfg(all(test, feature = "recovery-circuit"))]
pub(super) fn assert_proof_binds(
    signed: ClosedPoolStatement,
    digest: [u8; 32],
    verifies: impl Fn(ClosedPoolStatement, [u8; 32]) -> bool,
) {
    assert!(verifies(signed, digest), "the signed statement");

    // The signed statement and digest with one of the four values replaced.
    let with = |index: usize, value: [u8; 32]| {
        let mut changed = (signed, digest);
        match index {
            0 => changed.0.root = value,
            1 | 2 => changed.0.nullifiers[index - 1] = value,
            _ => changed.1 = value,
        }
        verifies(changed.0, changed.1)
    };
    let [first, second] = signed.nullifiers;
    let values = [
        ("root", signed.root),
        ("first nullifier", first),
        ("second nullifier", second),
        ("transaction digest", digest),
    ];
    for (index, (name, value)) in values.into_iter().enumerate() {
        // The first and last byte of each part a verifier splits a value into: limbs of
        // 12, 12 and 8 bytes for a root or a Sapling nullifier, and two words of 16 bytes
        // for the digest.
        for byte in [0, 11, 12, 15, 16, 23, 24, 31] {
            for bit in [0, 7] {
                let mut changed = value;
                changed[byte] ^= 1 << bit;
                assert!(
                    !with(index, changed),
                    "bit {bit} of byte {byte} of the {name}"
                );
            }
        }
        for shifted in shifted_by_modulus(value) {
            assert!(
                !with(index, shifted),
                "the {name} shifted by the field modulus"
            );
        }
    }

    let nullifiers = [second, first];
    assert!(
        !verifies(
            ClosedPoolStatement {
                nullifiers,
                ..signed
            },
            digest
        ),
        "order of the nullifiers"
    );
    for balance in [
        signed.balance + 1,
        signed.balance - 1,
        -signed.balance,
        0,
        i64::MAX,
        i64::MIN,
    ] {
        assert!(
            !verifies(ClosedPoolStatement { balance, ..signed }, digest),
            "an amount of {balance}"
        );
    }
}

/// `value` plus the Pallas base field modulus and `value` minus it, as 256-bit integers.
/// A result that does not fit in 32 bytes is left out.
#[cfg(all(test, feature = "recovery-circuit"))]
fn shifted_by_modulus(value: [u8; 32]) -> impl Iterator<Item = [u8; 32]> {
    use crate::backend::{ff::PrimeField, pasta_curves::pallas::Base as Fp};
    // The modulus is one more than the largest field element, which is even.
    let mut modulus = (-Fp::from(1)).to_repr();
    modulus[0] += 1;
    let shift = move |sign: i16| {
        let mut shifted = [0; 32];
        let mut carry = 0;
        for (digit, (value, modulus)) in shifted.iter_mut().zip(value.into_iter().zip(modulus)) {
            let sum = i16::from(value) + sign * i16::from(modulus) + carry;
            // `rem_euclid` leaves a value from 0 to 255, so the cast keeps it.
            *digit = sum.rem_euclid(256) as u8;
            carry = sum.div_euclid(256);
        }
        (carry == 0).then_some(shifted)
    };
    [shift(1), shift(-1)].into_iter().flatten()
}

/// A log line with a path does not say which note of the pool is the wallet's.
#[cfg(all(test, feature = "recovery-circuit"))]
#[test]
fn a_path_prints_none_of_its_fields() {
    let path = ClosedPoolPath {
        position: 7,
        epk: [1; 32],
        ciphertext: [2; CIPHERTEXT_BYTES],
        siblings: [Some([3; 32]); DEPTH],
    };
    assert_eq!(alloc::format!("{path:?}"), "ClosedPoolPath { .. }");
}

//! What authorizes the spend of a JoinSplit's inputs: a spending key or a hardware
//! wallet.
//!
//! The statement witnesses `ak`, `nk` and `rivk_ext`, and holds if either:
//!
//! - **Software:** the prover knows an `sk` that derives those keys.
//! - **Hardware:** the prover has a Bonsai signature over `SigHash`. Its public key `pk`
//!   opens `C = PRF^expand_r([D] || ak || nk || rivk_ext || pk)` with those keys, and
//!   `C` is in the key switch tree at its public root. The key switch showed that the
//!   device knows the `sk` behind `C`.
//!
//! A private value `hardware` says which. The circuit computes both halves every time,
//! and multiplies each check of the hardware half by `hardware` and each check of the
//! software half by `1 - hardware`. So a proof doesn't show what kind of wallet made
//! it. A prover that picks a `hardware` other than 0 or 1 must satisfy both halves,
//! which is why no gate restricts it to a bit.
//!
//! The binary circuit computes the hardware half ([`super::proof`]). This module binds
//! its inputs and results to cells.

use core::fmt;

use crate::backend::ff::Field;
use crate::backend::halo2_gadgets::utilities::hinoki::{reduction::CheckedWord, rigidity::Witness};
use crate::backend::halo2_proofs::{
    circuit::{Layouter, Value},
    plonk::{Column, Error, Instance as InstanceColumn},
};

use super::{
    AddInstruction, Cell, Config, FIELD_WORDS, Fp, ROOT_LIMBS, SIGHASH_WORDS, assign_free_advice,
};
use crate::{
    hardware_wallet::{
        KEY_BYTES, KeyCommitment, KeyCommitmentExtra, KeyCommitmentTrapdoor, PUBLIC_KEY_BYTES,
        SIGNATURE_BYTES,
    },
    keys::{FullViewingKey, SpendingKey},
    recovery::key_switch::tree::{KeySwitchPath, KeySwitchRoot},
};

/// Region of the cells that the binary circuit binds for the hardware half: the words of
/// `ak`, `nk` and `rivk_ext`, the public words of `SigHash`, the limbs of the root that
/// the path of `C` gives, and whether the signature fails.
pub(super) const REGION: &str = "hardware wallet authorization";
/// `ak`, `nk` and `rivk_ext`, as four words each.
pub(super) const KEY_WORDS: usize = 3 * FIELD_WORDS;
/// The number of cells of [`REGION`].
pub(super) const CELLS: usize = KEY_WORDS + SIGHASH_WORDS + ROOT_LIMBS + 1;

/// What a hardware wallet gives the wallet that proves its payment, and where its key
/// switch is.
#[derive(Clone)]
pub struct HardwareAuthorization {
    /// The trapdoor of the wallet's key commitment.
    pub trapdoor: KeyCommitmentTrapdoor,
    /// The path of that commitment in the key switch tree.
    pub path: KeySwitchPath,
    /// The Bonsai public key that the commitment binds.
    pub public_key: [u8; PUBLIC_KEY_BYTES],
    /// The signature of that key over the transaction's `SigHash`, under the profile and
    /// context of [`BONSAI_V2`](crate::hardware_wallet::BONSAI_V2).
    pub signature: [u8; SIGNATURE_BYTES],
}

impl fmt::Debug for HardwareAuthorization {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Deliberately redacted: these show which key switch is the wallet's.
        f.debug_struct("HardwareAuthorization")
            .finish_non_exhaustive()
    }
}

impl HardwareAuthorization {
    /// What a software wallet puts in the half of the statement that it doesn't use.
    fn unused() -> Self {
        Self {
            trapdoor: KeyCommitmentTrapdoor::from_bytes([0; KEY_BYTES]),
            path: KeySwitchPath::unused(),
            public_key: [0; PUBLIC_KEY_BYTES],
            signature: [0; SIGNATURE_BYTES],
        }
    }

    /// The root that the path gives for the commitment to the keys of `fvk`.
    pub(super) fn root(&self, fvk: &FullViewingKey) -> KeySwitchRoot {
        let extra = KeyCommitmentExtra::from_bytes(self.public_key);
        self.path
            .root(&KeyCommitment::derive(fvk, &extra, &self.trapdoor))
    }
}

/// What authorizes a payment. The proof doesn't show which one it was.
#[derive(Clone, Copy)]
pub enum SpendAuthorization<'a> {
    /// The spending key, which a software wallet holds.
    SpendingKey(&'a SpendingKey),
    /// A signature from a hardware wallet that switched keys.
    HardwareWallet(&'a HardwareAuthorization),
}

impl fmt::Debug for SpendAuthorization<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Deliberately redacted: a `SpendingKey` prints its bytes.
        f.write_str(match self {
            Self::SpendingKey(_) => "SpendingKey(..)",
            Self::HardwareWallet(_) => "HardwareWallet(..)",
        })
    }
}

/// The spending key that a hardware wallet's payment puts in the half that it doesn't
/// use. Any valid one works.
const UNUSED_SPENDING_KEY: [u8; KEY_BYTES] = [0; KEY_BYTES];

/// The private inputs of the authorization.
pub(super) struct Authorization {
    /// The spending key, or any valid one if a hardware wallet authorizes the spend.
    pub(super) sk: Value<SpendingKey>,
    /// One if a hardware wallet authorizes the spend, zero if the spending key does.
    pub(super) hardware: Value<Fp>,
    /// The root that the path of `C` gives, and whether the signature fails, as the
    /// binary circuit computes them.
    pub(super) key_switch_root: Value<KeySwitchRoot>,
    pub(super) rejected: Value<bool>,
    /// The inputs of the binary circuit.
    pub(super) wallet: Option<HardwareAuthorization>,
}

impl Authorization {
    /// The private inputs for a spend of notes under `fvk`.
    pub(super) fn new(fvk: &FullViewingKey, spend: SpendAuthorization<'_>) -> Self {
        let (sk, hardware, wallet) = match spend {
            SpendAuthorization::SpendingKey(sk) => (*sk, false, HardwareAuthorization::unused()),
            SpendAuthorization::HardwareWallet(wallet) => {
                let sk = SpendingKey::from_bytes(UNUSED_SPENDING_KEY);
                (sk.expect("a valid spending key"), true, wallet.clone())
            }
        };
        Self {
            sk: Value::known(sk),
            hardware: Value::known(Fp::from(u64::from(hardware))),
            key_switch_root: Value::known(wallet.root(fvk)),
            // The gates reject the unused signature, which is all zeros.
            rejected: Value::known(!hardware),
            wallet: Some(wallet),
        }
    }

    /// An authorization without witnesses.
    pub(super) fn unknown() -> Self {
        Self {
            sk: Value::unknown(),
            hardware: Value::unknown(),
            key_switch_root: Value::unknown(),
            rejected: Value::unknown(),
            wallet: None,
        }
    }

    /// Require that `derived`, the keys of `sk`, are `keys`, or that the binary circuit
    /// accepts a hardware wallet with `keys` in the tree with the public `root`.
    pub(super) fn enforce<const N: usize>(
        &self,
        config: &Config<N>,
        root: Column<InstanceColumn>,
        mut layouter: impl Layouter<Fp>,
        derived: [&[CheckedWord]; 3],
        keys: [&[CheckedWord]; 3],
    ) -> Result<(), Error> {
        let hardware = assign_free_advice(
            layouter.namespace(|| "hardware wallet"),
            config.advices[0],
            self.hardware,
        )?;
        let software = assign_free_advice(
            layouter.namespace(|| "software wallet"),
            config.advices[0],
            self.hardware.map(|hardware| Fp::ONE - hardware),
        )?;
        let one =
            config
                .add_chip()
                .add(layouter.namespace(|| "either wallet"), &hardware, &software)?;
        layouter.assign_region(
            || "one wallet",
            |mut region| region.constrain_constant(one.cell(), Fp::ONE),
        )?;

        let keys = keys.into_iter().flatten();
        config.root.equal_unless_zero(
            layouter.namespace(|| "keys of the spending key"),
            &software,
            derived
                .into_iter()
                .flatten()
                .zip(keys.clone())
                .map(|(derived, key)| ((**derived).clone(), (**key).clone())),
        )?;

        let computed = self.key_switch_root.map(KeySwitchRoot::limbs);
        let rejected = self.rejected.map(|rejected| Fp::from(u64::from(rejected)));
        let (computed, rejected) = layouter.assign_region(
            || REGION,
            |mut region| {
                let mut rows = 0..CELLS;
                let mut row = || rows.next().expect("a row for each cell");
                for key in keys.clone() {
                    key.copy_advice(|| "key word", &mut region, config.membership, row())?;
                }
                for word in 0..SIGHASH_WORDS {
                    region.assign_advice_from_instance(
                        || "SigHash word",
                        config.sighash,
                        word,
                        config.membership,
                        row(),
                    )?;
                }
                let computed = computed.transpose_array();
                let mut limb = |limb: usize| {
                    region.witness(
                        || "computed key switch root limb",
                        config.membership,
                        row(),
                        || computed[limb],
                    )
                };
                let computed: [Cell; ROOT_LIMBS] = [limb(0)?, limb(1)?, limb(2)?];
                let rejected = region.witness(
                    || "signature rejected",
                    config.membership,
                    row(),
                    || rejected,
                )?;
                Ok((computed, rejected))
            },
        )?;
        let expected: [_; ROOT_LIMBS + 1] = layouter.assign_region(
            || "accepted hardware wallet",
            |mut region| {
                let [low, middle, high] = [0, 1, 2].map(|limb| {
                    region.assign_advice_from_instance(
                        || "public key switch root limb",
                        root,
                        limb,
                        config.advices[limb],
                        0,
                    )
                });
                let zero = region.assign_advice_from_constant(
                    || "signature accepted",
                    config.advices[ROOT_LIMBS],
                    0,
                    Fp::ZERO,
                )?;
                Ok([low?, middle?, high?, zero])
            },
        )?;
        let [low, middle, high] = computed;
        // As long as `expected`, since `zip` would drop the cells that only one has.
        let computed: [_; ROOT_LIMBS + 1] = [low, middle, high, rejected];
        config.root.equal_unless_zero(
            layouter.namespace(|| "hardware wallet"),
            &hardware,
            computed.into_iter().zip(expected),
        )
    }
}

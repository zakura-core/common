//! Each half of the authorization, and what each refuses.

use crate::backend::{
    ff::Field,
    halo2_proofs::{circuit::Value, dev::MockProver},
};
use crate::{
    keys::{FullViewingKey, SpendingKey},
    recovery::key_switch::tree::KeySwitchRoot,
};

use super::{
    super::{
        Fp, HardwareAuthorization, Instance, IronwoodJoinSplit, SpendAuthorization,
        authorization::Authorization, key_bytes, proof::RecoveryKey, row_log,
    },
    NOTES,
    wallet::{SIGHASH, Wallet},
};

/// An edit of what a hardware wallet gives.
type Change = fn(&mut HardwareAuthorization);

/// A payment of the wallet's notes, and the root of the tree with its key switch.
struct Payment {
    circuit: IronwoodJoinSplit<NOTES, true>,
    instance: Instance<NOTES>,
    root: KeySwitchRoot,
}

impl Payment {
    fn new(wallet: &mut Wallet, authorization: SpendAuthorization<'_>) -> Self {
        let witness = wallet.witness();
        let (inputs, outputs) = witness.notes();
        Self {
            circuit: IronwoodJoinSplit {
                keys: Value::known(key_bytes(&wallet.fvk)),
                authorization: Authorization::new(&wallet.fvk, authorization),
                inputs,
                outputs,
            },
            instance: witness.instance(SIGHASH),
            root: wallet.hardware().1,
        }
    }

    fn mock(&self) -> MockProver<Fp> {
        let columns = self.instance.payment_columns(&self.root);
        MockProver::run(row_log(NOTES), &self.circuit, columns).unwrap()
    }

    fn hinoki_accepts(&self, key: &RecoveryKey<NOTES>) -> bool {
        let columns = self.instance.payment_columns(&self.root);
        key.prove(&self.circuit, &self.instance, &self.root)
            .is_ok_and(|proof| key.verify_instances(&columns, &proof))
    }

    /// Claim that the binary circuit accepts the hardware wallet, whatever it computes.
    fn claim_accepted(&mut self) {
        let authorization = &mut self.circuit.authorization;
        authorization.key_switch_root = Value::known(self.root);
        authorization.rejected = Value::known(false);
    }
}

#[test]
fn a_software_wallet_needs_the_spending_key() {
    let mut wallet = Wallet::new();
    let sk = wallet.sk;
    let mut payment = Payment::new(&mut wallet, SpendAuthorization::SpendingKey(&sk));
    payment.mock().assert_satisfied();

    // Another key's `sk`, with the keys that own the notes and with its own keys.
    let other = SpendingKey::from_bytes([7; 32]).unwrap();
    payment.circuit.authorization.sk = Value::known(other);
    assert!(payment.mock().verify().is_err());
    payment.circuit.keys = Value::known(key_bytes(&FullViewingKey::from(&other)));
    assert!(payment.mock().verify().is_err());
}

#[test]
fn a_hardware_wallet_needs_a_registered_key_and_its_signature() {
    let mut wallet = Wallet::new();
    let (honest, _) = wallet.hardware();
    let key = {
        let mut payment = Payment::new(&mut wallet, SpendAuthorization::HardwareWallet(&honest));
        payment.mock().assert_satisfied();
        // The field circuit refuses a signature that the binary circuit rejects, and a
        // root that differs in either limb.
        payment.circuit.authorization.rejected = Value::known(true);
        assert!(payment.mock().verify().is_err());
        payment.claim_accepted();
        for byte in [0, 31] {
            let mut computed = payment.root.to_bytes();
            computed[byte] ^= 1;
            let computed = KeySwitchRoot::from_bytes(computed);
            payment.circuit.authorization.key_switch_root = Value::known(computed);
            assert!(payment.mock().verify().is_err(), "root byte {byte}");
        }
        payment.claim_accepted();
        let key = RecoveryKey::from_circuit(&payment.circuit).unwrap();
        assert!(payment.hinoki_accepts(&key));

        // The signature is over this transaction only.
        payment.instance.sighash[0] ^= 1;
        payment.mock().assert_satisfied();
        assert!(!payment.hinoki_accepts(&key));
        key
    };

    let (unregistered, unsigned) = (true, false);
    let changes: [(&str, bool, Change); 5] = [
        ("trapdoor", unregistered, |changed| {
            changed.trapdoor = crate::hardware_wallet::KeyCommitmentTrapdoor::from_bytes([0; 32]);
        }),
        ("position", unregistered, |changed| {
            changed.path.position ^= 1
        }),
        ("sibling", unregistered, |changed| {
            *changed.path.siblings.as_flattened_mut().last_mut().unwrap() ^= 1
        }),
        ("public key", unregistered, |changed| {
            *changed.public_key.last_mut().unwrap() ^= 1
        }),
        ("signature", unsigned, |changed| {
            *changed.signature.last_mut().unwrap() ^= 1
        }),
    ];
    for (name, unregistered, change) in changes {
        let mut changed = honest.clone();
        change(&mut changed);
        let mut payment = Payment::new(&mut wallet, SpendAuthorization::HardwareWallet(&changed));
        assert_eq!(payment.mock().verify().is_err(), unregistered, "{name}");
        // Claiming the public root and a good signature satisfies the field circuit, so
        // only the binding of those cells to the gates can reject it.
        payment.claim_accepted();
        payment.mock().assert_satisfied();
        assert!(!payment.hinoki_accepts(&key), "{name}");
    }
}

#[test]
fn a_payment_needs_the_half_that_counts() {
    let mut wallet = Wallet::new();
    let sk = wallet.sk;
    let (hardware, _) = wallet.hardware();
    let wallets = [
        (SpendAuthorization::SpendingKey(&sk), Fp::ONE),
        (SpendAuthorization::HardwareWallet(&hardware), Fp::ZERO),
    ];
    for (authorization, unused) in wallets {
        let mut payment = Payment::new(&mut wallet, authorization);
        payment.mock().assert_satisfied();
        // The half that this wallet doesn't use counts, alone or with the other half.
        for hardware in [unused, Fp::from(2)] {
            payment.circuit.authorization.hardware = Value::known(hardware);
            assert!(payment.mock().verify().is_err(), "{authorization:?}");
        }
    }
}

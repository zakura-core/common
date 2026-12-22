//! Each half of the authorization, and what each refuses.

use crate::backend::halo2_proofs::{circuit::Value, dev::MockProver};
use crate::keys::{FullViewingKey, SpendingKey};

use super::{
    super::{
        Fp, HardwareAuthorization, Instance, IronwoodJoinSplit, KeySwitchRoot, SpendAuthorization,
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
        key.prove(&self.circuit, &self.instance, &self.root)
            .is_ok_and(|proof| key.verify(&self.instance, &self.root, &proof))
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
            changed.path.siblings[31][31] ^= 1
        }),
        ("public key", unregistered, |changed| {
            changed.public_key[35] ^= 1
        }),
        ("signature", unsigned, |changed| {
            changed.signature[9133] ^= 1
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
fn a_payment_needs_one_of_the_two() {
    let mut wallet = Wallet::new();
    let (hardware, _) = wallet.hardware();
    let other = SpendingKey::from_bytes([7; 32]).unwrap();
    let unused = [
        SpendAuthorization::SpendingKey(&other),
        SpendAuthorization::HardwareWallet(&hardware),
    ];
    // The half that each kind of wallet doesn't use, taken for the one that counts.
    for (authorization, hardware) in unused.into_iter().zip([true, false]) {
        let mut payment = Payment::new(&mut wallet, authorization);
        payment.circuit.authorization.hardware = Value::known(hardware);
        assert!(payment.mock().verify().is_err(), "hardware {hardware}");
    }
}

use super::{build, read};
use crate::{
    cases::{BundleShapes, TransactionCase},
    input::Input,
    random_bytes, seed,
};

/// A reader refuses a longer proof, so the wallet must not make one. Random cases stay short.
#[test]
fn a_proof_has_a_size_limit() {
    const LIMIT: usize = 0x0200_0000;
    let shapes = BundleShapes::default().legal;
    let withdrawal = shapes.iter().find(|shape| shape.sapling);
    let payment = (shapes.iter()).find(|shape| shape.joinsplits == [(2, 2)] && !shape.switch);
    // The entry of a payment also has the anchor, and the size of the proof in five bytes.
    for (shape, longest) in [(withdrawal, LIMIT), (payment, LIMIT - 32 - 5)] {
        let shape = shape.expect("it is legal");
        let bytes = random_bytes(seed(), 0);
        let mut case = TransactionCase::from_shape(shape, &mut Input::new(&bytes));
        for (length, built) in [(longest, true), (longest + 1, false)] {
            let proof = match (&mut case.tx.sapling, &mut case.tx.ironwood) {
                (Some(bundle), _) => &mut bundle.proof,
                (_, Some(bundle)) => &mut bundle.proofs[0],
                _ => unreachable!("it has one of these bundles"),
            };
            proof.resize(length, 1);
            let transaction = build(&case.tx, &case.coins);
            assert_eq!(transaction.is_some(), built, "a proof of {length} bytes");
            assert_eq!(read(&case.encode()).is_ok(), built);
        }
    }
}

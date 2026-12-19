//! Regenerate only into a staging file. Normal tests never rewrite expectations.
mod pq_support;
use pq_support::{Case, effects, encode, extract};
use serde_json::{Value, json};
use zcash_primitives::transaction::{Transaction, sighash::V7SignatureHashes};

fn vector(name: &str, c: Case) -> Value {
    let mut parts = c.parts();
    let effects = effects(&parts);
    let hashes = V7SignatureHashes::new(&effects, &c.coins).unwrap();
    let combined = c.combined(&parts);
    let mut inputs = Vec::new();
    for (i, input) in combined.inputs().iter().enumerate() {
        let signatures = input
            .partial_signatures()
            .iter()
            .map(|(pk, sig)| json!({"key":hex::encode(pk),"signature":hex::encode(sig)}))
            .collect::<Vec<_>>();
        let digest = hashes.pq_signature_hash(i).unwrap();
        inputs.push(json!({"outpoint":format!("{}{}", "02".repeat(32),hex::encode((i as u32).to_le_bytes())),
 "value":c.coins[i].value().into_u64(),"commitment":hex::encode(c.coins[i].commitment()),
 "digest":hex::encode(digest.as_ref()),"signatures":signatures}));
    }
    parts.pq_transparent = Some(combined);
    c.finalize(&mut parts);
    let tx = extract(&parts);
    let wire = encode(&tx);
    let decoded = Transaction::read(&wire[..], tx.consensus_branch_id()).unwrap();
    assert_eq!(encode(&decoded), wire);
    c.verify(&decoded);
    let pq = tx.pq_parts().unwrap();
    for (i, input) in inputs.iter_mut().enumerate() {
        input["sequence"] = json!(pq.inputs()[i].sequence());
    }
    let legacy=c.legacy.iter().zip(tx.transparent_bundle().into_iter().flat_map(|b|b.vin.iter())).map(|(coin,i)|json!({
 "outpoint":format!("{}00000000","01".repeat(32)),"value":coin.value().into_u64(),"script":hex::encode(&coin.script_pubkey().0.0),
 "sequence":i.sequence(),"script_sig":hex::encode(&i.script_sig().0.0)
 })).collect::<Vec<_>>();
    assert_eq!(legacy.len(), c.legacy.len());
    let output = &pq.outputs()[0];
    let fee = parts.fee.into_u64();
    json!({"case":name,"upgrade":"NU8","authorization":"individual","branch":u32::from(tx.consensus_branch_id()),"expiry":u32::from(tx.expiry_height()),"lock_time":tx.lock_time(),
 "keys":c.keys.iter().map(|k|hex::encode(k.public_key())).collect::<Vec<_>>(),"required":c.required,
 "legacy":legacy,"pq":inputs,"destination":hex::encode(output.commitment()),"sent":output.value().into_u64(),
 "tx":hex::encode(&wire),"bytes":wire.len(),"txid":hex::encode(tx.txid().as_ref()),"auth":hex::encode(tx.auth_commitment().as_bytes()),
 "fee":fee,"actions":fee/5000,"valid":true})
}

fn corpus() -> Value {
    json!({"version":1,"spec":"ZIP 248 v7, ZIP 273 Bonsai v1, ZIP 317 revision 3","vectors":[
    vector("single",Case::new(1,1,1,false,false)),
    vector("mixed",Case::new(2,1,1,true,true)),
    vector("threshold",Case::new(2,2,3,false,false))
    ]})
}

#[test]
fn finalized_scripts_determine_fee_rounding() {
    use pq_support::fee_actions;
    use transparent::address::Script;
    use zcash_script::script::Code;

    // With 1,655 PQ bytes, a 149-byte legacy input lands exactly on 2,400.
    let short = Script(Code(vec![0; 106]));
    let long = Script(Code(vec![0; 107]));
    assert_eq!(fee_actions([&short], 1655, 42), 3);
    assert_eq!(fee_actions([&long], 1655, 42), 4);
    assert_eq!(fee_actions([], 0, 0), 2);
    assert_eq!(fee_actions([], 0, 69), 3);
}

#[test]
fn signed_transactions_match_the_portable_corpus() {
    let frozen: Value = serde_json::from_str(include_str!("pq_vectors.json")).unwrap();
    assert_eq!(corpus(), frozen);
}

#[test]
#[ignore = "explicit generation only"]
fn export_signed_vectors() {
    let file =
        std::env::var_os("PQ_VECTOR_OUTPUT").expect("set PQ_VECTOR_OUTPUT to a new temporary file");
    let writer = std::fs::File::create_new(file).unwrap();
    serde_json::to_writer_pretty(writer, &corpus()).unwrap();
}

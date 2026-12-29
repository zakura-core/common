//! A history as JSON, for a node to replay.
//!
//! The proofs are names and not proofs, so a node that replays it takes `authorized` as the
//! verdict of its proof and script checks, and must give the rest of `refusals` itself.

use serde_json::{Value, json};

use super::{
    chain::{Chain, Event},
    ledger::{Coin, Pool, State},
};
use crate::reference::{Coins, LegacyOutput, PqCoin};

/// Raise it when a field changes.
pub const VERSION: u32 = 1;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn legacy(coin: &LegacyOutput) -> Value {
    json!({ "value": coin.value, "script": hex(&coin.script) })
}

fn pq(coin: &PqCoin) -> Value {
    json!({ "value": coin.value, "commitment": hex(&coin.commitment) })
}

fn spent(coins: &Coins) -> Value {
    json!({
        "legacy": coins.legacy.iter().map(legacy).collect::<Vec<_>>(),
        "pq": coins.pq.iter().map(pq).collect::<Vec<_>>(),
    })
}

fn pool(pool: Pool) -> &'static str {
    match pool {
        Pool::Sapling => "sapling",
        Pool::Orchard => "orchard",
        Pool::Ironwood => "ironwood",
    }
}

fn state(state: &State) -> Value {
    let pools = Pool::ALL.map(|of| {
        let nullifiers = state.nullifiers[&of].iter();
        let nullifiers: Vec<_> = nullifiers.map(|nullifier| hex(nullifier)).collect();
        let value = json!({
            "balance": i64::try_from(state.pools[&of]).expect("it is money"),
            "nullifiers": nullifiers,
        });
        (pool(of).to_string(), value)
    });
    let coins = state.coins.iter().map(|(outpoint, coin)| {
        let (kind, coin) = match coin {
            Coin::Legacy(coin) => ("legacy", legacy(coin)),
            Coin::Pq(coin) => ("pq", pq(coin)),
        };
        json!({ "outpoint": hex(outpoint), "kind": kind, "coin": coin })
    });
    let notes = (state.notes.iter()).map(|(cmx, rho)| json!({ "cmx": hex(cmx), "rho": hex(rho) }));
    json!({
        "height": state.height,
        "pools": serde_json::Map::from_iter(pools),
        "coins": coins.collect::<Vec<_>>(),
        "ironwood_notes": notes.collect::<Vec<_>>(),
        "ironwood_roots": state.anchors.iter().map(|root| hex(root)).collect::<Vec<_>>(),
    })
}

/// The start of the chain, everything offered to it with the verdict, and its end.
pub fn json(chain: &Chain) -> Value {
    let events = chain.events.iter().map(|event| match event {
        Event::Submitted {
            bytes,
            coins,
            authorized,
            refusals,
        } => json!({
            "transaction": hex(bytes),
            "spends": spent(coins),
            "authorized": authorized,
            "refusals": refusals.iter().map(|r| format!("{r:?}")).collect::<Vec<_>>(),
        }),
        Event::Mined => json!("mined"),
        Event::RolledBack(blocks) => json!({ "rolled_back": blocks }),
    });
    json!({
        "version": VERSION,
        "closed_roots": {
            "sapling": hex(&chain.ledger.closed[&Pool::Sapling]),
            "orchard": hex(&chain.ledger.closed[&Pool::Orchard]),
        },
        "start": state(&chain.start),
        "events": events.collect::<Vec<_>>(),
        "end": state(&chain.ledger.state),
    })
}

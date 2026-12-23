//! Test-only joint proof. Registration is an external fixture assumption.
//! This benchmark assumes a synthetic packet and an externally fixed registration tag.
//! Run the ignored shape comparison without a packet. For timing, set
//! W375_PACKET to a synthetic packet (public key, digest, compact signature)
//! and run the ignored proof comparison in release mode with one Rayon worker.
use super::super::super::{Config, testing::join_split_fixture};
use super::super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Layout {
    Baseline,
    Group64,
}

use crate::backend::ff::{Field, PrimeField};
use crate::backend::halo2_proofs::plonk::hinoki::{
    BinaryCircuitBuilder as Builder, BinaryWire as Wire, CellAddress, CircuitLayout,
};
use crate::backend::halo2_proofs::{
    circuit::{Layouter, SimpleFloorPlanner},
    plonk::{Advice, Circuit, Column, ConstraintSystem, Error},
};
use core::array::from_fn;
use std::{println, time::Instant};
mod blake2;
use blake2::{State, add, hash, initial, lit as number, seeded};
const NODE: usize = 144;
/// Node width and public key (seed, root) in bytes.
const BYTES: usize = NODE / 8;
const KEY: usize = 2 * BYTES;
const CONTEXT: &[u8; 6] = b"ZcashT";
type Bits = Vec<Wire>;
type Index = [Wire; 32];

fn bytes(data: &[u8]) -> Bits {
    data.iter().flat_map(|b| number::<8>(*b as u64)).collect()
}

fn extract(data: &[Wire], start: usize, count: usize) -> Index {
    from_fn(|i| {
        if i < count {
            let bit = start + count - 1 - i;
            data[bit ^ 7].clone()
        } else {
            Wire::constant(false)
        }
    })
}

fn shift(index: &Index, k: usize) -> Index {
    from_fn(|i| {
        index
            .get(i + k)
            .cloned()
            .unwrap_or_else(|| Wire::constant(false))
    })
}

struct Position {
    layer: u8,
    tree: Index,
    leaf: Index,
}
impl Position {
    fn new(layer: u8, index: &Index, height: usize) -> Self {
        Self {
            layer,
            tree: shift(index, height),
            leaf: from_fn(|i| {
                if i < height {
                    index[i].clone()
                } else {
                    Wire::constant(false)
                }
            }),
        }
    }
    fn address(&self, kind: u8, middle: usize, last: &Index) -> Bits {
        let mut v = bytes(&[self.layer, 0, 0, 0, 0]);
        let big = |x: &Index| x.chunks_exact(8).rev().flatten().cloned().collect::<Bits>();
        v.extend(big(&self.tree));
        v.extend(bytes(&[kind]));
        if kind == 2 {
            v.extend(bytes(&[0; 4]));
        } else {
            v.extend(big(&self.leaf));
        }
        v.extend(bytes(&(middle as u32).to_be_bytes()));
        v.extend(big(last));
        v
    }
}

fn conditional_swap(g: &mut Builder, slots: &mut [Bits], i: usize, distance: usize, flag: &Wire) {
    let (left, right) = slots.split_at_mut(i + distance);
    for (a, b) in left[i].iter_mut().zip(&mut right[0]) {
        let difference = g.xor(a, b).unwrap();
        let swap = g.and(flag, &difference).unwrap();
        *a = g.derive(g.xor(a, &swap).unwrap()).unwrap();
        *b = g.derive(g.xor(b, &swap).unwrap()).unwrap();
    }
}

struct Hashes {
    layout: Layout,
    compact_nodes: core::cell::Cell<usize>,
    short: State<32>,
    long: State<64>,
}
impl Hashes {
    fn node(&self, g: &mut Builder, mut addr: Bits, data: &[Wire]) -> Bits {
        addr.extend_from_slice(data);
        let mut digest = if data.len() <= 2 * NODE {
            blake2::short_node(
                self.layout,
                g,
                self.short.clone(),
                &addr,
                &self.compact_nodes,
            )
        } else {
            hash(self.layout, g, self.long.clone(), 128, &addr)
        };
        digest.truncate(NODE);
        digest
    }
    fn path(
        &self,
        g: &mut Builder,
        pos: &Position,
        index: &Index,
        mut node: Bits,
        path: &[Wire],
        kind: u8,
    ) -> Bits {
        for (level, other) in path.chunks_exact(NODE).enumerate() {
            let mut pair = vec![Wire::constant(false); 2 * NODE];
            for i in 0..NODE {
                let delta = g.xor(&node[i], &other[i]).unwrap();
                if self.layout == Layout::Group64 {
                    let [left, right] = ordered_pair(g, &index[level], &node[i], delta);
                    pair[i] = left;
                    pair[i + NODE] = right;
                    continue;
                }
                let swap = g.and(&index[level], &delta).unwrap();
                pair[i] = g.xor(&node[i], &swap).unwrap();
                pair[i + NODE] = g.xor(&other[i], &swap).unwrap();
            }
            let address = pos.address(kind, level + 1, &shift(index, level + 1));
            node = self.node(g, address, &pair);
        }
        node
    }
    fn fors(
        &self,
        g: &mut Builder,
        pos: &Position,
        digest: &[Wire],
        signature: &[Wire],
        height: usize,
    ) -> Bits {
        let mut roots = Vec::new();
        for (tree, proof) in signature.chunks_exact((height + 1) * NODE).enumerate() {
            let mut index = extract(digest, height * tree, height);
            index[height..].clone_from_slice(&number::<32>(tree as u64)[..32 - height]);
            let leaf = self.node(g, pos.address(3, 0, &index), &proof[..NODE]);
            roots.extend(self.path(g, pos, &index, leaf, &proof[NODE..], 3));
        }
        self.node(g, pos.address(4, 0, &number(0)), &roots)
    }
}
fn message_digest(layout: Layout, g: &mut Builder, tx: &[Wire], pk: &[Wire], r: &[Wire]) -> Bits {
    let seed = &pk[..NODE];
    let header = bytes(&[0, CONTEXT.len() as u8]);
    let message = [r, pk, &header, &bytes(CONTEXT), tx].concat();
    let inner = hash(
        layout,
        g,
        initial::<64>(b"ZPQMSGv1\0\0\0\0\0\0\0\0"),
        0,
        &message,
    );
    hash(
        layout,
        g,
        initial::<64>(b"ZPQDGSv1\0\0\0\0\0\0\0\0"),
        0,
        &[r, seed, &inner].concat(),
    )
}

fn finish(g: &mut Builder, mut checks: Bits, node: &[Wire], root: &[Wire]) -> Wire {
    assert_eq!(node.len(), root.len());
    for (a, b) in node.iter().zip(root) {
        checks.push(g.xor(a, b).unwrap());
    }
    // Boolean OR, not parity. Any wrong root bit, nonzero leading bit or
    // incorrect digit sum makes the public zero limb impossible to satisfy.
    checks.into_iter().fold(Wire::constant(false), |bad, bit| {
        let delta = g.xor(&bad, &bit).unwrap();
        g.assign(delta, Some([bad, bit])).unwrap()
    })
}

const CHAINS: usize = NODE;
/// Fixed W375 digit sum.
fn sum() -> usize {
    91
}
/// Chains with a zero digit, each of which needs one hash.
fn hashes() -> usize {
    CHAINS - sum()
}

type Switch = (usize, usize, Wire);

// The signed values travel with their original chain numbers. A zero digit
// needs an F hash. A one digit bypasses every switch unless displaced by a
// zero, and is restored by the inverse permutation after hashing.
fn compact(g: &mut Builder, digits: &[Wire], rows: &mut [Bits], checks: &mut Bits) -> Vec<Switch> {
    assert_eq!(rows.len(), CHAINS);
    let mut skipped = number::<8>(0);
    for (i, row) in rows.iter_mut().enumerate() {
        let digit = &digits[i ^ 7];
        let active = g.xor(digit, &Wire::constant(true)).unwrap();
        row.extend(number::<8>(i as u64));
        for bit in (0..7).rev() {
            row.push(g.and(&active, &skipped[bit]).unwrap());
        }
        let mut inc = number::<8>(0);
        inc[0] = digit.clone();
        skipped = add(g, &skipped, &inc);
    }
    // Eight bits cover even the all-ones input. Check the full sum before
    // relying on its bound to omit unreachable switches.
    for (a, b) in skipped.iter().zip(number::<8>(sum() as u64)) {
        checks.push(g.xor(a, &b).unwrap());
    }
    let mut switches = Vec::new();
    for bit in 0..7 {
        let d = 1 << bit;
        // At this stage a zero of rank r with x ones before it is at
        // r + d * floor(x/d). Only odd multiples of d can move. There
        // are HASHES possible ranks. Use the union in ascending order.
        let mut sources = [false; CHAINS];
        for start in (d..=sum()).step_by(2 * d) {
            sources[start..start + hashes()].fill(true);
        }
        let flags: Vec<_> = rows.iter_mut().map(|r| r.pop().unwrap()).collect();
        for (i, possible) in sources.iter().enumerate() {
            if *possible {
                conditional_swap(g, rows, i - d, d, &flags[i]);
                switches.push((i - d, d, flags[i].clone()));
            }
        }
    }
    switches
}

fn restore(g: &mut Builder, rows: &mut [Bits], switches: Vec<Switch>) {
    for (i, d, flag) in switches.into_iter().rev() {
        conditional_swap(g, rows, i, d, &flag);
    }
}

impl Hashes {
    fn compact_wots(
        &self,

        g: &mut Builder,
        pos: &Position,
        seed: &[Wire],
        message: &[Wire],
        sig: &[Wire],
        checks: &mut Bits,
    ) -> Bits {
        let addr = pos.address(0, 0, &number(0));
        let block = [seed, &addr, message, &sig[..32]].concat();
        assert_eq!(block.len(), (2 * BYTES + 4 + 22) * 8);
        let digits = hash(self.layout, g, initial::<32>(b"ZPQWOTv1"), 0, &block);
        let (chains, trailing) = sig[32..].as_chunks::<NODE>();
        assert!(trailing.is_empty());
        let mut rows: Vec<_> = chains.iter().map(|chain| chain.to_vec()).collect();
        // The private witness may supply values in slot order. Derive
        // the original chain addresses and the entire inverse permutation
        // inside the circuit. Every signature element is used exactly once.
        let mut tags = vec![vec![]; CHAINS];
        let switches = compact(g, &digits, &mut tags, checks);
        for i in 0..hashes() {
            let mut address = addr.clone();
            let start = tags[i].len() - 8;
            address[17 * 8..18 * 8].clone_from_slice(&tags[i][start..]);
            rows[i] = self.node(g, address, &rows[i]);
        }
        restore(g, &mut rows, switches);
        self.node(g, pos.address(1, 0, &number(0)), &rows.concat())
    }
}

const HEIGHTS: [usize; 2] = [9, 11];
const TREES: usize = 18;
const FORS_HEIGHT: usize = 10;
const FORS_BYTES: usize = TREES * (FORS_HEIGHT + 1) * BYTES;
const SIG_BYTES: usize =
    BYTES + FORS_BYTES + HEIGHTS.len() * (4 + CHAINS * BYTES) + (HEIGHTS[0] + HEIGHTS[1]) * BYTES;

fn signature(layout: Layout, g: &mut Builder, tx: &[Wire], pk: &[Wire], sig: &[Wire]) -> Wire {
    let heights = HEIGHTS;
    let (seed, root) = pk.split_at(NODE);
    let (r, rest) = sig.split_at(NODE);
    let digest = message_digest(layout, g, tx, pk, r);
    let (trees, fors_height, forced) = (TREES, FORS_HEIGHT, 6);
    let (fors_bits, total): (usize, usize) = (trees * fors_height, heights.iter().sum());
    let mut index = extract(&digest, fors_bits, total);
    let hashes = Hashes {
        layout,
        compact_nodes: core::cell::Cell::new(64),
        short: seeded(layout, g, seed),
        long: seeded(layout, g, seed),
    };
    let (fors, mut rest) = rest.split_at(8 * FORS_BYTES);
    let mut node = hashes.fors(
        g,
        &Position::new(0, &index, heights[0]),
        &digest,
        fors,
        fors_height,
    );
    // The forced bits follow the FORS indices and the position.
    let mut checks: Bits = (0..forced)
        .map(|i| digest[(fors_bits + total + i) ^ 7].clone())
        .collect();
    for (layer, &height) in heights.iter().enumerate() {
        let pos = Position::new(layer as u8, &index, height);
        let (wots, tail) = rest.split_at(32 + CHAINS * NODE);
        let (path, remaining) = tail.split_at(height * NODE);
        rest = remaining;
        let leaf = hashes.compact_wots(g, &pos, seed, &node, wots, &mut checks);
        node = hashes.path(g, &pos, &pos.leaf, leaf, path, 2);
        index = pos.tree;
    }
    assert!(rest.is_empty());
    assert_eq!(
        hashes.compact_nodes.get(),
        if layout == Layout::Group64 { 0 } else { 64 }
    );
    finish(g, checks, &node, root)
}

const REG: &[u8; 16] = b"IWTestBonsaiReg1";
const REGION: &str = "Bonsai bindings";
struct Joined {
    base: IronwoodJoinSplit<true>,
}

impl Circuit<Fp> for Joined {
    type Config = (Config, Column<Advice>);
    type FloorPlanner = SimpleFloorPlanner;
    fn without_witnesses(&self) -> Self {
        Self {
            base: self.base.without_witnesses(),
        }
    }
    fn configure(meta: &mut ConstraintSystem<Fp>) -> Self::Config {
        let cfg = Config::configure::<true>(meta);
        let col = meta.advice_column();
        meta.enable_equality(col);
        meta.require_binary_binding(col);
        (cfg, col)
    }
    fn synthesize(
        &self,
        (cfg, col): Self::Config,
        mut layouter: impl Layouter<Fp>,
    ) -> Result<(), Error> {
        let tx = cfg.sighash;
        self.base
            .synthesize(cfg, layouter.namespace(|| "recovery"))?;
        layouter.assign_region(
            || REGION,
            |mut region| {
                for i in 0..4 {
                    region.assign_advice_from_instance(
                        || "digest or fixture registration",
                        tx,
                        i,
                        col,
                        i,
                    )?;
                }
                region.assign_advice_from_constant(|| "signature accepted", col, 4, Fp::ZERO)?;
                Ok(())
            },
        )
    }
}

fn compile(layout: Layout, joined: &Joined) -> RecoveryKey {
    let mut cells: Vec<CellAddress> = vec![];
    CircuitLayout::from_circuit(ROW_LOG, joined, |_, name, cell| {
        if name == REGION {
            cells.push(cell)
        }
    })
    .unwrap();
    cells.sort_unstable_by_key(|p| p.1);
    assert_eq!(cells.len(), 5);
    let recovery = layout::Layout::from_circuit(&joined.base).unwrap();
    // Match the joint fixture's projection boundaries. The signature and
    // registration are appended to the same builder as the two paths.
    let mut builder = super::Builder {
        circuit: Builder::new()
            .with_constant_folding()
            .require_aligned_projection()
            .with_private_advice_inlining()
            .with_word_additions(0, 0),
    };
    for (leaf, roots) in recovery.leaves.into_iter().zip(recovery.roots) {
        builder.circuit.projection_boundary();
        let digest = builder
            .path(leaf, Blake2bLayout::SharedTemporary { prf_budget: 378 })
            .unwrap();
        let digest: Vec<_> = digest.into_iter().flatten().collect();
        for (cell, bits) in roots
            .into_iter()
            .zip(digest.chunks_exact(super::ROOT_LIMB_BITS))
        {
            builder.circuit.bind(cell, bits).unwrap();
        }
    }
    let mut circuit = builder.circuit.with_word_additions(0, 378);
    let mut sk = Vec::new();
    let mut hash_bytes = Vec::new();
    for (i, hash) in recovery.hashes.iter().enumerate() {
        circuit.projection_boundary();
        let msg = hash.bind_and_return_input(&mut circuit).unwrap();
        if i == 0 {
            // The first delegated hash is PRFexpand(sk, ASK_DOMAIN).
            sk.extend_from_slice(&msg[..256]);
        }
        hash_bytes.push(hash.message_bytes());
    }
    circuit.projection_boundary();
    let g = &mut circuit;
    let mut inputs = |size: usize| (0..size).map(|_| g.input()).collect::<Result<Bits, _>>();
    let tx = inputs(256).unwrap();
    let pk = inputs(KEY * 8).unwrap();
    let sig = inputs(8 * SIG_BYTES).unwrap();
    for (cell, limb) in cells[..2].iter().zip(tx.chunks_exact(128)) {
        g.bind(*cell, limb).unwrap();
    }
    let invalid = signature(layout, g, &tx, &pk, &sig);
    g.bind(cells[4], &[invalid]).unwrap();

    // External expected tag is fixed independently of the proof at fixture setup.
    // This benchmark has no authenticated enrollment tree or privacy mechanism.
    let digest = hash(
        layout,
        g,
        initial::<64>(REG),
        0,
        &[sk.as_slice(), pk.as_slice()].concat(),
    );
    let tag = digest[..256]
        .iter()
        .map(|b| g.assign(b.clone(), None))
        .collect::<Result<Bits, _>>()
        .unwrap();
    for (cell, limb) in cells[2..4].iter().zip(tag.chunks_exact(128)) {
        g.bind(*cell, limb).unwrap();
    }
    let binary = circuit.build().unwrap();
    let recipe = super::Recipe {
        input_count: binary.input_count() - tx.len() - pk.len() - sig.len(),
        hash_bytes,
    };
    let mut columns = instance_columns();
    columns[SIGHASH_COLUMN].extend(vec![InstanceValue::Unsigned(128); 2]);
    let key = HinokiKey::from_circuit_with_separated_binary(
        ROW_LOG,
        joined,
        b"Ironwood test only recovery plus Bonsai W375 v1",
        Some(InstanceShape::new(columns)),
        binary,
        PROFILE,
    )
    .unwrap();
    RecoveryKey { key, recipe }
}

fn public(base: &IronwoodJoinSplit<true>, pk: &[u8]) -> Vec<Fp> {
    let pre = preimages::capture(base).unwrap();
    let tag = blake2b_simd::Params::new()
        .personal(REG)
        .hash_length(64)
        .to_state()
        .update(&pre[0][..32])
        .update(pk)
        .finalize();
    tag.as_bytes()[..32]
        .chunks_exact(16)
        .map(|word| Fp::from_u128(u128::from_le_bytes(word.try_into().unwrap())))
        .collect()
}

fn prove(
    k: &RecoveryKey,
    j: &Joined,
    ins: &[Vec<Fp>],
    tx: &[u8],
    pk: &[u8],
    sig: &[u8],
) -> Result<HinokiProof, String> {
    let cols = instance_refs(ins);
    assert!(k.check_instance(&cols));
    let mut w = witness_inputs(&k.recipe, &j.base, &paths(&j.base)?)?;
    w.extend(
        tx.iter()
            .chain(pk)
            .chain(sig)
            .flat_map(|&v| (0..8).map(move |i| v >> i & 1 != 0)),
    );
    k.key.prove_circuit_with_binary(j, &cols, &w)
}

fn compare(packet: Option<&[u8]>) {
    let (raw, instance) = join_split_fixture();
    let j = Joined {
        base: raw.with_blake2b::<true>(),
    };
    for (layout, words) in [(Layout::Baseline, 66768), (Layout::Group64, 64405)] {
        let k = compile(layout, &j);
        println!(
            "{layout:?} active={} packed={} digest={:02x?}",
            k.active_words(),
            k.packed_words(),
            k.key_digest()
        );
        assert_eq!(k.active_words(), words);
        assert_eq!(k.packed_words(), 1 << 17);
        let Some(data) = packet else { continue };
        assert_eq!(data.len(), KEY + 32 + SIG_BYTES);
        let (pk, rest) = data.split_at(KEY);
        let (tx, sig) = rest.split_at(32);
        assert_eq!(instance.sighash, tx);
        let mut ins = instance.to_halo2_instance();
        ins[SIGHASH_COLUMN].extend(public(&j.base, pk));
        let mut proofs = Vec::new();
        for i in 0..4 {
            let tick = Instant::now();
            let proof = prove(&k, &j, &ins, tx, pk, sig).unwrap().to_bytes();
            println!(
                "{layout:?} proof {i} including encoding {:?}",
                tick.elapsed()
            );
            proofs.push(proof);
        }
        let key = k.key.into_verifier();
        let check = |ins: &[Vec<Fp>], b: &[u8]| {
            let cols = instance_refs(ins);
            let valid = || {
                cols[PRIMARY_COLUMN][NULLIFIER_ROW] != cols[PRIMARY_COLUMN][NULLIFIER_ROW + 1]
                    && key.accepts_instance(&cols)
            };
            valid()
                && key
                    .decode_proof(b)
                    .is_some_and(|p| valid() && key.verify(&cols, &p))
        };
        for bytes in &proofs {
            assert!(check(&ins, bytes));
            for row in 0..4 {
                let mut bad = ins.clone();
                bad[SIGHASH_COLUMN][row] += Fp::ONE;
                assert!(!check(&bad, bytes));
            }
            let mut bad = bytes.clone();
            bad[bytes.len() / 2] ^= 1;
            assert!(!check(&ins, &bad));
            assert!(!check(&ins, &bytes[..bytes.len() - 1]));
        }
        let mut times = Vec::new();
        for bytes in proofs.iter().skip(1) {
            for _ in 0..12 {
                let tick = Instant::now();
                assert!(check(&ins, bytes));
                times.push(tick.elapsed());
            }
        }
        times.sort_unstable();
        let mid = times.len() / 2;
        println!(
            "{layout:?} median decode and verify {:?}",
            (times[mid - 1] + times[mid]) / 2
        );
    }
}

#[test]
#[ignore = "compiles two integrated Recovery and W375 keys"]
fn compare_commitment_sizes() {
    compare(None);
}

#[test]
#[ignore = "requires W375_PACKET and generates full proofs"]
fn compare_proofs() {
    let path = std::env::var_os("W375_PACKET").expect("supply a synthetic W375 packet");
    let packet = std::fs::read(path).unwrap();
    compare(Some(&packet));
}

#[test]
fn node_prefix_matches_blake2s_before_and_after_the_budget_runs_out() {
    // First 18 bytes of BLAKE2s-256 over a zero-padded seed block,
    // a 22-byte zero address and one or two nodes, computed with hashlib.
    let mut g = Builder::new()
        .with_constant_folding()
        .require_aligned_projection();
    let seed: Bits = (0..NODE).map(|_| g.input().unwrap()).collect();
    let state = seeded::<32>(Layout::Group64, &mut g, &seed);
    let budget = core::cell::Cell::new(1);
    let mut inputs: Vec<u8> = (0..18).collect();
    let mut outputs = Vec::new();
    for len in [36u8, 18, 18] {
        let mut message = vec![Wire::constant(false); 22 * 8];
        inputs.extend(0..len);
        message.extend((0..usize::from(len) * 8).map(|_| g.input().unwrap()));
        let digest = blake2::short_node(Layout::Group64, &mut g, state.clone(), &message, &budget);
        assert_eq!(budget.get(), usize::from(len == 36));
        outputs.push(
            digest
                .iter()
                .map(|w| g.wire_index(w).unwrap())
                .collect::<Vec<_>>(),
        );
    }
    let input = inputs
        .into_iter()
        .flat_map(super::byte_bits)
        .collect::<Vec<_>>();
    let witness = g.build().unwrap().evaluate(&input).unwrap();
    for (slots, expected) in outputs.iter().zip([
        "a0ec3193154ec363174ddf0a1756757506c0",
        "8578b4b290ffb507f0e6cc78b49f651547ab",
        "8578b4b290ffb507f0e6cc78b49f651547ab",
    ]) {
        let bits: Vec<_> = slots.iter().map(|&slot| witness[slot]).collect();
        assert_eq!(
            bits,
            hex::decode(expected)
                .unwrap()
                .into_iter()
                .flat_map(super::byte_bits)
                .collect::<Vec<_>>()
        );
    }
}

fn ordered_pair(g: &mut Builder, direction: &Wire, node: &Wire, delta: Wire) -> [Wire; 2] {
    // The product toggles the left bit only when the children differ and
    // direction selects the sibling. XOR with their difference gives the other bit.
    let left = g
        .assign(node.clone(), Some([direction.clone(), delta.clone()]))
        .unwrap();
    let right = g.assign(g.xor(&left, &delta).unwrap(), None).unwrap();
    [left, right]
}

#[test]
fn path_pair_preserves_both_children_in_either_direction() {
    let mut g = Builder::new().with_constant_folding();
    let [direction, node, sibling] = core::array::from_fn(|_| g.input().unwrap());
    let delta = g.xor(&node, &sibling).unwrap();
    let slots =
        ordered_pair(&mut g, &direction, &node, delta).map(|bit| g.wire_index(&bit).unwrap());
    let circuit = g.build().unwrap();
    for i in 0..8 {
        let [swap, a, b] = [1, 2, 4].map(|mask| i & mask != 0);
        let witness = circuit.evaluate(&[swap, a, b]).unwrap();
        assert_eq!(
            slots.map(|slot| witness[slot]),
            if swap { [b, a] } else { [a, b] }
        );
    }
}

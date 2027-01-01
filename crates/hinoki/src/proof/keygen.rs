//! Build the Hinoki key from a Halo 2 circuit and its binary bindings.

use crate::CircuitLayout;
use ff::PrimeField;
use pasta_curves::pallas::Base as Fp;

use crate::{
    BinaryCircuit, CellAddress, InstanceShape,
    circuit::relation::{FieldSide, Relation},
    pcs::{BinaryMasks, Policy, Shape},
};
use halo2_proofs::plonk::{
    Circuit, ConstraintSystem,
    backend::{AdviceSelection, Assembled, assemble},
};

use super::{
    HinokiKey, OpeningProfile,
    reductions::{fp64_bit_sumcheck, masked_pallas, sumcheck::arity},
};

/// Arithmetic layout choices for separated binary key generation.
#[derive(Clone, Copy, Debug, Default)]
pub struct KeygenOptions {
    pub(crate) preserve_private_advice: bool,
}

impl KeygenOptions {
    /// Retain the earlier layout with only linear advice elimination.
    /// Use this when reproducing a key made without private advice inlining.
    pub fn without_private_advice_inlining(mut self) -> Self {
        self.preserve_private_advice = true;
        self
    }

    /// Like [`HinokiKey::from_circuit_with_separated_binary`] with explicit layout choices.
    pub fn compile<C: Circuit<Fp>>(
        self,
        k: u32,
        circuit: &C,
        domain: &'static [u8],
        instance_shape: InstanceShape,
        binary: BinaryCircuit,
        profile: OpeningProfile<'_>,
    ) -> Result<HinokiKey, String> {
        let rows = profile
            .row_log
            .and_then(|log| 1usize.checked_shl(log.try_into().ok()?))
            .ok_or("separated binary layout requires an explicit opening row log")?;
        let mut cs = ConstraintSystem::default();
        let config = C::configure(&mut cs);
        let data = assemble(k, cs, config, circuit).map_err(debug_error)?;
        let relation =
            Relation::compile_for_key(&data, instance_shape, binary, Some(self), Some(rows))?;
        // The relation replaces the assembled circuit, which is a few hundred
        // megabytes, so free it before the digest and the schedule.
        drop(data);
        HinokiKey::from_relation(relation, domain, profile)
    }

    /// Like [`Self::compile`], but `binary` builds the binary circuit. With
    /// the `multicore` feature it can run while the field circuit is
    /// compiled. The key is the same as [`Self::compile`] makes from the
    /// circuit that `binary` returns.
    ///
    /// `bindings` says what [`BinaryCircuit::bindings`] of that circuit will
    /// be, in any order. Nothing else of the binary circuit affects the
    /// field side of the key, so it is compiled for these bindings without
    /// waiting. If `binary` returns a circuit with other bindings, the field
    /// side is compiled again for those, and only the time is lost.
    ///
    /// If `binary` fails, the error is its error.
    #[allow(clippy::too_many_arguments)]
    pub fn compile_with<C: Circuit<Fp> + Sync>(
        self,
        k: u32,
        circuit: &C,
        domain: &'static [u8],
        instance_shape: InstanceShape,
        bindings: &[(CellAddress, usize)],
        binary: impl FnOnce() -> Result<BinaryCircuit, String> + Send,
        profile: OpeningProfile<'_>,
    ) -> Result<HinokiKey, String> {
        let assembled = || {
            let mut cs = ConstraintSystem::default();
            let config = C::configure(&mut cs);
            assemble(k, cs, config, circuit).map_err(debug_error)
        };
        self.compile_assembled(assembled, domain, instance_shape, bindings, binary, profile)
    }

    /// Like [`Self::compile_with`], for a circuit that
    /// [`CircuitLayout::from_circuit`] has already synthesized.
    ///
    /// A caller that looks for the cells its binary circuit binds has run
    /// the circuit's synthesis to find them. The layout it got holds all
    /// that a key needs of the circuit, so this does not synthesize it a
    /// second time. The key is the same as [`Self::compile_with`] makes from
    /// the circuit and row count that the layout was made from.
    pub fn compile_synthesized(
        self,
        layout: CircuitLayout,
        domain: &'static [u8],
        instance_shape: InstanceShape,
        bindings: &[(CellAddress, usize)],
        binary: impl FnOnce() -> Result<BinaryCircuit, String> + Send,
        profile: OpeningProfile<'_>,
    ) -> Result<HinokiKey, String> {
        let assembled = || Ok(layout.into_assembled());
        self.compile_assembled(assembled, domain, instance_shape, bindings, binary, profile)
    }

    fn compile_assembled(
        self,
        assembled: impl FnOnce() -> Result<Assembled<Fp>, String> + Send,
        domain: &'static [u8],
        instance_shape: InstanceShape,
        bindings: &[(CellAddress, usize)],
        binary: impl FnOnce() -> Result<BinaryCircuit, String> + Send,
        profile: OpeningProfile<'_>,
    ) -> Result<HinokiKey, String> {
        let rows = profile
            .row_log
            .and_then(|log| 1usize.checked_shl(log.try_into().ok()?))
            .ok_or("separated binary layout requires an explicit opening row log")?;
        // A key needs a schedule of its binary circuit and what its digest
        // absorbs for the circuit, and both read the circuit alone. So they
        // are made from when the circuit is whole, beside what is left of
        // the field side and beside binding the circuit to it, which reads
        // the circuit and changes nothing of it.
        //
        // On one processor nothing is made beside anything. The key is
        // then built in the order it was before: the binary circuit, the
        // field side, and the schedule and the digest when the two are
        // bound, in memory that the field side has freed by then.
        let one = std::thread::available_parallelism().is_ok_and(|n| n.get() == 1);
        let (whole, part) = (std::sync::OnceLock::new(), std::sync::OnceLock::new());
        let bound = crate::multicore::scope(|scope| {
            let (whole, part) = (&whole, &part);
            let binary = || {
                // Each cell is set here and nowhere else, with what was made
                // before it is taken: the making uses the pool, and nothing
                // that uses the pool runs inside a cell that waits.
                let made = binary();
                let binary: &BinaryCircuit = whole.get_or_init(|| made).as_ref()?;
                if !one {
                    scope.spawn(move |_| {
                        let made = BinaryPart::new(binary);
                        part.get_or_init(|| made);
                    });
                }
                Ok::<_, &String>(binary)
            };
            let field = || {
                let data = assembled()?;
                #[cfg(feature = "hinoki-trace")]
                if crate::trace::enabled() {
                    crate::trace::assembled(&data, bindings);
                }
                let shape = instance_shape.clone();
                let field = FieldSide::compile(&data, shape, bindings, Some(self));
                // A failure here is found again below, after the errors that
                // `compile` reports first.
                let mut field = field.ok();
                // What the field side has no more use for takes
                // milliseconds to free, and the key waits for this thread
                // unless the binary circuit takes longer. It is freed once
                // the key is made.
                let spent = field.as_mut().and_then(FieldSide::take_spent);
                Ok::<_, String>((data, field, spent))
            };
            // The field side goes on the thread that waits for both, which
            // then binds them at once. Were it the binary circuit's, the
            // thread would take up what was just given to the scope, and the
            // field side would wait for that.
            let (field, binary) = if one {
                let (binary, field) = crate::multicore::join(binary, field);
                (field, binary)
            } else {
                crate::multicore::join(field, binary)
            };
            let binary = binary.map_err(String::clone)?;
            let (data, field, spent) = field?;
            let relation = Relation::compile_bound(
                &data,
                instance_shape,
                binary,
                Some(self),
                Some(rows),
                field,
            )?;
            Ok::<_, String>((relation, data, spent))
        });
        let (mut relation, data, spent) = bound?;
        let Some(Ok(binary)) = whole.into_inner() else {
            unreachable!("a relation was bound to a binary circuit");
        };
        let part = part.into_inner();
        relation.binary = binary;
        // As in `compile`, free the assembled circuit before the digest.
        // Nothing waits for that: it is freed as the key is made.
        let key = || HinokiKey::from_relation_with(relation, domain, profile, part);
        let key = crate::multicore::join(move || drop(data), key).1;
        // What the field side left is freed by a worker with nothing else
        // to do, and the key is not kept for it.
        if let Some(spent) = spent {
            spent.free_later();
        }
        key
    }
}

/// What a key needs of its binary circuit alone, made before the circuit is
/// in a relation.
struct BinaryPart {
    /// [`BinaryCircuit::prepare_evaluation`] of the circuit.
    prepared: Result<(), &'static str>,
    /// What [`relation_digest`] absorbs for the circuit, if it has a bit.
    section: Option<Vec<u8>>,
}

impl BinaryPart {
    fn new(binary: &BinaryCircuit) -> Self {
        let section = || (binary.bits != 0).then(|| binary_section(binary));
        let (prepared, section) = crate::multicore::join(|| binary.prepare_evaluation(), section);
        Self { prepared, section }
    }
}

impl HinokiKey {
    /// Compile a compact masked proof with hash-only columns outside the
    /// arithmetic opening. Keep the word additions in the arithmetic prefix
    /// and check hash bindings as bit equalities in the binary opening.
    /// Pass an empty binary circuit for a circuit with only Pallas constraints.
    ///
    /// Key generation inlines eligible private advice, limiting rewritten gates
    /// to degree six and 64 expanded terms. Only factored relations allow new
    /// nested products. See [`KeygenOptions::without_private_advice_inlining`]
    /// to reproduce earlier keys and proofs.
    ///
    /// The instance shape fixes the length of every public column. Native Halo 2
    /// pads a short column with zeros, but these transcripts absorb the lengths,
    /// so the key accepts a single encoding of each statement.
    pub fn from_circuit_with_separated_binary<C: Circuit<Fp>>(
        k: u32,
        circuit: &C,
        domain: &'static [u8],
        instance_shape: InstanceShape,
        binary: BinaryCircuit,
        profile: OpeningProfile<'_>,
    ) -> Result<Self, String> {
        KeygenOptions::default().compile(k, circuit, domain, instance_shape, binary, profile)
    }

    pub(super) fn from_relation(
        relation: Relation,
        domain: &'static [u8],
        profile: OpeningProfile<'_>,
    ) -> Result<Self, String> {
        Self::from_relation_with(relation, domain, profile, None)
    }

    /// [`Self::from_relation`], with what `binary` holds of the binary
    /// circuit of `relation`, if it was made already.
    fn from_relation_with(
        relation: Relation,
        domain: &'static [u8],
        profile: OpeningProfile<'_>,
        binary: Option<BinaryPart>,
    ) -> Result<Self, String> {
        // Where the proof's parts go depends on the relation's sizes alone,
        // and the digest on none of that. So both are made at a time. An
        // error of the first is the one reported, as when it came first.
        let layouts = || {
            let shape = Self::witness_shape(relation.bits, profile)?;
            let pallas = masked_pallas::Layout::new(&relation);
            let (bits, opening) =
                fp64_bit_sumcheck::Layout::with_opening(&relation, shape, pallas)?;
            let shape = opening.shape;
            let binary_arity =
                (relation.binary.bits != 0).then(|| arity(relation.binary.product_count()));
            let mut binary_masks = BinaryMasks::new(opening, binary_arity);
            for count in relation.binary.temporary_levels() {
                if binary_arity.is_none() {
                    return Err(String::from("temporary products require binary slots"));
                }
                binary_masks.extend_circuit(arity(count));
            }
            // A compact opening stores each work nonce in sixteen bits. Refuse a
            // nesting depth whose batched checks would often need a longer one.
            if relation.compact_opening_work() && !binary_masks.fits_compact_work() {
                return Err("temporary products nest too deeply for compact opening work".into());
            }
            let beep = Self::opening_policy(profile, shape, binary_masks.committed_words())?;
            if profile.final_log != 0 && beep.final_log() != profile.final_log {
                return Err("invalid BEEP final message length".into());
            }
            Ok((shape, pallas, bits, opening, binary_masks, beep))
        };
        // Proving evaluates the binary circuit from a schedule that depends
        // on the circuit alone. Make it here, beside the digest, so that the
        // first proof does not. A key that was given the circuit apart has
        // the schedule, and what the digest absorbs for the circuit.
        let digest = || match binary {
            Some(binary) => (relation_digest(&relation, binary.section), binary.prepared),
            None => crate::multicore::join(
                || relation_digest(&relation, None),
                || relation.binary.prepare_evaluation(),
            ),
        };
        // Which cells are advice reads the relation alone too, and is made
        // beside the other two.
        let advice =
            || AdviceSelection::new(relation.rows, relation.advice_len, relation.advice_cells());
        let layouts = || crate::multicore::join(layouts, advice);
        let ((layouts, advice_selection), (digest, prepared)) =
            crate::multicore::join(layouts, digest);
        let (shape, pallas, bits, opening, binary_masks, beep) = layouts?;
        prepared?;
        let key = Self {
            relation,
            advice_selection,
            domain,
            digest,
            shape,
            beep,
            binary_masks,
            pallas,
            bits,
            opening,
        };
        #[cfg(feature = "hinoki-trace")]
        {
            use crate::trace::{numbers, record};
            record("key/domain", domain);
            key.relation.trace_program();
            record("key/digest", &key.key_digest());
            record("key/relation", &digest);
            numbers(
                "key/grid",
                &[
                    shape.log_rows(),
                    shape.log_bits(),
                    key.relation.binary_start,
                ],
            );
            key.beep.trace_policy();
        }
        Ok(key)
    }

    fn witness_shape(bits: usize, profile: OpeningProfile<'_>) -> Result<Shape, &'static str> {
        let log = arity(bits).max(20);
        let log_rows = profile
            .row_log
            .unwrap_or_else(|| (log.div_ceil(2).max(16) + 2).min(log - 1));
        let log_columns = log
            .checked_sub(log_rows)
            .ok_or("row log exceeds witness arity")?;
        Shape::new(log_rows, log_columns).ok_or("invalid BitZ witness shape")
    }

    fn opening_policy(
        profile: OpeningProfile<'_>,
        shape: Shape,
        active_words: usize,
    ) -> Result<Policy, String> {
        let rates = profile
            .ladder
            .strip_prefix("beep-mask-pallas-compact:")
            .ok_or("fp64 requires the compact masked BEEP schedule")?;
        let (rates, slack_logs) = match rates.split_once('~') {
            Some((rates, logs)) => {
                let (first, second) = logs.split_once('-').ok_or("expected two Johnson slacks")?;
                (
                    rates,
                    Some([
                        first.parse().map_err(debug_error)?,
                        second.parse().map_err(debug_error)?,
                    ]),
                )
            }
            None => (rates, None),
        };
        let (first, second) = rates
            .split_once('-')
            .map_or((rates, None), |(first, second)| (first, Some(second)));
        let first: usize = first.parse().map_err(debug_error)?;
        let second = match second {
            Some(second) => second.parse().map_err(debug_error)?,
            None => first.checked_add(1).ok_or("invalid BEEP parameters")?,
        };
        Policy::new(
            shape.log_packed_len(),
            [first, second],
            profile.query_grinding,
            profile.recursive_k,
            active_words,
            slack_logs,
        )
        .ok_or("invalid BEEP parameters")?
        .with_fold_raise(profile.fold_raise)
        .map_err(Into::into)
    }
}

fn debug_error(error: impl std::fmt::Debug) -> String {
    format!("{error:?}")
}

/// What [`relation_digest`] absorbs for a section that `write` writes: the
/// digests of its chunks and its length.
fn chunked_section(
    _path: &str,
    write: &(dyn Fn(&mut crate::transcript::BufferedHasher<'_>) + Sync),
) -> Vec<u8> {
    let written = record_section(write);
    // What was encoded on the workers is hashed where it lies.
    #[cfg(feature = "hinoki-trace")]
    for piece in &written {
        crate::trace::record(_path, piece);
    }
    section_digests(&written)
}

fn record_section(write: impl FnOnce(&mut crate::transcript::BufferedHasher<'_>)) -> Vec<Vec<u8>> {
    let mut written = crate::transcript::BufferedHasher::recording();
    write(&mut written);
    written.into_pieces()
}

fn section_digests(written: &[Vec<u8>]) -> Vec<u8> {
    use crate::transcript::{BufferedHasher, ChunkedSection};
    let mut digests = BufferedHasher::recording();
    let mut chunks = ChunkedSection::new(&mut digests);
    chunks.update(written);
    chunks.finish();
    digests.into_bytes()
}

/// What [`relation_digest`] absorbs for the binary circuit of a relation.
/// It reads the circuit alone.
fn binary_section(binary: &BinaryCircuit) -> Vec<u8> {
    chunked_section("compile/binary", &|h| binary.absorb_into(h))
}

pub(crate) const CIRCUIT_DIGEST_DOMAIN: &str = "zcash/halo2-bitz/native-pallas-key/v1";

/// The digest of a relation. `binary` is [`binary_section`] of its binary
/// circuit, if that was made already.
fn relation_digest(relation: &Relation, binary: Option<Vec<u8>>) -> [u8; 32] {
    use crate::transcript::BufferedHasher;
    let mut hasher = crate::suite::domain(CIRCUIT_DIGEST_DOMAIN);
    let mut h = BufferedHasher::new(&mut hasher);
    // The field equations, the binary circuit and where its slots go are
    // the three long sections, and none reads what the hasher has absorbed.
    // Each is written out and hashed in chunks, all three at a time, and
    // the hasher is then given what stands for each section where the
    // section belongs: the digests of its chunks and its length. So no
    // long run of bytes goes through the one hasher, which takes them on
    // one worker. A section says where it ends, so what follows one is
    // read in one way. Most of the binary circuit is hashed in chunks as it
    // is written, and what is written out is far shorter than the circuit.
    let binary = || {
        (relation.binary.bits != 0).then(|| {
            crate::multicore::join(
                || binary.unwrap_or_else(|| binary_section(&relation.binary)),
                || {
                    let placement = relation.separated_binary.as_ref();
                    placement.map(|placement| {
                        chunked_section("compile/placement", &|h| placement.absorb(h))
                    })
                },
            )
        })
    };
    let fields = || chunked_section("compile/fields", &|h| relation_fields(relation, h));
    let (binary, fields) = crate::multicore::join(binary, fields);
    relation_input(relation, &fields, binary, &mut h);
    drop(h);
    *hasher.finalize().as_array()
}

fn relation_input(
    relation: &Relation,
    fields: &[u8],
    binary: Option<(Vec<u8>, Option<Vec<u8>>)>,
    h: &mut crate::transcript::BufferedHasher<'_>,
) {
    h.update(b"Pallas relation in chunks v1");
    h.update(fields);
    relation.instance_shape.bind(h);
    if let Some((binary, placement)) = binary {
        h.update(b"binary circuit placement v2");
        h.update(&(relation.binary_start as u64).to_le_bytes());
        h.update(&binary);
        h.update(&[u8::from(placement.is_some())]);
        if let Some(placement) = placement {
            h.update(&placement);
        }
    }
    use crate::transcript::BufferedHasher;

    let write_optional = |h: &mut BufferedHasher<'_>| {
        let number = |h: &mut BufferedHasher<'_>, x: usize| {
            h.update(&(x as u64).to_le_bytes());
        };
        if !relation.bit_products.is_empty() {
            h.update(b"batched Pallas bit products v1");
            number(h, relation.bit_products.len());
            for product in &relation.bit_products {
                number(h, product.equation as usize);
                for slot in [product.output, product.left, product.right] {
                    h.update(&slot.to_le_bytes());
                }
            }
        }
        if !relation.selections.is_empty() {
            h.update(b"shared Pallas point selection v2");
            number(h, relation.selections.len());
            for selection in &relation.selections {
                selection.absorb(h);
            }
        }
    };
    write_optional(h);
    #[cfg(feature = "hinoki-trace")]
    if crate::trace::enabled() {
        let mut optional = BufferedHasher::recording();
        write_optional(&mut optional);
        crate::trace::record("compile/optional", &optional.into_bytes());
    }
}

#[cfg(feature = "verifier-fingerprint")]
pub(crate) struct RelationExport {
    pub(crate) input: Vec<u8>,
    pub(crate) sections: [Vec<Vec<u8>>; 3],
    /// What each section hashes in chunks of its own, in the order in which the section
    /// has the digests of those chunks.
    pub(crate) nested: [Vec<Vec<u8>>; 3],
}

#[cfg(feature = "verifier-fingerprint")]
pub(crate) fn export_relation(relation: &Relation) -> RelationExport {
    // A section as [`record_section`] gives it, with what it hashes in chunks of its own.
    fn record(
        write: impl FnOnce(&mut crate::transcript::BufferedHasher<'_>),
    ) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
        let mut written = crate::transcript::BufferedHasher::recording_sections();
        write(&mut written);
        written.into_pieces_and_sections()
    }
    let (fields, fields_nested) = record(|h| relation_fields(relation, h));
    let mut binary = (Vec::new(), Vec::new());
    let mut placement = (Vec::new(), Vec::new());
    let binary_digests = (relation.binary.bits != 0).then(|| {
        binary = record(|h| relation.binary.absorb_into(h));
        let placement_digests = relation.separated_binary.as_ref().map(|layout| {
            placement = record(|h| layout.absorb(h));
            section_digests(&placement.0)
        });
        (section_digests(&binary.0), placement_digests)
    });
    let mut input = crate::transcript::BufferedHasher::recording();
    relation_input(
        relation,
        &section_digests(&fields),
        binary_digests,
        &mut input,
    );
    RelationExport {
        input: input.into_bytes(),
        sections: [fields, binary.0, placement.0],
        nested: [fields_nested, binary.1, placement.1],
    }
}

/// The first section of [`relation_digest`]: the sizes, the slots, the
/// equations, the products and the public cells.
fn relation_fields(relation: &Relation, h: &mut crate::transcript::BufferedHasher<'_>) {
    let number = |h: &mut crate::transcript::BufferedHasher<'_>, x: usize| {
        h.update(&(x as u64).to_le_bytes());
    };
    for n in [
        relation.bits,
        relation.rows,
        relation.advice_len,
        relation.slots.len(),
        relation.equations.len(),
        relation.products.len(),
        relation.public.len(),
        relation.instance_columns,
    ] {
        number(h, n);
    }
    // A relation has fewer than 2^32 bits, so its slots, its equations and
    // the lengths of its forms are each written in four bytes.
    let short = |x: usize| u32::try_from(x).expect("a relation has fewer than 2^32 bits");
    h.update(b"Pallas relation in short numbers v1");
    let mut slots = Vec::with_capacity(8 * relation.slots.len());
    for slot in &relation.slots {
        slots.extend_from_slice(&short(slot.bit()).to_le_bytes());
        slots.extend_from_slice(&short(slot.width()).to_le_bytes());
    }
    h.update(&slots);
    // A relation has few distinct coefficients and a million terms. The
    // coefficients are written once, in the order of their indices, and
    // each term names its coefficient by index: eight bytes a term in place
    // of thirty-six. An index is below the number of coefficients, which
    // comes first, so the bytes say which coefficient every term has.
    h.update(b"Pallas coefficients by index v1");
    number(h, relation.coefficients().len());
    for coefficient in relation.coefficients() {
        h.update(coefficient.to_repr().as_ref());
    }
    // The equations and products are written on all workers, some at a
    // time. The hash reads them in order.
    use crate::circuit::binary_circuit::encode_blocks;
    let number_to = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&short(x).to_le_bytes());
    let terms_to = |out: &mut Vec<u8>, form: &_| {
        for (slot, coefficient) in relation.indexed_terms(form) {
            out.extend_from_slice(&slot.to_le_bytes());
            out.extend_from_slice(&coefficient.to_le_bytes());
        }
    };
    for equations in relation.equations.chunks(1 << 14) {
        for bytes in encode_blocks(equations, 64, |equations| {
            let mut out = Vec::new();
            for equation in equations {
                out.extend_from_slice(&equation.constant.index().to_le_bytes());
                number_to(&mut out, equation.linear.len());
                terms_to(&mut out, &equation.linear);
            }
            out
        }) {
            h.update_owned(bytes);
        }
    }
    if relation.factored {
        h.update(b"factored Pallas gates v1");
    }
    let runs: Vec<_> = (relation.product_runs())
        .flat_map(|run| run.pieces(64))
        .collect();
    for runs in runs.chunks(1 << 8) {
        for bytes in encode_blocks(runs, 1, |run| {
            let run = run[0];
            let mut out = Vec::new();
            for (term, factors) in run.iter() {
                number_to(&mut out, term.equation as usize);
                number_to(&mut out, run.degree);
                for form in factors {
                    number_to(&mut out, form.len());
                    terms_to(&mut out, &form);
                }
                out.extend_from_slice(&term.coefficient.index().to_le_bytes());
            }
            out
        }) {
            h.update_owned(bytes);
        }
    }
    for &(equation, cell) in &relation.public {
        number(h, equation);
        h.update(&cell.to_le_bytes());
    }
}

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
        let (binary, field) = crate::multicore::join(binary, || {
            let data = assembled()?;
            // A failure here is found again below, after the errors that
            // `compile` reports first.
            let field =
                FieldSide::compile(&data, instance_shape.clone(), bindings, Some(self)).ok();
            Ok::<_, String>((data, field))
        });
        let binary = binary?;
        let (data, field) = field?;
        let relation = Relation::compile_with_field(
            &data,
            instance_shape,
            binary,
            Some(self),
            Some(rows),
            field,
        )?;
        // As in `compile`, free the assembled circuit before the digest.
        drop(data);
        HinokiKey::from_relation(relation, domain, profile)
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
        let shape = Self::witness_shape(relation.bits, profile)?;
        let pallas = masked_pallas::Layout::new(&relation);
        let (bits, opening) = fp64_bit_sumcheck::Layout::with_opening(&relation, shape, pallas)?;
        let shape = opening.shape;
        let binary_arity =
            (relation.binary.bits != 0).then(|| arity(relation.binary.product_count()));
        let mut binary_masks = BinaryMasks::new(opening, binary_arity);
        for count in relation.binary.temporary_levels() {
            if binary_arity.is_none() {
                return Err("temporary products require binary slots".into());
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
        // Proving evaluates the binary circuit from a schedule that depends
        // on the circuit alone. Make it here, beside the digest, so that the
        // first proof does not.
        let (digest, prepared) = crate::multicore::join(
            || relation_digest(&relation),
            || relation.binary.prepare_evaluation(),
        );
        prepared?;
        let advice_selection =
            AdviceSelection::new(relation.rows, relation.advice_len, relation.advice_cells());
        Ok(Self {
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
        })
    }

    /// Exercise the same shape and schedule selection as key generation without
    /// compiling the circuit for each sampled opening.
    #[cfg(test)]
    pub(crate) fn test_opening_policy(
        bits: usize,
        profile: OpeningProfile<'_>,
        words: usize,
    ) -> Policy {
        let shape = Self::witness_shape(bits, profile).unwrap();
        let policy = Self::opening_policy(profile, shape, words).unwrap();
        assert!(profile.final_log == 0 || profile.final_log == policy.final_log());
        policy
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
        .ok_or_else(|| "invalid BEEP parameters".into())
    }
}

fn debug_error(error: impl std::fmt::Debug) -> String {
    format!("{error:?}")
}

fn relation_digest(relation: &Relation) -> [u8; 32] {
    use crate::transcript::{BufferedHasher, ChunkedSection};
    let mut hasher = crate::suite::domain("zcash/halo2-bitz/native-pallas-key/v1");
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
    let section = |write: &(dyn Fn(&mut BufferedHasher<'_>) + Sync)| {
        let mut written = BufferedHasher::recording();
        write(&mut written);
        let written = written.into_bytes();
        let mut digests = BufferedHasher::recording();
        let mut chunks = ChunkedSection::new(&mut digests);
        chunks.update(&[written]);
        chunks.finish();
        digests.into_bytes()
    };
    let binary = || {
        (relation.binary.bits != 0).then(|| {
            crate::multicore::join(
                || section(&|h| relation.binary.absorb_into(h)),
                || {
                    let placement = relation.separated_binary.as_ref();
                    placement.map(|placement| section(&|h| placement.absorb(h)))
                },
            )
        })
    };
    let fields = || section(&|h| relation_fields(relation, h));
    let (binary, fields) = crate::multicore::join(binary, fields);
    h.update(b"Pallas relation in chunks v1");
    h.update(&fields);
    relation.instance_shape.bind(h.hasher());
    if let Some((binary, placement)) = binary {
        h.update(b"binary circuit placement v2");
        h.update(&(relation.binary_start as u64).to_le_bytes());
        h.update(&binary);
        h.update(&[u8::from(placement.is_some())]);
        if let Some(placement) = placement {
            h.update(&placement);
        }
    }
    let number = |h: &mut BufferedHasher<'_>, x: usize| {
        h.update(&(x as u64).to_le_bytes());
    };
    if !relation.bit_products.is_empty() {
        h.update(b"batched Pallas bit products v1");
        number(&mut h, relation.bit_products.len());
        for product in &relation.bit_products {
            number(&mut h, product.equation as usize);
            for slot in [product.output, product.left, product.right] {
                h.update(&slot.to_le_bytes());
            }
        }
    }
    if !relation.selections.is_empty() {
        h.update(b"shared Pallas point selection v2");
        number(&mut h, relation.selections.len());
        for selection in &relation.selections {
            selection.absorb(h.hasher());
        }
    }
    drop(h);
    *hasher.finalize().as_array()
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
            h.update(&bytes);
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
            h.update(&bytes);
        }
    }
    for &(equation, cell) in &relation.public {
        number(h, equation);
        h.update(&cell.to_le_bytes());
    }
}

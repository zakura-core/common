import sys,io
R='/tmp/claude-0/s/819529963963/scratchpad/cv/layers/ws/crates/hinoki/src/'
def sub(path, old, new, count=1):
    p=R+path; s=open(p).read()
    assert s.count(old)==count, (path, old[:60], s.count(old))
    open(p,'w').write(s.replace(old,new))

sub('lib.rs', 'mod binary_field;\n', 'mod binary_field;\npub mod cv;\n')

# ---- masked_pallas
f='proof/reductions/masked_pallas.rs'
sub(f, '''    fn read(&mut self, value: impl FnOnce(&[Fp]) -> Fp) -> Option<Fp> {
        let field = match &mut self.wire {
            Wire::Prove(bytes) => {
                let value = value(self.pads.expect("prover pads"));''',
'''    fn read(
        &mut self,
        slot: usize,
        coef: Fp,
        tag: &'static str,
        value: impl FnOnce(&[Fp]) -> Fp,
    ) -> Option<Fp> {
        let field = match &mut self.wire {
            Wire::Prove(bytes) => {
                let pads = self.pads.expect("prover pads");
                let value = crate::cv::emit_fp(slot, coef, pads[slot], value(pads), tag);''')
sub(f, 'self.read(|pads| clear.unwrap() + pads[index])?', 'self.read(index, Fp::ONE, "pallas-message", |pads| clear.unwrap() + pads[index])?')
sub(f, 'let x = self.read(|pads| evaluate(left, pads) + pads[a])?;', 'let x = self.read(a, Fp::ONE, "pallas-operand", |pads| evaluate(left, pads) + pads[a])?;')
sub(f, 'let y = self.read(|pads| evaluate(right, pads) + pads[b])?;', 'let y = self.read(b, Fp::ONE, "pallas-operand", |pads| evaluate(right, pads) + pads[b])?;')
sub(f, 'let d = self.read(|pads| pads[a] - tau * pads[a_alt])?;', 'let d = self.read(a_alt, -tau, "pallas-sacrifice", |pads| pads[a] - tau * pads[a_alt])?;')
sub(f, 'let e = self.read(|pads| pads[b] - pads[b_alt])?;', 'let e = self.read(b_alt, -Fp::ONE, "pallas-sacrifice", |pads| pads[b] - pads[b_alt])?;')
sub(f, '''                let nonce = grind(self.transcript);
                bytes.extend_from_slice(&nonce.to_le_bytes());''', '''                let nonce = grind(self.transcript);
                crate::cv::nonce("pallas", 8);
                bytes.extend_from_slice(&nonce.to_le_bytes());''')
sub(f, '''    let Wire::Prove(bytes) = exchange.wire else {
        unreachable!()
    };
    Some((bytes, claim))''', '''    let Wire::Prove(bytes) = exchange.wire else {
        unreachable!()
    };
    crate::cv::len("pallas-stream", bytes.len());
    crate::cv::info(format!("pallas layout: messages={} products={} gate_rounds={} batch_products={} pad_words={}", layout.messages, layout.products, layout.gate_rounds, layout.batch_products(), layout.words()));
    Some((bytes, claim))''')

# ---- sumcheck trait + bit_sumcheck message
f='proof/reductions/sumcheck.rs'
sub(f, '''    fn challenge(transcript: &mut Blake2sTranscript) -> Self;
}''', '''    fn challenge(transcript: &mut Blake2sTranscript) -> Self;
    fn cv_emit(_slot: usize, _mask: Self, computed: Self) -> Self {
        computed
    }
}''')
f='proof/reductions/bit_sumcheck.rs'
sub(f, '''            let [a, b] = masks.get(round).copied().unwrap_or([S::SC_ZERO; 2]);
            [constant + a, quadratic + b]''', '''            let Some(&[a, b]) = masks.get(round) else {
                return [constant, quadratic];
            };
            [
                S::cv_emit(2 * round, a, constant + a),
                S::cv_emit(2 * round + 1, b, quadratic + b),
            ]''')
f='proof/reductions/fp64_bit_sumcheck.rs'
sub(f, '''    fn challenge(transcript: &mut Blake2sTranscript) -> Self {
        Self::sample(transcript)
    }
}''', '''    fn challenge(transcript: &mut Blake2sTranscript) -> Self {
        Self::sample(transcript)
    }
    fn cv_emit(slot: usize, mask: Self, computed: Self) -> Self {
        crate::cv::emit_fq2(slot, mask, computed)
    }
}''')
sub(f, 'let columns = core::array::from_fn(|i| clear[i] ^ (column_pads[i] & mask));',
 '''let columns = core::array::from_fn(|i| {
            crate::cv::emit_bits(
                crate::cv::Fam::Col,
                i,
                self.column_bits,
                8,
                u128::from(column_pads[i] & mask),
                u128::from(clear[i] ^ (column_pads[i] & mask)),
                "fp64-column",
            ) as u64
        });
        crate::cv::info(format!("fp64 layout: column_bits={} rounds={} limbs={}", self.column_bits, masks.len(), self.chunks.intervals().len()));''')
sub(f, '''        let proof = Proof { columns, rounds };
        let value''', '''        crate::cv::nonce("fp64", 8 * rounds.len());
        let proof = Proof { columns, rounds };
        crate::cv::len("fp64-stream", Proof::encoded_len(proof.rounds.len()));
        let value''')

# ---- bitz
f='pcs/bitz/mod.rs'
sub(f, '''    let masked = exchange.integer(QUOTIENT_BYTES, || {
        let (witness, clear) = value.expect("prover quotient");
        u128::from(clear) ^ word(witness, start, QUOTIENT_BITS)
    })?;''', '''    let masked = exchange.integer(QUOTIENT_BYTES, || {
        let (witness, clear) = value.expect("prover quotient");
        let pad = word(witness, start, QUOTIENT_BITS);
        crate::cv::emit_bits(
            crate::cv::Fam::Bits,
            start,
            QUOTIENT_BITS,
            QUOTIENT_BYTES,
            pad,
            u128::from(clear) ^ pad,
            "bitz-quotient",
        )
    })?;''')
sub(f, '''        if sum % u128::from(modulus) != u128::from(target) {
            return None;
        }''', '''        if sum % u128::from(modulus) != u128::from(target) {
            if !crate::cv::forcing() {
                return None;
            }
            crate::cv::bypass();
        }''')
sub(f, '''        Some((w, sum.quotient(target, terms.len() as u64)?))''', '''        let q = match sum.quotient(target, terms.len() as u64) {
            Some(q) => q,
            None if crate::cv::forcing() => {
                crate::cv::bypass();
                0
            }
            None => return None,
        };
        Some((w, q))''')
sub(f, '''        let masked = exchange.integer(bits.div_ceil(8), || {
            folds.as_ref().unwrap()[i % active_columns][i / active_columns]
                ^ word(padded.unwrap(), start, bits)
        })?;''', '''        let masked = exchange.integer(bits.div_ceil(8), || {
            let pad = word(padded.unwrap(), start, bits);
            crate::cv::emit_bits(
                crate::cv::Fam::Bits,
                start,
                bits,
                bits.div_ceil(8),
                pad,
                folds.as_ref().unwrap()[i % active_columns][i / active_columns] ^ pad,
                "bitz-row-fold",
            )
        })?;''')
sub(f, '''        let randomness = beep::random_fields(tail.len() / 2)?;
        for (slot, pad) in tail.as_chunks_mut::<2>().0.iter_mut().zip(randomness) {
            let bytes = pad.to_bytes();
            slot[0] = u64::from_le_bytes(bytes[..8].try_into().unwrap());
            slot[1] = u64::from_le_bytes(bytes[8..].try_into().unwrap());
        }''', '''        let randomness = beep::random_fields(tail.len() / 2)?;
        for (slot, pad) in tail.as_chunks_mut::<2>().0.iter_mut().zip(randomness) {
            let bytes = pad.to_bytes();
            slot[0] = u64::from_le_bytes(bytes[..8].try_into().unwrap());
            slot[1] = u64::from_le_bytes(bytes[8..].try_into().unwrap());
        }
        // cv: inject solved masks (scratch instrumentation)
        {
            let mut set_bits = |witness: &mut Packed, start: usize, nbits: usize, value: u128| {
                for j in 0..nbits {
                    let bit = start + j;
                    let w = &mut witness.words[bit / 64];
                    *w = (*w & !(1u64 << (bit % 64))) | ((((value >> j) & 1) as u64) << (bit % 64));
                }
            };
            let mut n = 0;
            for (start, v) in crate::cv::overrides(crate::cv::Fam::Bits) {
                let value = u128::from_le_bytes(v[..16].try_into().unwrap());
                set_bits(&mut witness, start, v[16] as usize, value);
                n += 1;
            }
            for (i, v) in crate::cv::overrides(crate::cv::Fam::Col) {
                let value = u128::from_le_bytes(v[..16].try_into().unwrap());
                set_bits(&mut witness, self.column_start() + 64 * i, v[16] as usize, value);
                n += 1;
            }
            for (i, v) in crate::cv::overrides(crate::cv::Fam::Round) {
                let value = u128::from_le_bytes(v[..16].try_into().unwrap());
                set_bits(&mut witness, self.round_start() + 128 * i, 128, value);
                n += 1;
            }
            crate::cv::count_injected(n);
            crate::cv::info(format!(
                "bitz layout: rows_log={} columns_log={} active_columns={} first_bit={} folds={} fold_bits={} column_start={} column_bits={} round_start={} rounds={} pallas_start={} pallas_words={} quotient_start={} end_word={}",
                self.shape.log_rows(), self.shape.columns_log, self.active_columns, self.first_bit, self.folds(), self.fold_bits(),
                self.column_start(), self.column_bits, self.round_start(), self.shape.log_bits(), self.pallas_start(), self.pallas.words(), self.quotient_start(), self.end_word()
            ));
        }''')
sub(f, '''        self.pallas.prepare(&mut arithmetic);
        let start = self.pallas_start() / 64;''', '''        {
            let over = crate::cv::overrides(crate::cv::Fam::Pallas);
            crate::cv::count_injected(over.len());
            for (i, v) in over {
                let mut repr = <Fp as PrimeField>::Repr::default();
                repr.as_mut().copy_from_slice(&v);
                arithmetic[i] = Fp::from_repr(repr).unwrap();
            }
        }
        self.pallas.prepare(&mut arithmetic);
        let start = self.pallas_start() / 64;''')

# ---- gkr transcript masks
f='pcs/gkr/transcript_masks.rs'
sub(f, '''        let announced = exchange.field(|| clear() + self.pads.unwrap()[mask])?;''',
 '''        let announced = exchange.field(|| {
            let pad = &self.pads.unwrap()[mask];
            crate::cv::emit_f(pad, F::ONE, clear() + *pad, "masked-field")
        })?;''')
sub(f, '''        let d = exchange.field(|| {
            let pads = self.pads.unwrap();
            pads[a] + tau * pads[a_alt]
        })?;
        let e = exchange.field(|| {
            let pads = self.pads.unwrap();
            pads[b] + pads[b_alt]
        })?;''', '''        let d = exchange.field(|| {
            let pads = self.pads.unwrap();
            crate::cv::emit_f(&pads[a_alt], tau, pads[a] + tau * pads[a_alt], "sacrifice")
        })?;
        let e = exchange.field(|| {
            let pads = self.pads.unwrap();
            crate::cv::emit_f(&pads[b_alt], F::ONE, pads[b] + pads[b_alt], "sacrifice")
        })?;''')

# ---- ring switch
f='pcs/ring_switch/mod.rs'
sub(f, '''    let mask = |i| masks.map_or(F::ZERO, |pads| pads[2 * round + i]);
    let c0 = exchange.field(|| coefficients.unwrap()[0] + mask(0))?;
    let c2 = exchange.field(|| coefficients.unwrap()[1] + mask(1))?;''',
'''    let emit = |i: usize, clear: F| match masks {
        Some(pads) => {
            let pad = &pads[2 * round + i];
            crate::cv::emit_f(pad, F::ONE, clear + *pad, "ring-switch-round")
        }
        None => clear,
    };
    let c0 = exchange.field(|| emit(0, coefficients.unwrap()[0]))?;
    let c2 = exchange.field(|| emit(1, coefficients.unwrap()[1]))?;''')
f='pcs/ring_switch/trace_packing.rs'
sub(f, '''        *value = exchange.field(|| prover.as_ref().unwrap().0[i])?;''',
 '''        *value = exchange.field(|| {
            let (values, seeds, _) = prover.as_ref().unwrap();
            crate::cv::emit_trace(&seeds[i], values[i])
        })?;''')
sub(f, '''        let (_, seeds, blind) = prover.as_ref().unwrap();
        *blind + dot(seeds, &delta)''', '''        let (_, seeds, blind) = prover.as_ref().unwrap();
        crate::cv::emit_f(*blind, F::ONE, **blind + dot(seeds, &delta), "trace-combination")''')
sub(f, '''        (values, seeds, blind[0])''', '''        (values, seeds, &blind[0])''')

# ---- pcs/mod.rs
f='pcs/mod.rs'
sub(f, '''        let mut masks = beep::random_fields(self.committed_words() - self.witness_words - 1)?;
        self.gkr.prepare(&mut masks);''', '''        let mut masks = beep::random_fields(self.committed_words() - self.witness_words - 1)?;
        {
            let over = crate::cv::overrides(crate::cv::Fam::Bin);
            crate::cv::count_injected(over.len());
            for (i, v) in over {
                masks[i] = F::from_bytes(v[..16].try_into().unwrap());
            }
            crate::cv::info(format!(
                "binary masks: witness_words={} gkr_words={} circuit_words={} ring_rounds={} trace_words={} committed_words={}",
                self.witness_words, self.gkr_words(), self.circuit.map_or(0, CircuitMasks::words), self.rounds, ring_switch::MASK_WORDS, self.committed_words()
            ));
        }
        self.gkr.prepare(&mut masks);''')
sub(f, '''        transcript.absorb_slice(&self.context);
        transcript.absorb_slice(&self.root.0);
        self.binding.absorb(&mut transcript);''', '''        transcript.absorb_slice(&self.context);
        if crate::cv::pinned() {
            transcript.absorb_slice(&[0x42; 32]);
            transcript.absorb_slice(&[0x43; 32]);
            transcript.absorb_slice(&[0x44; 32]);
        } else {
            transcript.absorb_slice(&self.root.0);
            self.binding.absorb(&mut transcript);
        }''')
sub(f, '''        let mut reduction = self.exchange(FP64_REDUCTION_DOMAIN, Wire::new());
        let arithmetic = bitz::reduce(''', '''        crate::cv::set_bin_base(committed.binary_masks.as_ptr());
        let mut reduction = self.exchange(FP64_REDUCTION_DOMAIN, Wire::new());
        let arithmetic = bitz::reduce(''')
sub(f, '''        let reduction = reduction.into_bytes();
        let mut opening = self.exchange("Halo2 BitZ ring switch v1", Wire::new());''', '''        let reduction = reduction.into_bytes();
        crate::cv::len("bitz-reduction-stream", reduction.len());
        let mut opening = self.exchange("Halo2 BitZ ring switch v1", Wire::new());''')
sub(f, '''        .ok_or("ring switch failed, as when a binary gate or cell binding does not hold")?;
        let claim = PackedClaim {''', '''        .ok_or("ring switch failed, as when a binary gate or cell binding does not hold")?;
        crate::cv::complete();
        if crate::cv::forcing() {
            return Err("cv: forced pre-opening pass done");
        }
        let claim = PackedClaim {''')
sub(f, '''        let mut opening = opening.into_bytes();
        opening.extend_from_slice(&proof);''', '''        let mut opening = opening.into_bytes();
        crate::cv::len("opening-prefix-stream", opening.len());
        crate::cv::len("beep-proof", proof.len());
        opening.extend_from_slice(&proof);''')
sub(f, '''                let nonce = self.transcript.grind(bits);
                if self.compact_work {''', '''                let nonce = self.transcript.grind(bits);
                crate::cv::nonce("pcs-exchange", if self.compact_work { 2 } else { 8 });
                if self.compact_work {''')

# ---- proof/mod.rs transcript pin
f='proof/mod.rs'
sub(f, '''        transcript.absorb_slice(&root.0);
        transcript.absorb_slice(&self.beep.frame());
        transcript.absorb_slice(b"masked binary reduction v1");
        binding.absorb(&mut transcript);''', '''        if crate::cv::pinned() {
            transcript.absorb_slice(&[0x42; 32]);
            transcript.absorb_slice(&self.beep.frame());
            transcript.absorb_slice(b"masked binary reduction v1");
            transcript.absorb_slice(&[0x43; 32]);
            transcript.absorb_slice(&[0x44; 32]);
        } else {
            transcript.absorb_slice(&root.0);
            transcript.absorb_slice(&self.beep.frame());
            transcript.absorb_slice(b"masked binary reduction v1");
            binding.absorb(&mut transcript);
        }''')
print("patched")

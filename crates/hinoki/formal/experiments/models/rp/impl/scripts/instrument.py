# Scratch-only timing instrumentation (identical in the three builds); not part of the rule diff.
import sys
root=sys.argv[1]+'/crates/hinoki/src/'
def edit(rel,pairs):
    p=root+rel; t=open(p).read()
    for old,new in pairs:
        assert t.count(old)==1,(rel,old,t.count(old)); t=t.replace(old,new)
    open(p,'w').write(t)
edit('proof/prover.rs',[('''    pub(crate) fn prove_with_advice(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        advice: impl Fn(usize) -> Fp,
    ) -> Result<HinokiProof, String> {
''','''    pub(crate) fn prove_with_advice(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        advice: impl Fn(usize) -> Fp,
    ) -> Result<HinokiProof, String> {
        #[cfg(feature = "std")]
        let rp_start = std::time::Instant::now();
        let result = self.prove_with_advice_inner(instance, inputs, advice);
        #[cfg(feature = "std")]
        if std::env::var_os("RP_TIME").is_some() {
            let secs = rp_start.elapsed().as_secs_f64();
            match &result {
                Ok(proof) => eprintln!(
                    "RPTIME prove words={} data={} frame={:02x?} secs={secs:.6} bytes={}",
                    self.beep.packed_words(), self.beep.rp_data_words(), self.beep.frame(), proof.to_bytes().len()
                ),
                Err(error) => eprintln!(
                    "RPTIME prove-error words={} data={} secs={secs:.6} error={error}",
                    self.beep.packed_words(), self.beep.rp_data_words()
                ),
            }
        }
        result
    }

    fn prove_with_advice_inner(
        &self,
        instance: &[&[Fp]],
        inputs: &[bool],
        advice: impl Fn(usize) -> Fp,
    ) -> Result<HinokiProof, String> {
''')])
edit('proof/verifier.rs',[('''    pub fn verify(&self, instance: &[&[Fp]], proof: &HinokiProof) -> bool {
        self.verify_inner(instance, proof).is_some()
    }
''','''    pub fn verify(&self, instance: &[&[Fp]], proof: &HinokiProof) -> bool {
        #[cfg(feature = "std")]
        let rp_start = std::time::Instant::now();
        let ok = self.verify_inner(instance, proof).is_some();
        #[cfg(feature = "std")]
        if std::env::var_os("RP_TIME").is_some() {
            eprintln!(
                "RPTIME verify words={} data={} secs={:.6} ok={ok}",
                self.beep.packed_words(), self.beep.rp_data_words(), rp_start.elapsed().as_secs_f64()
            );
        }
        ok
    }
''')])
edit('pcs/beep/mod.rs',[('''    pub(crate) fn packed_words(&self) -> usize {
        1 << self.packed_log
    }
''','''    pub(crate) fn packed_words(&self) -> usize {
        1 << self.packed_log
    }

    pub(crate) fn rp_data_words(&self) -> usize {
        self.data_words
    }
'''),('''        Policy::new(''','''        Policy::new(''')] if False else [('''    pub(crate) fn packed_words(&self) -> usize {
        1 << self.packed_log
    }
''','''    pub(crate) fn packed_words(&self) -> usize {
        1 << self.packed_log
    }

    #[allow(dead_code)]
    pub(crate) fn rp_data_words(&self) -> usize {
        self.data_words
    }
''')])
edit('proof/keygen.rs',[('''        Policy::new(
            shape.log_packed_len(),
            [first, second],
            profile.query_grinding,
            profile.recursive_k,
            active_words,
            slack_logs,
        )
        .ok_or_else(|| "invalid BEEP parameters".into())
''','''        let policy = Policy::new(
            shape.log_packed_len(),
            [first, second],
            profile.query_grinding,
            profile.recursive_k,
            active_words,
            slack_logs,
        );
        if std::env::var_os("RP_TIME").is_some() {
            eprintln!(
                "RPPOLICY ladder={} recursive_k={} grinding={} log_packed_len={} data={} => {}",
                profile.ladder, profile.recursive_k, profile.query_grinding, shape.log_packed_len(), active_words,
                policy.as_ref().map_or("REFUSED".to_string(), |p| format!("words={} frame={:02x?}", p.packed_words(), p.frame()))
            );
        }
        policy.ok_or_else(|| "invalid BEEP parameters".into())
''')])

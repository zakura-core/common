# adds process CPU seconds (utime+stime of /proc/self/stat, 10 ms ticks) and peak RSS to the RPTIME lines
import sys
root=sys.argv[1]+'/crates/hinoki/src/'
def edit(rel,pairs):
    p=root+rel; t=open(p).read()
    for old,new in pairs:
        assert t.count(old)==1,(rel,old,t.count(old)); t=t.replace(old,new)
    open(p,'w').write(t)
helper='''
/// Scratch instrumentation: (process CPU seconds, peak resident kB).
#[cfg(feature = "std")]
pub(crate) fn rp_usage() -> (f64, u64) {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
    let cpu = stat.rsplit(')').next().map_or(0.0, |rest| {
        let f: Vec<&str> = rest.split_whitespace().collect();
        (f.get(11).and_then(|x| x.parse::<f64>().ok()).unwrap_or(0.0)
            + f.get(12).and_then(|x| x.parse::<f64>().ok()).unwrap_or(0.0))
            / 100.0
    });
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let peak = status
        .lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .and_then(|v| v.split_whitespace().next()?.parse().ok())
        .unwrap_or(0);
    (cpu, peak)
}
'''
p=root+'proof/prover.rs'; t=open(p).read(); t+=helper; open(p,'w').write(t)
edit('proof/prover.rs',[
('''        let rp_start = std::time::Instant::now();
        let result = self.prove_with_advice_inner(instance, inputs, advice);''','''        let rp_start = std::time::Instant::now();
        #[cfg(feature = "std")]
        let rp_cpu = rp_usage().0;
        let result = self.prove_with_advice_inner(instance, inputs, advice);'''),
('''                    "RPTIME prove words={} data={} frame={:02x?} secs={secs:.6} bytes={}",
                    self.beep.packed_words(), self.beep.rp_data_words(), self.beep.frame(), proof.to_bytes().len()''',
'''                    "RPTIME prove words={} data={} frame={:02x?} secs={secs:.6} cpu={:.2} peak_kb={} bytes={}",
                    self.beep.packed_words(), self.beep.rp_data_words(), self.beep.frame(), rp_usage().0 - rp_cpu, rp_usage().1, proof.to_bytes().len()''')])
edit('proof/verifier.rs',[
('''        let rp_start = std::time::Instant::now();
        let ok = self.verify_inner(instance, proof).is_some();''','''        let rp_start = std::time::Instant::now();
        #[cfg(feature = "std")]
        let rp_cpu = super::prover::rp_usage().0;
        let ok = self.verify_inner(instance, proof).is_some();'''),
('''                "RPTIME verify words={} data={} secs={:.6} ok={ok}",
                self.beep.packed_words(), self.beep.rp_data_words(), rp_start.elapsed().as_secs_f64()''',
'''                "RPTIME verify words={} data={} secs={:.6} cpu={:.2} ok={ok}",
                self.beep.packed_words(), self.beep.rp_data_words(), rp_start.elapsed().as_secs_f64(), super::prover::rp_usage().0 - rp_cpu''')])

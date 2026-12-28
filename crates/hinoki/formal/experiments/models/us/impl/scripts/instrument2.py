# Test-only malicious-prover hook: tamper with one value the prover sends and keep proving.
import sys
root=sys.argv[1]
f=root+'/crates/hinoki/src/pcs/beep/mod.rs'
s=open(f).read()
def rep(old,new):
    global s
    assert s.count(old)==1,(old,s.count(old))
    s=s.replace(old,new)
rep('''    pub(crate) fn reject(why: &'static str) {''','''    #[derive(Clone, Copy, Debug)]
    pub(crate) struct Tamper {
        pub label: &'static str,
        pub level: usize,
        pub occurrence: usize,
        pub byte: usize,
        pub xor: u8,
    }
    thread_local! {
        static TAMPER: Cell<Option<Tamper>> = const { Cell::new(None) };
        static SEEN: Cell<usize> = const { Cell::new(0) };
        static HIT: Cell<bool> = const { Cell::new(false) };
    }
    pub(crate) fn set_tamper(tamper: Option<Tamper>) {
        TAMPER.with(|t| t.set(tamper));
        SEEN.with(|s| s.set(0));
        HIT.with(|h| h.set(false));
    }
    pub(crate) fn tamper_hit() -> bool {
        HIT.with(|h| h.get())
    }
    /// Called by the prover on the bytes of each value it is about to send.
    pub(crate) fn tamper(bytes: &mut [u8]) {
        let Some(t) = TAMPER.with(|t| t.get()) else {
            return;
        };
        if LABEL.with(|l| l.get()) != (t.label, t.level) {
            return;
        }
        let seen = SEEN.with(|s| s.replace(s.get() + 1));
        if seen == t.occurrence && !bytes.is_empty() {
            let at = t.byte % bytes.len();
            bytes[at] ^= t.xor;
            HIT.with(|h| h.set(true));
        }
    }
    /// A tampering prover continues past its own failed checks. Never true for a verifier.
    pub(crate) fn keep_going(prover: bool) -> bool {
        prover && TAMPER.with(|t| t.get()).is_some()
    }
    pub(crate) fn reject(why: &'static str) {''')
rep('''    #[inline(always)]
    pub(super) fn mark(_: &'static str, _: usize) {}''','''    #[inline(always)]
    pub(super) fn mark(_: &'static str, _: usize) {}
    #[inline(always)]
    pub(super) fn keep_going(_: bool) -> bool {
        false
    }''')
rep('''                let values = produce();
                assert_eq!(values.len(), count);''','''                let values = produce();
                #[cfg(test)]
                let values = {
                    let mut values = values;
                    trace::tamper(values.as_flattened_mut());
                    values
                };
                assert_eq!(values.len(), count);''')
rep('''            if dot(&weights, &message) != claim {
                return None;
            }''','''            if dot(&weights, &message) != claim && !trace::keep_going(witness.is_some()) {
                return None;
            }''')
rep('''        if !merkle_ok {
            return None;
        }''','''        if !merkle_ok && !trace::keep_going(witness.is_some()) {
            return None;
        }''')
rep('''            return indices
                .iter()
                .zip(folded_queries)
                .all(|(&i, expected)| {
                    dot(&message, &basis.at(log, F::from_bits(i as u128))) == expected
                })
                .then_some(());''','''            let consistent = indices.iter().zip(folded_queries).all(|(&i, expected)| {
                dot(&message, &basis.at(log, F::from_bits(i as u128))) == expected
            });
            return (consistent || trace::keep_going(witness.is_some())).then_some(());''')
# the final dot-product check is a reject point worth naming
open(f,'w').write(s)
print('ok')

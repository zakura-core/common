# Test-only instrumentation of prove_or_verify (cfg(test)); same script for stock and hybrid copies.
import sys,re
root=sys.argv[1]
f=root+'/crates/hinoki/src/pcs/beep/mod.rs'
s=open(f).read()
assert 'mod trace' not in s
def rep(old,new,count=1):
    global s
    assert s.count(old)>=1,old
    if count==1: assert s.count(old)==1,(old,s.count(old))
    s=s.replace(old,new)
trace='''
/// US-IMPL test instrumentation: byte segments the verifier reads, the query
/// positions it derives, and where it rejected. Compiled only in tests.
#[cfg(test)]
pub(crate) mod trace {
    use std::cell::{Cell, RefCell};
    #[derive(Clone, Debug)]
    pub(crate) struct Seg {
        pub label: &'static str,
        pub level: usize,
        pub remaining: usize,
        pub len: usize,
    }
    #[derive(Default, Debug)]
    pub(crate) struct Trace {
        pub segs: Vec<Seg>,
        pub positions: Vec<Vec<usize>>,
        pub merkle_checks: Vec<(usize, usize, bool)>,
        pub reject: Option<&'static str>,
    }
    thread_local! {
        pub(crate) static TRACE: RefCell<Option<Trace>> = const { RefCell::new(None) };
        static LABEL: Cell<(&'static str, usize)> = const { Cell::new(("", 0)) };
    }
    pub(crate) fn start() {
        TRACE.with(|t| *t.borrow_mut() = Some(Trace::default()));
    }
    pub(crate) fn take() -> Trace {
        TRACE.with(|t| t.borrow_mut().take().unwrap())
    }
    pub(crate) fn mark(label: &'static str, level: usize) {
        LABEL.with(|l| l.set((label, level)));
    }
    pub(crate) fn record(remaining: usize, len: usize) {
        let (label, level) = LABEL.with(|l| l.get());
        TRACE.with(|t| {
            if let Some(t) = t.borrow_mut().as_mut() {
                t.segs.push(Seg { label, level, remaining, len });
            }
        });
    }
    pub(crate) fn positions(indices: &[usize]) {
        TRACE.with(|t| {
            if let Some(t) = t.borrow_mut().as_mut() {
                t.positions.push(indices.to_vec());
            }
        });
    }
    pub(crate) fn merkle(level: usize, leaves: usize, ok: bool) {
        TRACE.with(|t| {
            if let Some(t) = t.borrow_mut().as_mut() {
                t.merkle_checks.push((level, leaves, ok));
            }
        });
    }
    pub(crate) fn reject(why: &'static str) {
        TRACE.with(|t| {
            if let Some(t) = t.borrow_mut().as_mut() {
                t.reject.get_or_insert(why);
            }
        });
    }
}
#[cfg(not(test))]
mod trace {
    #[inline(always)]
    pub(super) fn mark(_: &'static str, _: usize) {}
}
#[cfg(test)]
mod us_attack;
'''
rep("mod compact_mask;\n","mod compact_mask;\n"+trace)
# record in the verifier's three read sites
rep('''                let (prefix, rest) = bytes.split_at_checked(count.checked_mul(N)?)?;
                *bytes = rest;''','''                #[cfg(test)]
                trace::record(bytes.len(), count.saturating_mul(N));
                let (prefix, rest) = bytes.split_at_checked(count.checked_mul(N)?)?;
                *bytes = rest;''')
rep('''                let (encoded, rest) =
                    bytes.split_at_checked(count * (width - 1) * size_of::<F>())?;''','''                #[cfg(test)]
                trace::record(bytes.len(), count * (width - 1) * size_of::<F>());
                let (encoded, rest) =
                    bytes.split_at_checked(count * (width - 1) * size_of::<F>())?;''')
rep('''                let (prefix, rest) = bytes.split_at_checked(8)?;
                *bytes = rest;''','''                #[cfg(test)]
                trace::record(bytes.len(), 8);
                let (prefix, rest) = bytes.split_at_checked(8)?;
                *bytes = rest;''')
# labels
rep("    transcript.work(initial.batch_work, Work::Batch)?;","    trace::mark(\"work.batch.init\", 0);\n    transcript.work(initial.batch_work, Work::Batch)?;")
rep("            let deep_evaluations = transcript.fields(","            trace::mark(\"deep\", level);\n            let deep_evaluations = transcript.fields(")
rep("            let polynomial = transcript.fields(","            trace::mark(\"poly\", level);\n            let polynomial = transcript.fields(")
rep("            transcript.work(security.fold_work, Work::Fold)?;","            trace::mark(\"work.fold\", level);\n            transcript.work(security.fold_work, Work::Fold)?;")
rep("            transcript.work(security.batch_work, Work::Batch)?;","            trace::mark(\"work.batch\", level);\n            transcript.work(security.batch_work, Work::Batch)?;")
rep("            let message =\n                transcript.fields(1 << log,","            trace::mark(\"final_message\", level);\n            let message =\n                transcript.fields(1 << log,")
rep("            let new_root =\n","            trace::mark(\"root\", level + 1);\n            let new_root =\n")
rep("            let pin_claims = transcript.fields(","            trace::mark(\"pins\", level + 1);\n            let pin_claims = transcript.fields(")
rep("        transcript.work(policy.query_work, Work::Query)?;\n        let indices = transcript.positions(security.queries, security.positions);",
    "        trace::mark(\"work.query\", level);\n        transcript.work(policy.query_work, Work::Query)?;\n        let indices = transcript.positions(security.queries, security.positions);\n        #[cfg(test)]\n        trace::positions(&indices);\n        trace::mark(\"rows\", level);")
rep("        let hash_count = commitment::sibling_count(&indices, security.positions);","        let hash_count = commitment::sibling_count(&indices, security.positions);\n        trace::mark(\"siblings\", level);")
# salts: stock has one form, hybrid another
if "        let salts = transcript.framed_bytes(indices.len(), || {" in s:
    rep("        let salts = transcript.framed_bytes(indices.len(), || {","        trace::mark(\"salts\", level);\n        let salts = transcript.framed_bytes(indices.len(), || {")
else:
    rep("            let salts = transcript.framed_bytes(indices.len(), || {","            trace::mark(\"salts\", level);\n            let salts = transcript.framed_bytes(indices.len(), || {")
rep('''        if !commitment::verify(root, security.positions, &indices, &leaf_hashes, &siblings) {
            return None;
        }''','''        let merkle_ok =
            commitment::verify(root, security.positions, &indices, &leaf_hashes, &siblings);
        #[cfg(test)]
        {
            trace::merkle(level, security.positions, merkle_ok);
            if !merkle_ok {
                trace::reject("merkle");
            }
        }
        if !merkle_ok {
            return None;
        }''')
rep("        transcript.work(new_security.batch_work, Work::Batch)?;","        trace::mark(\"work.batch.level\", level + 1);\n        transcript.work(new_security.batch_work, Work::Batch)?;")
open(f,'w').write(s)
print('instrumented',f)
# variant shim
s=open(f).read()
hyb = 'salted: bool) -> Option<Oracle>' in s
s+='''
#[cfg(test)]
pub(crate) const US_HYBRID: bool = %s;
#[cfg(test)]
pub(crate) fn us_commit0(params: Code, message: &[F]) -> Option<Oracle> {
    %s
}
''' % (('true','commit(params, message, false)') if hyb else ('false','commit(params, message)'))
open(f,'w').write(s)
c=root+'/crates/hinoki/src/pcs/commitment.rs'
t=open(c).read()
t=t.replace("#[cfg(test)]\nmod tests {\n    use super::*;\n    use crate::binary_field::dot;","#[cfg(test)]\n#[path = \"us_commit_attack.rs\"]\nmod us_attack;\n\n#[cfg(test)]\nmod tests {\n    use super::*;\n    use crate::binary_field::dot;",1)
assert 'us_commit_attack' in t
open(c,'w').write(t)

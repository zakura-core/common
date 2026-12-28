# Apply rule P_80 (private_reserve_rule.diff, by hand) to a SCRATCH copy of crates/hinoki/src.
import sys,re
d=sys.argv[1]
p=d+'/pcs/beep/compact_mask.rs'; t=open(p).read()
a='pub(super) const PAD_WORDS: usize = 2048;'
assert t.count(a)==1
t=t.replace(a,'pub(super) const PAD_WORDS: usize = 3072;\n/// Pads below this index are never selected by the mixer.\npub(super) const RESERVE_WORDS: usize = 1280;')
a='            available.extend((0..PAD_WORDS).filter(|i| i % self.final_lanes != lane));'
assert t.count(a)==1
t=t.replace(a,'            available.extend((RESERVE_WORDS..PAD_WORDS).filter(|i| i % self.final_lanes != lane));')
open(p,'w').write(t)
p=d+'/pcs/beep/mod.rs'; t=open(p).read()
a='''        let hidden_pads_per_lane =
            compact_mask::PAD_WORDS - compact_mask::PAD_WORDS.div_ceil(layout.final_lanes);'''
assert t.count(a)==1
t=t.replace(a,'''        let selectable = compact_mask::PAD_WORDS - compact_mask::RESERVE_WORDS;
        let hidden_pads_per_lane = selectable - selectable.div_ceil(layout.final_lanes);''')
open(p,'w').write(t)

#!/bin/bash
# compact table of a forced-run log
awk -f /tmp/claude-0/s/819529963963/scratchpad/rs/force/compact.awk "$1" | sed 's/rank_pads(V)=/rk=/; s/deficit vs n-k\*=/def=/; s/ of which extra data-free identities=/ ident=/; s/LEAK dim (Lambda mod q)=/LEAK=/; s/rank_pads(V)=rank_M(nc)+13/ /; s/dead words (reserve of Thm CV-rank)/deadw/; s/### seed=//; s/ pads forced into / -> /; s/ lanes each,/ lanes,/; s/ block(s) from/ blk @/'

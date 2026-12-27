/^###/ {hdr=$0}
/forced:/ {f=$0; sub(/^ +forced:/,"",f); sub(/ ; pos=.*/,"",f)}
/^(EXACT|NONGEN)/ { match($0,/rank_pads\(V\)=[0-9]+/); a=substr($0,RSTART,RLENGTH); match($0,/deficit vs n-k\*=[-0-9]+ of which extra data-free identities=[-0-9]+/); b=substr($0,RSTART,RLENGTH); match($0,/LEAK dim \(Lambda mod q\)=[0-9]+/); c=substr($0,RSTART,RLENGTH); match($0,/\(O'\)[^|]*/); d=substr($0,RSTART,RLENGTH); match($0,/CV\(q=[a-z0-9]+\): [A-Za-z]+/); e=substr($0,RSTART,RLENGTH);
  print hdr " ||" f " || " a " | " b " | " c " | " d "| " e; f="" }

# EXH-M: for shell s (points y in [2^s,2^(s+1))), M_s = (X_j(y))_{j<2^s}; the solution tau of
#   sum_y tau_y X_j(y) = delta_{j,j0}  (j<2^s)  must have full support.  Checked for s=1..5, all j0.
from gf import *
for s in range(1,7):
    n=1<<s; pts=list(range(n,2*n))
    ev=[bat(s+1,y) for y in pts]           # ev[y][a], a<2^(s+1)
    # sanity (F4): W_s(y)=1 on shell: X_{n+j}(y)=X_j(y)
    assert all(ev[i][n+j]==ev[i][j] for i in range(n) for j in range(n))
    A=[[ev[i][j] for i in range(n)] for j in range(n)]   # rows j, cols y
    minw=n; zeros=0
    for j0 in range(n):
        tau=solve(A,[1 if j==j0 else 0 for j in range(n)])
        assert tau is not None
        w=sum(1 for t in tau if t); minw=min(minw,w); zeros+=n-w
    print("shell s=%d (points %d..%d): M_s invertible; min column weight of the dual basis = %d of %d; zero entries %d"%(s,n,2*n-1,minw,n,zeros),flush=True)

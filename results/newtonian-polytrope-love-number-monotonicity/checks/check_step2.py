"""Step 2 check: at equal U, Q = n q falls strictly with n (0 < n < 5). Floating point, supporting only.
Integrates dQ/ds, s = 3-U (PROOF.md eq. (2)), and compares Q at the same U for neighbouring n."""
import numpy as np
from scipy.integrate import solve_ivp
def Q_at(n, U):
    s0 = 1e-4                                   # s = 3-U; Q = (5/3)s + (5/63)(5/n-1)s^2 + ...
    Q0 = 5/3*s0 + 5/63*(5/n-1)*s0**2
    f = lambda s, Q: Q*(2-s+Q/n)/((3-s)*(Q-s))
    r = solve_ivp(f, (s0, 3-U.min()), [Q0], t_eval=np.sort(3-U), method="LSODA", rtol=1e-12, atol=1e-14)
    assert r.success, (n, r.message)
    return r.y[0]
U = np.linspace(2.9, 0.1, 57)
ns = [0.3, 0.5, 0.75, 1, 1.25, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 4.9, 4.99]
prev = None; worst = np.inf; bad = 0
for n in ns:
    Q = Q_at(n, U)
    assert (Q > np.sort(3-U)).all()             # Step 1: Q > s
    if prev is not None:
        d = (prev-Q)/prev; worst = min(worst, d.min()); bad += int((d <= 0).sum())
    prev = Q
print("n values", len(ns), "U values", len(U), "violations", bad, "smallest relative drop %.3g" % worst)

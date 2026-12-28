"""Neighbouring ensemble (test proposed by the first review): n=3, coefficients M(k)^a g_k, g iid N(0,1).
Prediction E/m^(N/2) -> 2^-N (2a)^(N/2). usage: a m panels order"""
import sys, math, itertools, time, numpy as np
from kr import lattice, moments
a = float(sys.argv[1]); m, P, o = map(int, sys.argv[2:]); t0 = time.time(); N = 2
k, lm = lattice(3, m); lm = a * lm                      # lm = log M^2  ->  log M^(2a)
Z = 2 * a * math.log(m) + 44 * max(1, a)
e = -Z * np.linspace(0, 1, P + 1) ** 1.3; x, w = np.polynomial.legendre.leggauss(o)
X = np.concatenate([(u + v) / 2 + (u - v) / 2 * x for u, v in zip(e[:-1], e[1:])])
W = np.concatenate([(u - v) / 2 * w for u, v in zip(e[:-1], e[1:])]); s = 0
for i, j in itertools.combinations_with_replacement(range(len(X)), 2):
    C = moments(k, lm, X[[i, j]])[2]
    s += (1 + (i != j)) * W[i] * W[j] * math.sqrt(max(np.linalg.det(C), 0))
E = 3 * s / 4 * math.gamma(1.5) * math.pi ** -1.5
print(f"a={a} m={m} panels={P} order={o} E/m={E/m:.6f} predicted limit={(2*a)/4:.4f} [{time.time()-t0:.1f}s]")

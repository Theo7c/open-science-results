"""Kac-Rice integral for E(n,d), own implementation.
P_z(k) ~ M(k)^2 exp(k.z), k in N^n, |k|=m=d-1, z_n=0, x_i = e^{z_i/2}/sum (frequencies).
E = 2^{-N} Gamma(n/2) pi^{-n/2} int_{R^N} sqrt(det Cov_z) dz, N=n-1.
By S_n symmetry integrate over {z_i<=0} (strategy n most frequent) and multiply by n.
Gauss-Legendre panels on [-Z,0]; unordered nodes with multiplicity."""
import itertools, math, sys, time
import numpy as np
from scipy.special import gammaln

def lattice(n, m):
    """first N=n-1 coordinates, and log M(k)^2"""
    N = n - 1
    g = np.indices((m + 1,) * N).reshape(N, -1)
    k = g[:, g.sum(0) <= m].astype(float)
    last = m - k.sum(0)
    return k, 2 * (gammaln(m + 1) - gammaln(k + 1).sum(0) - gammaln(last + 1))

def moments(k, lm, z):
    a = lm + z @ k
    p = np.exp(a - a.max()); p /= p.sum()
    mu = k @ p
    c = k - mu[:, None]
    return p, mu, (c * p) @ c.T

def E(n, d, panels, order):
    m, N = d - 1, n - 1
    k, lm = lattice(n, m)
    Z = 2 * math.log(m) + 44.0
    # panels: finer near 0, geometric-ish
    edges = -Z * (np.linspace(0, 1, panels + 1) ** 1.3)
    x, w = np.polynomial.legendre.leggauss(order)
    nodes = np.concatenate([(a + b) / 2 + (a - b) / 2 * x for a, b in zip(edges[:-1], edges[1:])])
    wts = np.concatenate([(a - b) / 2 * w for a, b in zip(edges[:-1], edges[1:])])
    tot = 0.0
    for c in itertools.combinations_with_replacement(range(len(nodes)), N):
        mult = math.factorial(N)
        for j in set(c): mult //= math.factorial(c.count(j))
        z = nodes[list(c)]
        if z.sum() < -2 * N * math.log(m) - 90: continue  # integrand <= m^N exp(sum z/2) < e^-45
        _, _, C = moments(k, lm, z)
        tot += mult * np.prod(wts[list(c)]) * math.sqrt(max(np.linalg.det(C), 0))
    return n * tot * 2.0 ** -N * math.gamma(n / 2) * math.pi ** (-n / 2)

if __name__ == "__main__":
    print("numpy", np.__version__, "python", sys.version.split()[0])
    for job in sys.argv[1:]:
        n, d, p, o = map(int, job.split(","))
        t = time.time(); e = E(n, d, p, o); N = n - 1
        print(f"n={n} d={d} panels={p} order={o} E={e:.8f} E/(d-1)^(N/2)={e/(d-1)**(N/2):.6f} "
              f"E/((d-1)/2)^(N/2)={e/((d-1)/2)**(N/2):.6f} [{time.time()-t:.1f}s]", flush=True)

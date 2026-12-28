"""Independent numerical checks of the lemmas in proof.md. usage: checks.py A|B|C|D|F"""
import sys, math, itertools
from fractions import Fraction
import numpy as np
from kr import lattice, moments
rng = np.random.default_rng(20261228)
gl = np.polynomial.legendre.leggauss
def freq(z):
    y = np.append(z, 0.0) / 2; y = np.exp(y - y.max()); return y / y.sum()
def cubeint(n, m, lo, side, o, f):
    k, lm = lattice(n, m); x, w = gl(o); s = 0
    for c in itertools.product(range(o), repeat=n - 1):
        z = lo + side * (x[list(c)] + 1) / 2
        s += np.prod(w[list(c)]) * f(z, *moments(k, lm, z))
    return s * (side / 2) ** (n - 1)

def A():
    worst = 0; wr = 0
    for n in (3, 4, 5):
        for _ in range(100):
            m = int(rng.integers(1, {3: 60, 4: 25, 5: 12}[n])); z = rng.uniform(-9, 9, n - 1)
            k, lm = lattice(n, m); p, mu, C = moments(k, lm, z)
            kk = np.vstack([k, m - k.sum(0)]); w = np.append(z, 0.0)
            lam = np.log(kk ** 2 @ p) - w
            worst = max(worst, np.ptp(lam)); wr = max(wr, (kk @ p / (m * math.sqrt(n) * freq(z))).max())
    print(f"A identity E k_i^2 = lambda w_i: 300 random points, max spread of log(E k_i^2/w_i) = {worst:.2e}")
    print(f"A bound mu_i <= m sqrt(n) x_i: max ratio = {wr:.4f} (must be <=1)")

def B():
    for m in (1, 4, 9):   # total mass of det Cov = m^N/N!
        s = 0; k, lm = lattice(3, m); h = 0.5; g = np.arange(-40, 40.01, h)
        for a in g:
            for b in g:
                if max(a, b, 0) - min(a, b, 0) < 40: s += np.linalg.det(moments(k, lm, np.array([a, b]))[2]) * h * h
        print(f"B n=3 m={m}: int det Cov = {s:.6f}, m^2/2 = {m*m/2}")
    r1 = r2 = 0; cnt = 0
    for n, N, reps, mm in ((3, 2, 40, 60), (4, 3, 15, 15)):
        for _ in range(reps):
            m = int(rng.integers(1, mm)); lo = rng.uniform(-10, 10, N)
            det = lambda z, p, mu, C: max(np.linalg.det(C), 0)
            I1 = cubeint(n, m, lo, 1, 5, lambda *a: math.sqrt(det(*a)))
            I2 = cubeint(n, m, lo, 1, 5, det)
            J = cubeint(n, 1, lo, 1, 5, lambda z, *a: math.sqrt(np.prod(freq(z))))
            zc = lo + .5
            r1 = max(r1, I2 / ((m * math.sqrt(n) * math.e) ** N * n * np.prod(freq(zc))))
            r2 = max(r2, I1 / (math.sqrt(n) * (m * math.sqrt(n) * math.e) ** (N / 2) * J)); cnt += 1
            assert I1 <= math.sqrt(I2) * (1 + 1e-9)
    print(f"B unit cubes ({cnt} random): max vol(mu(Q))/bound = {r1:.4f}, max int sqrt(det)/bound = {r2:.4f} (must be <=1); Cauchy-Schwarz held in all")

def C():
    for n, ms in ((3, (25, 100, 400)), (4, (15, 30, 60, 120)), (5, (8, 16, 32))):
        for _ in range(2):
            z = rng.uniform(-2, 2, n - 1); x = freq(z)[:-1]; S = np.diag(x) - np.outer(x, x); out = []
            for m in ms:
                k, lm = lattice(n, m); c = moments(k, lm, z)[2] / m
                out.append(f"m={m}: {abs(c - S/2).max()/abs(S/2).max():.5f}")
            print(f"C n={n} x={np.round(freq(z),3)} rel err of Cov/m vs Sigma/2:", "  ".join(out))

def dens_exact(n, m, t):
    """sqrt det L in t-coordinates from definition with exact rationals (independent of kr.py)"""
    N = n - 1; K = Fraction(0); Kx = [Fraction(0)] * N; H = [[Fraction(0)] * N for _ in range(N)]
    for k in itertools.product(range(m + 1), repeat=N):
        if sum(k) > m: continue
        M = math.factorial(m) // math.factorial(m - sum(k))
        for j in k: M //= math.factorial(j)
        v = Fraction(M * M)
        for j, tt in zip(k, t): v *= tt ** (2 * j)
        K += v
        for i in range(N):
            Kx[i] += v * k[i] / t[i]
            for j in range(N): H[i][j] += v * k[i] * k[j] / (t[i] * t[j])
    L = [[float(H[i][j] / K - Kx[i] * Kx[j] / K ** 2) for j in range(N)] for i in range(N)]
    return math.gamma(n / 2) * math.pi ** (-n / 2) * math.sqrt(np.linalg.det(np.array(L)))

def D():
    for t, ms in (((Fraction(3, 10),), (10, 40, 160)), ((Fraction(7, 10), Fraction(11, 5)), (5, 10, 20, 40)), ((Fraction(1, 2), Fraction(3, 2), Fraction(4, 5)), (4, 8, 14))):
        n = len(t) + 1; N = n - 1
        lim = math.gamma(n / 2) * math.pi ** (-n / 2) * float(1 + sum(t)) ** (-n / 2) * math.prod(map(float, t)) ** -.5
        res = []
        for m in ms:
            f = dens_exact(n, m, t); k, lm = lattice(n, m); z = 2 * np.log(np.array(t, float))
            f2 = math.gamma(n / 2) * math.pi ** (-n / 2) * math.sqrt(np.linalg.det(moments(k, lm, z)[2])) / math.prod(map(float, t))
            assert abs(f / f2 - 1) < 1e-8
            res.append(f"m={m}: {f/(m/2)**(N/2)/lim:.5f}")
        print(f"D n={n} t={[str(a) for a in t]} f/((m/2)^(N/2) * limit):", "  ".join(res))
    e = Fraction(1, 10 ** 8); print("D n=3 m=7 f near t=0 over Gamma(3/2)pi^(-3/2) m^2 =", dens_exact(3, 7, (e, e)) / (math.gamma(1.5) * math.pi ** -1.5 * 49))

def F():
    n = 3; c = 0.3; x, w = gl(8)
    def nodes(a, b, p):
        e = np.linspace(a, b, p + 1); return np.concatenate([(u+v)/2+(v-u)/2*x for u, v in zip(e[:-1], e[1:])]), np.concatenate([(v-u)/2*w for u, v in zip(e[:-1], e[1:])])
    tgt = 2 / math.pi * math.atan(math.sqrt(c))
    for m in (10, 40, 90):
        k, lm = lattice(n, m); z0 = 2 * math.log(c); tot = [0, 0]
        for part, (a, b) in enumerate(((-45, z0), (z0, 45))):
            X, WX = nodes(a, b, 8); Y, WY = nodes(-45, 45, 14)
            for i, u in enumerate(X):
                for j, v in enumerate(Y):
                    if max(u, v, 0) - min(u, v, 0) > 50: continue
                    tot[part] += WX[i] * WY[j] * math.sqrt(max(np.linalg.det(moments(k, lm, np.array([u, v]))[2]), 0))
        g = math.gamma(1.5) * math.pi ** -1.5 / 4
        print(f"F n=3 m={m}: E={sum(tot)*g:.5f}; share of equilibria with x1/x3<{c}: {tot[0]/sum(tot):.5f}; Dirichlet(1/2) limit {tgt:.5f}")
print("seed 20261228"); globals()[sys.argv[1]]()

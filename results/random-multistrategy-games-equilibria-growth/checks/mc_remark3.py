"""Count positive zeros of the n=3 system directly (Sylvester resultant), no Kac-Rice.
Model A: beta iid N(0,1). Model B: beta^i = alpha^i - alpha^3, alpha iid N(0,1). usage: m samples seed"""
import sys, math, numpy as np
m, S, seed = map(int, sys.argv[1:]); rng = np.random.default_rng(seed)
ks = [(i, j) for i in range(m + 1) for j in range(m + 1 - i)]
M = np.array([math.factorial(m) / math.factorial(i) / math.factorial(j) / math.factorial(m - i - j) for i, j in ks])
def count(beta):                       # beta: (B,2,len(ks))
    B = len(beta); c = np.zeros((B, 2, m + 1, m + 1))      # c[..., i, j] x^i y^j
    for q, (i, j) in enumerate(ks): c[:, :, i, j] = beta[:, :, q] * M[q]
    def syl(x, idx):                   # rows: y^s * P_r, columns y^0..y^(2m-1)
        xp = x[:, None] ** np.arange(m + 1); a = np.einsum('brij,bi->brj', c[idx], xp)
        A = np.zeros((len(idx), 2 * m, 2 * m), a.dtype)
        for r in range(2):
            for s in range(m): A[:, r * m + s, s:s + m + 1] = a[:, r]
        return A
    D = m * m; allb = np.arange(B)
    v = np.stack([np.linalg.det(syl(np.full(B, np.exp(2j * np.pi * h / (D + 1))), allb)) for h in range(D + 1)], 1)
    co = np.fft.fft(v, axis=1).real / (D + 1)       # coefficients x^0..x^D
    comp = np.zeros((B, D, D)); comp[:, np.arange(1, D), np.arange(D - 1)] = 1; comp[:, :, -1] = -co[:, :D] / co[:, D:]
    r = np.linalg.eigvals(comp); b, h = np.nonzero((r.imag == 0) & (r.real > 0)); x = r.real[b, h]
    nv = np.linalg.svd(syl(x, b))[2][:, -1]; pos = nv[:, 0] * nv[:, 1] > 0   # y = nv1/nv0
    return np.bincount(b[pos], minlength=B)
for model in "AB":
    out = []
    for _ in range(S // 10000):
        if model == "A": be = rng.standard_normal((10000, 2, len(ks)))
        else:
            al = rng.standard_normal((10000, 3, len(ks))); be = al[:, :2] - al[:, 2:]
        out.append(count(be))
    o = np.concatenate(out)
    print(f"model {model} n=3 d={m+1} samples={len(o)} seed={seed}: mean={o.mean():.5f} se={o.std()/math.sqrt(len(o)):.5f} dist={np.round(np.bincount(o)/len(o),5)}", flush=True)

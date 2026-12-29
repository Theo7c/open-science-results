# LIFE-DHEQ-20261228: proof

Status: AI-written proof (Claude), checked by AI reviewers only (see PROVENANCE.md). Not peer reviewed. The Theorem and Step 7 are also proved in Lean by a partly different route, as is the exact agreement of models (A) and (B) in Step 8; AI models only compared the statements (see lean/README.md). Novelty and priority are not established. Labels: PROVED, CITED, COMPUTED. Script outputs named log_*.txt are in checks/.

## Setting

n ≥ 2 strategies (fixed), d players, m = d−1 ≥ 1, N = n−1. For k ∈ ℕⁿ with |k| = k₁+…+k_n = m let
M(k) = m!/(k₁!…k_n!). With t_i = x_i/x_n, t_n = 1, internal equilibria are the zeros t ∈ (0,∞)^N of

  P_i(t) = Σ_{|k|=m} β^i_k M(k) t^k,  i = 1..N.  (1)

**Model (A)** (the one in Conjecture 2): all β^i_k independent N(0,1).
**Model (B)** (Remark 3): β^i_k = α^i_k − α^n_k, all payoffs α^1..α^n independent N(a,σ²), σ > 0.

E(n,d) is the expected number of zeros and f_{n,d}(t) its density in t.

## Theorem

For fixed n ≥ 2, in model (A), and equally in model (B):

1. (sharp limit) E(n,d) / ((d−1)/2)^{(n−1)/2} → 1 as d → ∞. The constant 2^{−(n−1)/2} goes beyond what was conjectured.
2. (all d) c_n (d−1)^{(n−1)/2} ≤ E(n,d) ≤ C_n (d−1)^{(n−1)/2} for all d ≥ 2, with c_n > 0 and C_n = √n (e√n)^{(n−1)/2}. This gives the limit of ln E/ln(d−1) in Conjecture 2 (eq. 44) and also the stronger E(n,d) ∼ (d−1)^{(n−1)/2} that the authors "envisage" just after it (eq. 45). Their "∼" (p. 3) means two-sided bounds up to constants.
3. (density) for each fixed t ∈ (0,∞)^N,
   f_{n,d}(t) / ((d−1)/2)^{(n−1)/2} → Γ(n/2) π^{−n/2} (t₁…t_N)^{−1/2} (1+t₁+…+t_N)^{−n/2},
   so f_{n,d}(t) ≍ (d−1)^{(n−1)/2} with constants depending on n and t.
4. (where they are) for every Borel A in the open simplex, E#{equilibria x ∈ A} / ((d−1)/2)^{(n−1)/2} → Dir(½,…,½)(A).

The density form cannot be uniform in t: f_{n,d}(0⁺) = Γ(n/2)π^{−n/2}(d−1)^{n−1} (Step 7).

## Step 0. Kac-Rice formula. CITED + PROVED (change of variables)

Edelman-Kostlan (1995, Thm 7.1), quoted as Lemma 1 of 1505.04676: in model (A)
f(t) = Γ(n/2)π^{−n/2} √det L(t), L_ij = ∂²/∂x_i∂y_j log K(x,y) at x=y=t, K(x,y) = Σ_k M(k)² x^k y^k.

Put z_i = 2 log t_i (i ≤ N), z_n = 0, w_i = e^{z_i}, φ(z) = log Σ_{|k|=m} M(k)² e^{k·z}. Then log K(x,y) = φ(log x + log y), so L_ij(t) = φ_ij(z)/(t_i t_j). φ'' is the covariance matrix Cov_z of (k₁..k_N) under

  P_z(k) = M(k)² e^{k·z} / Σ_l M(l)² e^{l·z}.  (2)

As dt = 2^{−N} (∏_{i≤N} t_i) dz,

  f(t) = Γ(n/2)π^{−n/2} √det Cov_z / ∏_{i≤N} t_i,  E(n,d) = 2^{−N} Γ(n/2) π^{−n/2} ∫_{ℝ^N} √det Cov_z dz.  (3)

The frequencies are x_i = e^{z_i/2} / Σ_{j≤n} e^{z_j/2}. Write D(z) = x₁x₂…x_n.

## Step 1. Exact second-moment identity. PROVED

For all i, j ≤ n: E_z[k_i²]/w_i = E_z[k_j²]/w_j.  (4)

Proof. If k_i ≥ 1 and k' = k − e_i + e_j, then M(k) k_i = M(k') k'_j, and k ↦ k' is a bijection from {k_i ≥ 1} to {k'_j ≥ 1}. Also w^k = w^{k'} w_i/w_j. Hence Σ_k k_i² M(k)² w^k = (w_i/w_j) Σ_{k'} k'_j² M(k')² w^{k'}. ∎

**Consequence.** Σ_i k_i² ≤ m², so E_z[k_i²] ≤ m² w_i/Σ_j w_j. By Jensen, and Σ_j w_j ≥ (Σ_j √w_j)²/n, the means μ_i(z) = E_z[k_i] satisfy

  0 < μ_i(z) ≤ m √n x_i(z),  i = 1..n.  (5)

## Step 2. The mean map. PROVED

μ = ∇φ: ℝ^N → ℝ^N is injective with Jacobian determinant det Cov_z > 0. Indeed Cov_z is positive definite, because the support {k ∈ ℕ^N, |k| ≤ m} contains 0, e₁..e_N (m ≥ 1) and so lies in no hyperplane. So φ is strictly convex and its gradient is injective. By change of variables, for every Borel A ⊂ ℝ^N,

  ∫_A det Cov_z dz = vol μ(A) ≤ m^N/N!,  (6)

the last step because μ(z) lies in {y_i > 0, Σ y_i ≤ m}.

## Step 3. Uniform bound on unit cubes. PROVED

Let Q be a closed unit cube in ℝ^N. For z, z' ∈ Q each x_i(z)/x_i(z') ≤ e: the numerator e^{z_i/2} and the denominator each change by a factor at most e^{1/2}.

Fix z ∈ Q and let j maximise x_i(z), so x_j(z) ≥ 1/n. By (5), every y ∈ μ(Q), completed by y_n = m − Σ_{i≤N} y_i, has 0 < y_i ≤ e m √n x_i(z) for all i ≤ n. Replacing the coordinates (y₁..y_N) by (y_i)_{i≠j} is affine with determinant ±1 (one coordinate is replaced by m minus the sum of all), so

  vol μ(Q) ≤ ∏_{i≠j} e m √n x_i(z) ≤ n (e√n m)^N D(z).

By Cauchy-Schwarz with vol Q = 1 and (6), ∫_Q √det Cov ≤ √(vol μ(Q)) ≤ √n (e√n m)^{N/2} √D(z) for every z ∈ Q. Average over z ∈ Q:

  ∫_Q √det Cov_z dz ≤ C_n m^{N/2} ∫_Q √D(z) dz,  C_n = √n (e√n)^{N/2}.  (7)

So (7) holds for every union of cubes of the grid ℤ^N + [0,1]^N, with C_n independent of m.

## Step 4. The integral of √D. PROVED

On the simplex dx₁…dx_N = D · d(log x₁/x_n)…d(log x_N/x_n) = 2^{−N} D dz, so by the Dirichlet integral

  ∫_{ℝ^N} √D dz = 2^N ∫_simplex D^{−1/2} dx = 2^N Γ(½)ⁿ/Γ(n/2) = 2^N π^{n/2}/Γ(n/2).  (8)

(The Jacobian det(∂x/∂log-ratio) = det(diag x − xxᵀ) = x₁…x_n.)

With (3) and (7): **E(n,d) ≤ C_n (d−1)^{(n−1)/2} for every d ≥ 2.** This is the upper bound in part 2.

## Step 5. Pointwise limit. PROVED (uses the classical local limit theorem and CLT, CITED)

For fixed z, Cov_z/m → ½Σ as m → ∞, with Σ = diag(x₁..x_N) − (x_i x_j)_{i,j≤N}.

Proof. Let b(k) = M(k) x^k be the multinomial(m; x) probabilities, x = x(z). Since w_i = (x_i/x_n)², P_z(k) = b(k)²/Σ_l b(l)². Let Y = ((k_i − m x_i)/√m)_{i≤N} and let g be the N(0,Σ) density; Σ is invertible, as all x_i > 0. The local limit theorem gives sup_k |m^{N/2} b(k) − g(Y(k))| → 0. For a polynomial h of degree ≤ 2,

  m^{N/2} Σ_k b(k)² h(Y) = E_b[g(Y)h(Y)] + o(1)·E_b|h(Y)|.

Y → N(0,Σ) in law under b, gh is bounded and continuous, and E_b|h(Y)| is bounded in m. So the right side tends to ∫ g² h. Dividing the cases h = Y_i, Y_iY_j by the case h = 1 gives E_z[Y_i] → 0 and E_z[Y_iY_j] → ∫y_iy_jg²/∫g² = Σ_ij/2, since g² is proportional to the N(0,Σ/2) density. ∎

Since det Σ = D, √det Cov_z → (m/2)^{N/2} √D(z) in the sense of ratios, for every fixed z.  (9)

**Part 3** follows: insert (9) in (3), with x_i = t_i/(1+Σt) and x_n = 1/(1+Σt), so √D/∏t_i = ∏t_i^{−1/2} (1+Σt)^{−n/2}. For "≍ for all d ≥ 2" note f_{n,d}(t) > 0 for every d ≥ 2 (Step 2) and the limit is positive.

## Step 6. Passing the limit through the integral. PROVED

Let h_m(z) = m^{−N/2} √det Cov_z and h = 2^{−N/2}√D. By (9), h_m → h pointwise.
- *Bounded sets.* For R ∈ ℕ and B = [−R,R]^N, (6) gives ∫_B h_m² ≤ 1/N! for all m. So (h_m) is uniformly integrable on B, and by Vitali's theorem ∫_B |h_m − h| → 0.
- *Outside.* The complement of B is, up to a null set, a union of grid cubes, so by (7) ∫_{Bᶜ} h_m ≤ C_n ∫_{Bᶜ} √D for all m. This tends to 0 as R → ∞ by (8).

Hence h_m → h in L¹(ℝ^N).  (10)

By (3), (8), (10): E(n,d)/m^{N/2} → 2^{−N} Γ(n/2)π^{−n/2} · 2^{−N/2} · 2^N π^{n/2}/Γ(n/2) = 2^{−N/2}. **This is part 1.** The lower bound in part 2 follows: E(n,d)/m^{N/2} is positive for every d ≥ 2 and has a positive limit, so its infimum c_n is positive. Then ln E(n,d)/ln(d−1) → (n−1)/2.

**Part 4.** By (10), the same holds with the integral restricted to any Borel set of z. The limit measure has z-density proportional to √D, that is x-density proportional to D^{−1/2}: Dirichlet(½,…,½).

## Step 7. No uniform density bound. PROVED

As t → 0, K(x,y) = 1 + m² Σ x_iy_i + (terms of degree ≥ 2 in x and in y), so L(0) = m² I and f_{n,d}(0⁺) = Γ(n/2)π^{−n/2} m^N. Hence f_{n,d}(t) ≤ C m^{N/2} cannot hold with C independent of both t and d.

## Step 8. Remark 3: independence is not needed. PROVED

In model (B) the *law of the random zero set* is exactly that of model (A), for every n and d. No limit is needed and no generalisation of Edelman-Kostlan.

Proof. Let α be the n × #{k} matrix (α^i_k), and B the N × n matrix with rows e_i − e_n, so β = Bα. The mean cancels, so take a = 0. BBᵀ = I + 11ᵀ is positive definite. Put S = (BBᵀ)^{−1/2} and γ = σ^{−1}Sβ = σ^{−1}(SB)α. The rows of SB are orthonormal, and each column of α is N(0,σ²I_n), independent over k. So each column of γ is N(0,I_N), independent over k: all γ^i_k are independent N(0,1). Thus γ has the law of model (A). For every t, the vector (Σ_k γ^i_k M(k)t^k)_i equals σ^{−1}S applied to (Σ_k β^i_k M(k)t^k)_i, and S is invertible, so both systems have the same zeros. ∎

So E(n,d), f_{n,d} and the whole distribution of the number of equilibria agree in (A) and (B), and the Theorem holds for (B).

*Scope.* The argument uses that, for each k, (α^1_k..α^n_k) is Gaussian with a covariance Γ that is the same for all k (independent over k) and BΓBᵀ invertible. It says nothing about non-Gaussian payoffs.

*Consequence for the source.* The source says sampled values without independence are "slightly smaller" than theory. Dependence cannot cause that, since the two expectations are equal, and the source's own Table 1 (10⁶ samples) does not show it once theory is given to more digits (COMPUTED, log_baseline.txt):

| d | source, sampled | theory (ours) | reading |
|---|---|---|---|
| 2 | 0.249496 | 0.250000 | about 1 standard error low |
| 3 | 0.569169 | 0.569154 | level |
| 4 | 0.910236 | 0.918885 | low by about 10 standard errors |
| 5 | 1.28898 | 1.28729 | above |

Only d = 4 is clearly low (standard error about 0.0009, from the spread in log_mc.txt). The cause is unknown. Our own direct count at d = 4 with dependent payoffs gives 0.9184 ± 0.0016, in line with theory.

## Credits and overlap

- Conjecture, model and formula (3): Duong and Han (1505.04676); Kac-Rice form: Edelman and Kostlan (1995).
- n = 2 with the same constant: Can, Duong and Pham (2010.14198, Thm 1.2) and work cited there.
- Malajovich and Rojas (math/0212179, Thm 3): for a bounded set U of log-variables, the expected number of real roots is at most a constant times √(vol U · mixed volume). Steps 2-3 use the same mechanism (moment map plus Cauchy-Schwarz). What is added here is (4)-(5), which makes the bound summable over all of ℝ^N, and the exact limit.
- Malajovich (2204.06081, Thm 1.3): exact square-root scaling when the variances are a convolution power. Squared multinomials are not of that form, so it does not apply.
- Armentano and Dedieu (2009): the count √(d₁…d_m)/2^m on the simplex for Bernstein systems whose monomial-type coefficients have *multinomial* variance (elliptic case). The [prior-art record](PRIOR-ART.md) reports that the typeset J. Complexity version agrees with the draft of 10 March 2009. The review 1010.3295 (Thm 2) restates it for "standard" Gaussian coefficients on the Bernstein basis, which is model (A). As printed, that would imply the E-forms (44)-(45), with constant 2^{−(n−1)}. We read this as a misprint because for n=3, d=3 it gives 0.5, against 0.5692 here and in the source's Table 1.
- Mathis (2411.11345, Thm A): for iid Gaussian exponential sums with arbitrary variances, the expected number of solutions is exactly a Riemannian volume of the Newton polytope, via a moment map. This covers model (A) as an identity and is the same structure as (3) with Step 2. We found no large-d limit for squared multinomial variances there.
- Kazarnovskii (2404.07596, 2510.10301, 2601.01458): expected root counts as mixed volumes of ellipsoids, including an asymptotic for Laurent polynomials with expanding ball spectra. We found neither this model nor this limit there; of the first two only the abstracts were read.

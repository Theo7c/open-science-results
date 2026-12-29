# Converses: what zero does and does not imply

Hand proofs written by an AI model; not reviewed by any person; not formally verified. Read PROOF.md first. CITED results used:
the Besicovitch covering and differentiation theorems. Every statement below is limited to the assumptions written next to it.

**Setting.** X in R^a, Y in R^b, any norms on each; Z = (X, Y) with norm max(|x|, |y|). mu = law of Z, nu = P_X x P_Y. **Null spheres** (assumed): for P_X-almost every centre x, every sphere {x' : |x' - x| = r}, r >= 0, has P_X-mass 0, and the same for Y. This is true if X and Y have densities. Only sample points are ever used as centres. With r = 0 it says that P_X and P_Y have no atoms. B(z, r) is the closed ball, equal to B(x, r) x B(y, r). For almost every z its boundary has mass 0 under mu and nu. Z_1..Z_N are iid copies of Z. I1(N, k) and I2(N, k) are the EXPECTATIONS of the estimators (8) and (9). For each centre, two different other points never tie in x-distance, y-distance or joint distance, almost surely.

**Theorem 2.** If X and Y are dependent, there is alpha_0 > 0 such that for almost every alpha in (0, alpha_0), I1(N, k) > 0 and I2(N, k) > 0 for all large N, with k = floor(alpha N).
**Corollary.** If I1(N, k) = 0 for all N >= 2 and 1 <= k <= N-1, then X and Y are independent. The same holds for I2.

## Step 1. A limit at a fixed fraction
For mu-almost every z (in the support, with null spheres) let F_z(r) = mu(B(z, r)), continuous in r. For alpha in (0, 1) let r_alpha(z) = min{r : F_z(r) >= alpha}, so mu(B(z, r_alpha)) = alpha. Define
phi_alpha(z) = log[ mu(B(z, r_alpha)) / nu(B(z, r_alpha)) ] = log alpha - log P_X(B(x, r_alpha)) - log P_Y(B(y, r_alpha)).

**Claim.** For almost every alpha, I1(N, floor(alpha N)) -> E phi_alpha(Z).
For each z, the alpha at which F_z(r) = alpha has more than one solution are countably many. By Fubini, for almost every alpha the solution is unique for mu-almost every z. Fix such an alpha, and condition on Z_1 = z. The k-th neighbour distance eps tends to r_alpha(z) almost surely (law of large numbers for F_z just below and above r_alpha). By Glivenko-Cantelli and continuity, n_x/N -> P_X(B(x, r_alpha)) and n_y/N -> P_Y(B(y, r_alpha)), both >= alpha > 0. Since psi(m) - log m -> 0,
psi(k) + psi(N) - psi(n_x + 1) - psi(n_y + 1) -> phi_alpha(z) almost surely.
Because k-1 <= n_x, n_y <= N-1, this quantity has absolute value at most psi(N) - psi(k), which is bounded for fixed alpha. Dominated convergence gives the claim.

## Step 2. A lower bound that does not depend on alpha
Let G(z) = sup_{r>0} log^+ [ nu(B(z, r)) / mu(B(z, r)) ]. Then phi_alpha >= -G for all alpha.
**Claim.** E G(Z) < infinity.
G is measurable, since, on a set of full measure of z, both masses are continuous in (z, r), and rational r suffice. For lambda > 1 let A be a bounded subset of {z in supp mu : some r has nu(B(z, r)) > lambda mu(B(z, r))}. By the Besicovitch covering theorem (CITED; valid for closed balls of any norm on R^(a+b), constant C depending only on the norm; if the radii are unbounded, one ball covers A), A is covered by C families of disjoint such balls. Hence mu(A) <= sum mu(B) <= (1/lambda) sum nu(B) <= C/lambda. The bound does not depend on A, so exhausting by bounded sets gives mu(G > t) <= C e^(-t), and G is integrable.

## Step 3. Let alpha -> 0
For z in supp mu, r_alpha(z) -> 0 as alpha -> 0: F_z(r) > 0 for every r > 0. By the Besicovitch differentiation theorem (CITED), nu(B(z, r))/mu(B(z, r)) tends for mu-almost every z to a finite limit h(z), the density with respect to mu of the part of nu that is absolutely continuous to mu. Put L = 1/h, with 1/0 = +infinity. Mu-almost surely, L is the density d mu / d nu on the part of mu that is absolutely continuous to nu, and +infinity on the part singular to nu. So phi_alpha -> log L mu-almost surely. By Fatou, using -G,
liminf_{alpha -> 0} E phi_alpha >= E log L(Z) = KL(mu || nu) = I(X, Y), possibly +infinity.
If X and Y are dependent, mu differs from nu and I(X, Y) > 0. So E phi_alpha > 0 for all alpha below some alpha_0. With Step 1 this proves Theorem 2 for I1.

## Step 4. The second estimator
With eps the k-th neighbour distance, eps_x and eps_y (the largest x- and y-distances among the k nearest) are at most eps. The count n_x^(2) = #{j : |x_j - x| <= eps_x} is therefore at most #{j : |x_j - x| <= eps} <= n_x + 1, where n_x is the strict count of (8). The same holds for y. As psi increases, sample by sample
[psi(k) - 1/k + psi(N) - psi(n_x^(2)) - psi(n_y^(2))] >= [psi(k) + psi(N) - psi(n_x + 1) - psi(n_y + 1)] - 1/k.
So I2(N, k) >= I1(N, k) - 1/k, and 1/k -> 0 when k = floor(alpha N). Theorem 2 follows for I2. QED

## Step 5. Fixed k, first estimator
**Theorem 3.** For every fixed k >= 1, liminf_{N -> infinity} I1(N, k) >= I(X, Y).
Condition on Z_1 = z; let eps be the k-th neighbour distance, m = mu(B(z, eps)), p_x = P_X(B(x, eps)), p_y = P_Y(B(y, eps)). All N use one infinite sample Z_1, Z_2, ..., so eps falls to 0 almost surely. F_z is continuous, so m has the Beta(k, N-k) law and E log m = psi(k) - psi(N). Given eps, the k nearest points add at most k to n_x, and each of the other N-1-k points falls within eps of x with probability (p_x - m)/(1 - m) <= p_x. As psi(n+1) <= log(n+1), Jensen gives E[psi(n_x + 1) | eps] <= log(k + 1 + N p_x). Same for y. So
I1(N, k) >= E log[m/(p_x p_y)] + 2(psi(N) - log N) - E c_x - E c_y, with c_x = log(1 + (k+1)/(N p_x)).
- *Main term.* As N grows, eps -> 0 almost surely, and log[m/(p_x p_y)] = log[mu(B)/nu(B)] >= -G. Fatou and Step 3 give liminf >= I(X, Y).
- *Corrections.* p_x >= m and P(N m < s) <= C s^k, so c_x, c_y are uniformly integrable, with bounded means. If I(X, Y) = infinity we are done.
- If I(X, Y) < infinity then mu << nu, so for almost every x the law of Y given X = x is absolutely continuous with respect to P_Y and has no atom. For a ball D with rational centre and radius and y in its interior, B(y, eps) lies in D once eps is small, and mu(B(x, eps) x D)/P_X(B(x, eps)) -> P(Y in D | X = x) for almost every x. Letting D shrink to y gives m/p_x -> 0. N m is bounded away from 0 in probability, so N p_x -> infinity in probability and E c_x -> 0. Same for c_y. QED

## Step 6. Fixed k, second estimator
**Theorem 4.** Let X and Y have densities. For every fixed k >= 1, liminf_{N -> infinity} I2(N, k) >= I(X, Y). No joint density is assumed. Two cases:
- *mu not absolutely continuous with respect to nu* (for example Y = X). Then I(X, Y) = infinity. Theorem 3 gives I1 -> infinity, and I2 >= I1 - 1/k (Step 4), so I2 -> infinity. The argument with D below is not used.
- *mu absolutely continuous with respect to nu.* Then Z has a joint density f, since nu has the density f_X f_Y. The argument below covers I(X, Y) finite or infinite.

In the second case: Sample by sample, (9) minus (8) is -1/k + D, with
D = [psi(n_x + 1) - psi(n_x^(2))] + [psi(n_y + 1) - psi(n_y^(2))] >= 0.
By Theorem 3 and Fatou it is enough that D converges in law to some D* with E D* >= 1/k.
Fix z, a Lebesgue point of f, f_X and f_Y with positive values, and let eps' be the (k+1)-th neighbour distance. (Take N >= k+2.) Given eps', the k nearest points, as an unordered set, are iid from mu restricted to B(z, eps'). Rescaled by eps', their law tends in total variation to k iid uniform points (u_j, v_j) on the product of the unit balls of R^a and R^b, so P(|u_j| <= s) = s^a and P(|v_j| <= s) = s^b, independently. Let S_x = max|u_j|, S_y = max|v_j|, S = max(S_x, S_y): the limits of eps_x/eps', eps_y/eps', eps/eps'.
eps' is of order N^(-1/(a+b)), so the expected marginal counts, of order N eps'^a and N eps'^b, tend to infinity while the joint count stays bounded. Condition on eps' and the k nearest points. In each marginal count those k points contribute at most k and the point at distance eps' at most 1. The other N-k-2 points are independent, and for a threshold t <= eps' each falls within t of x with probability [P_X(B(x, t)) - mu(B(x, t) x B(y, eps'))]/[1 - mu(B(z, eps'))]; so their count is binomial. Same for y. The mass mu(B(z, eps')) has the Beta(k+1, N-k-1) law, so N^(1/(a+b)) eps' is bounded and bounded away from 0 with probability as near 1 as wanted; so are the ratios eps_x/eps', eps_y/eps', eps/eps' away from 0. There all four means (t = eps_x and eps for x, eps_y and eps for y) tend to infinity, binomial concentration applies to the four together, and by the Lebesgue-point property n_x^(2)/n_x - (eps_x/eps)^a -> 0 and n_y^(2)/n_y - (eps_y/eps)^b -> 0 in probability. In the coordinate that carries the k-th neighbour n^(2) = n + 1 exactly, matching S_x = S or S_y = S. Joint convergence in law follows by continuous mapping. Hence D -> D* = a log(S/S_x) + b log(S/S_y).
Since P(S <= s) = s^(k(a+b)), P(S_x <= s) = s^(ka), P(S_y <= s) = s^(kb): (a+b) E log S = a E log S_x = b E log S_y = -1/k. So E D* = -1/k + 1/k + 1/k = 1/k. QED

**Corollary 2.** Fix any k >= 1. If I1(N, k) = 0 for infinitely many N, X and Y are independent. The same for I2 when X and Y have densities.

## What this gives together with PROOF.md
Finite-dimensional normed spaces, iid samples, 1 <= k <= N-1. "Null spheres" is the assumption at the top; "densities" means X and Y each have one, which is stronger and is the paper's main setting. The published wording gives no quantifier over N or k.
"Zero" is meant for one estimator at a time, unless both are named.
| Reading | Answer |
|---|---|
| independent => zero, every (N, k), both estimators | true, null spheres (PROOF.md, Theorem 1; independence and null spheres give its Assumption T) |
| zero at every (N, k) => independent | true, null spheres (Theorem 2) |
| k fixed, zero at every N > k (or infinitely many N) => independent | true: I1 with null spheres (Theorem 3), I2 with densities (Theorem 4) |
| for every single (N, k), zero there => independent | false: k = N-1 (PROOF.md 6a, under Assumption T), densities allowed, both estimators at once. At most individual settings with k < N-1 it is not settled either way |
| zero at one particular (N, k) with k < N-1 => independent | (4, 2): false for each estimator, with a joint density (Remark 5, computer-assisted). (3, 1): false for I2 with a joint density (Remark 5); false for both at once with null spheres (6b); I1 with a density not settled. Otherwise not settled |
| N fixed, zero at every k => independent | N = 2: false (6a). N = 3: false with null spheres (6a and 6b); with densities, false for I2 (k = 2 is always zero), not settled for I1. N >= 4: not settled |

**Remark 5 (idea and laws proposed by an AI reviewer, gpt-6.2-sol; signs by EXACT enumeration in rational arithmetic, computer-assisted).** Two separately written codes agreed; the one included here is exact.py. Take five squares of equal weight, (X, Y) uniform on the chosen square. As long as the squares are narrow enough the mean does not depend on their width. Centres in thousandths:
| Case | Centres | Mean |
|---|---|---|
| (3, 1), I2 | (590,-163), (314,916), (894,591), (1628,776), (664,1764) | -2/125 |
| (4, 2), I1 | (596,364), (420,73), (399,870), (225,462), (108,113) | -11/625 |
| (4, 2), I2 | (642,708), (185,610), (876,546), (456,397), (629,495) | -2/125 |

Any width below 0.005 will do. Code: exact.py, exact.out; simulation agrees (exact-check.py, exact-check.out). An earlier search with other laws, negative.py, gave negative means at (4, 2) too.
Take X uniform on [0, 2] and Y = X + delta U, U uniform on [-1, 1] and independent. For small delta the mean is positive: as delta shrinks it tends to 1/3 for both estimators at (4, 2) and to 1/2 for I2 at (3, 1). In detail: almost surely the X-distances from each centre are all different, so for small enough delta the Y-distances have the same ranks, and the k nearest neighbours are the k nearest in X. The first estimator's two counts at a centre are then k-1 and k in some order, giving psi(N) - psi(k+1); the second estimator's are k and k, giving psi(N) - psi(k) - 1/k. The estimators are bounded for fixed N, so by bounded convergence the means tend to these values, which are the limits stated. Mix the two densities with weight t: the mean is a polynomial in t, so it is 0 for some t strictly between. For small delta some product of one square's x-range and another square's y-range has mass 0 under both laws. Both ranges have positive mass, so no mixture is a product, and X and Y are dependent. Each case has its own t; nothing is claimed about both estimators being 0 for one law.

**Not covered:** general metric spaces, which the paper also mentions; tied data; more than two variables; any rate; the variance.

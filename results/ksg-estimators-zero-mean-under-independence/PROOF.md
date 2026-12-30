# Proofs: independent data give a mean of zero

Hand proofs written by an AI model; not reviewed by any person. This text is not itself formally verified; Theorem 1's mean-zero result and Corollary 2 have a separate Lean proof (lean/README.md). The conjecture and the estimators are
due to Kraskov, Stögbauer and Grassberger. Labels: PROVED, CITED, GAP. Sections 1 to 3 are Theorem 1; section 6 shows where
the converse fails. The converses that do hold are in CONVERSE.md.

## 0. Setting

**Sample.** z_i = (x_i, y_i), i = 1..N, N >= 2, iid. x_i and y_i lie in spaces with distances d_X and d_Y (here: any norms on R^p and R^q; general metric spaces are not claimed). On pairs the distance is max(d_X, d_Y). Let 1 <= k <= N-1 and n = N-1.

**Around one point i.** For j ≠ i put a_j = d_X(x_j, x_i) and b_j = d_Y(y_j, y_i). The distance from z_i to z_j is max(a_j, b_j). Let e be the k-th smallest of these n numbers (the paper's eps(i)/2).

- First estimator: n_x = #{j : a_j < e}, n_y = #{j : b_j < e}.
- Second estimator: let K be the set of the k nearest neighbours, e_x = max of a_j over K, e_y = max of b_j over K. Then m_x = #{j : a_j <= e_x}, m_y = #{j : b_j <= e_y}. This is page 5 and figs. 1b, 1c of the paper: the two maxima may come from one point or from two.

**Averages.** <...> in eqs. (8) and (9) is N^-1 sum_i E[...]. So

- I1 = psi(k) + psi(N) - <psi(n_x+1) + psi(n_y+1)>
- I2 = psi(k) - 1/k + psi(N) - <psi(m_x) + psi(m_y)>

are expected values. Nothing below says that one sample gives zero (section 5 has a sample giving 1/2).

**Notation.** H_m = 1 + 1/2 + ... + 1/m, H_0 = 0, g = Euler's constant. For integers m >= 1, psi(m) = H_{m-1} - g.

**Assumption T (no ties).** With probability 1, for each i, the 2n numbers a_j, b_j (j ≠ i) are all different.

*A joint density on R^p x R^q implies T.* Fix x_i. For a norm, every sphere {x : ||x - x_i|| = r} has volume zero (for r > 0 it is the boundary of a bounded convex set; for r = 0 it is a point).
- a_j = a_l with j ≠ l: given x_i and x_l, x_j must lie on one sphere. Probability 0. Likewise b_j = b_l.
- a_j = b_l with j ≠ l: given z_i and z_l, x_j must lie on one sphere. Probability 0.
- a_j = b_j: for each fixed y_j the allowed x_j form one sphere, so by Fubini the allowed z_j have volume zero. Probability 0.

No smoothness, moment or support condition is needed.

**Null spheres (NS).** For almost every centre, every sphere round it has probability 0, for X and for Y separately.
*Independence and NS give T* (PROVED): each possible tie puts one variable on one sphere (for a_j = b_j, x_j lies on the sphere
of radius b_j, and x_j is independent of y_j). So does any law absolutely continuous with respect to P_X x P_Y, under NS.
For other dependent laws NS alone does not give T: Y = X with a density has a_j = b_j always.

**Finiteness.** Under T, 0 <= n_x, n_y <= n and 1 <= k <= m_x, m_y <= n. All the psi terms are bounded, so every expectation exists.

## 1. Independent data: reduction to a random matching

Let X and Y be independent and T hold. Fix i and condition on z_i. Then (a_j) are n iid numbers, (b_j) are n iid numbers, and the two lists are independent.

Sort each list. Let s(j) be the rank of a_j among the a's and t(j) the rank of b_j among the b's. A tie-free iid list has a uniformly random rank order that is independent of its sorted values. So s and t are uniform permutations, independent of each other and of both sorted lists. Therefore **pi = t∘s^-1, which sends the a-rank of a point to its b-rank, is a uniform permutation of {1..n}, independent of both sorted lists**, and so of the way the two sorted lists interleave.

From here on fix the two sorted lists. Only pi is random. Write A_1 < ... < A_n and B_1 < ... < B_n for the sorted values. The point with a-rank r has distances (A_r, B_pi(r)).

For 0 <= i, j <= n (i is now just an integer) let

- M(i,j) = #{r <= i : pi(r) <= j},
- Q(i,j) = P(M(i,j) <= k-1).

Read the 2n values A, B in increasing order. This is a lattice path from (0,0) to (n,n): an A moves i to i+1, a B moves j to j+1. When the path is at (i,j), exactly M(i,j) points have both distances revealed. Hence e is the value at which M first reaches k.

## 2. First estimator (PROVED, all 1 <= k <= N-1)

**Step 1: a sum along the path.** n_x >= r exactly when A_r < e, that is, when M <= k-1 just after A_r is revealed. Since H_{n_x} is the sum of 1/r over 1 <= r <= n_x, and likewise for y,

  E[H_{n_x} + H_{n_y}] = sum over A-steps arriving at (i,j) of Q(i,j)/i + sum over B-steps arriving at (i,j) of Q(i,j)/j.  (1)

**Step 2: the sum does not depend on the path.** Any path can be changed into any other by swapping neighbouring A, B steps. So it is enough to compare the two ways round one square from (i,j) to (i+1,j+1), 0 <= i, j <= n-1:

- A then B: Q(i+1,j)/(i+1) + Q(i+1,j+1)/(j+1)
- B then A: Q(i,j+1)/(j+1) + Q(i+1,j+1)/(i+1)

They are equal if and only if

  [Q(i,j+1) - Q(i+1,j+1)]/(j+1) = [Q(i+1,j) - Q(i+1,j+1)]/(i+1).  (2)

Since M(i+1,j+1) = M(i,j+1) + 1{pi(i+1) <= j+1}, the left bracket is the probability that pi(i+1) <= j+1 and exactly k-1 of the ranks 1..i are sent into {1..j+1}. The first event has probability (j+1)/n. Given pi(i+1) = l <= j+1, the rest of pi is a uniform bijection between two sets of size n-1, and we need exactly k-1 of i given elements to land in the j-element set {1..j+1} minus l. Call that probability h(i,j); it does not depend on l. So the left bracket is (j+1)h(i,j)/n and the left side of (2) is h(i,j)/n.

Apply the same argument to the inverse of pi, which is also uniform. The right side of (2) is h(j,i)/n. A uniform bijection and its inverse have the same law, so h(j,i) = h(i,j), and (2) holds.

**Step 3: one easy path.** Take all A's first, then all B's.
- A-steps arrive at (i,0), where M = 0 and Q = 1 (as k >= 1). They contribute H_n.
- B-steps arrive at (n,j), where M = j, so Q = 1 for j <= k-1 and 0 for j >= k. They contribute H_{k-1}.

Hence for every pair of sorted lists

  E[H_{n_x} + H_{n_y}] = H_{N-1} + H_{k-1}.  (3)

**Step 4.** psi(n_x+1) = H_{n_x} - g, psi(k) = H_{k-1} - g and psi(N) = H_{N-1} - g, so (3) gives

  psi(k) + psi(N) - E[psi(n_x+1) + psi(n_y+1)] = 0

given z_i and the sorted lists. Average over these and over i: **I1 = 0.** ∎

## 3. Second estimator (PROVED, all 1 <= k <= N-1)

Keep the sorted lists fixed. Suppose e is an A-value, reached by the step from (i,j) to (i+1,j). Then n_x = i and n_y = j. (If e is a B-value, exchange the roles of x and y.)

*x side.* The k-th neighbour has a-value e and every nearer neighbour has a smaller a-value. So e_x = e and m_x = i+1 = n_x + 1. Hence H_{m_x - 1} = H_{n_x}.

*y side.* All k neighbours have b-rank at most j. The event "e is reached by this step" says: pi(i+1) <= j, and exactly k-1 of the ranks 1..i are sent into {1..j}. Composing pi with any permutation of {1..j} (other ranks fixed) preserves both this event and the uniform law of pi. So, given the event, the set S of b-ranks of the k neighbours is a uniform k-element subset of {1..j}. Let L = max S. Then m_y = L. This covers both of the paper's cases: L may belong to the k-th neighbour itself (fig. 1b) or to a nearer one (fig. 1c). For k = 1 only the first is possible, and nothing changes.

*Mean of H_{L-1}.* H_j - H_{L-1} is the sum of 1/r over L <= r <= j, so

  E[H_j - H_{L-1}] = sum_{r=1..j} (1/r) P(L <= r) = sum_{r=k..j} (1/r) C(r,k)/C(j,k) = (1/k) sum_{r=k..j} C(r-1,k-1)/C(j,k) = 1/k,

using C(r,k)/r = C(r-1,k-1)/k and the hockey-stick identity. So E[H_{m_y - 1}] = H_{n_y} - 1/k given the event.

Adding the two sides and averaging over all possible steps, then using (3):

  E[H_{m_x - 1} + H_{m_y - 1}] = E[H_{n_x} + H_{n_y}] - 1/k = H_{N-1} + H_{k-1} - 1/k.

Since psi(m) = H_{m-1} - g, this says E[psi(m_x) + psi(m_y)] = psi(N) + psi(k) - 1/k. **So I2 = 0.** ∎

## 4. What has been proved for independent data

**Theorem 1 (PROVED).** Let X and Y be independent and let T hold (for example X and Y have densities on R^p and R^q, with any norms). Then for every N >= 2 and 1 <= k <= N-1, I1 = I2 = 0. The mean contribution of each single point i is already zero, even given z_i and the two sorted lists of distances from it.

**Corollary 2 (PROVED), shuffled data.** Fix any x_1..x_N and y_1..y_N such that for every i and l the 2(N-1) numbers d_X(x_j, x_i) (j ≠ i) and d_Y(y_m, y_l) (m ≠ l) are all different. Average the one-sample estimate over all N! ways of pairing the x's with the y's. The average is exactly 0, for both estimators and every 1 <= k <= N-1.
*Proof.* Given that x_i is paired with y_l, the other N-1 points are paired by a uniform matching. Sections 2 and 3 use nothing else. ∎

## 5. Hand checks

- **N = 2, k = 1.** One other point. Say a > b. Then n_x = 0, n_y = 1, and psi(1) + psi(2) - psi(1) - psi(2) = 0. Also m_x = m_y = 1, and psi(1) - 1 + psi(2) - 2 psi(1) = 0.
- **N = 3, k = 1.** Formula (3) predicts 3/2 for the first estimator, and section 3 predicts 1/2 for the second. The table gives the values for the two equally likely matchings; the other three orders follow by exchanging A and B.

| Order | H_{n_x} + H_{n_y} | mean | H_{m_x-1} + H_{m_y-1} | mean |
|---|---|---|---|---|
| AABB | 3/2, 3/2 | 3/2 | 0, 1 | 1/2 |
| ABAB | 1, 2 | 3/2 | 0, 1 | 1/2 |
| ABBA | 1, 2 | 3/2 | 0, 1 | 1/2 |

- **N = 3, k = 2.** If the largest distance is an A: n_x = 1, n_y = 2, total 1 + 3/2 = 5/2 = H_2 + H_1. And m_x = m_y = 2, total 2 = 5/2 - 1/2.
- **One sample is not zero.** Take N = 3, k = 1 and the points (0,0), (1,1.1), (3,3.2). From each point the order of distances is A, B, A, B with nearest matched to nearest. Every point has n_x + n_y = 1 and m_x = m_y = 1. Both one-sample estimates equal 1/2.

## 6. The literal "only if"

Read literally at a fixed (N, k), "only if" says: I1 = I2 = 0 forces X and Y to be independent.

### 6a. Degenerate counterexample, k = N-1 (PROVED)

Let k = N-1 and let T hold; no independence is assumed. (A tie restriction matters for the first estimator: for Y = X with a density, I1 = 1/(N-1) at k = N-1. Full T is sufficient; at k = N-1 the first estimator only needs the largest of the 2n numbers to occur once at each centre, and the second is zero even with ties.) All other points are neighbours, so e is the largest of the 2n numbers.
- One count is n-1 = N-2 and the other is n = N-1. So psi(k) + psi(N) - psi(N-1) - psi(N) = 0.
- m_x = m_y = N-1. So psi(N-1) - 1/(N-1) + psi(N) - 2 psi(N-1) = 0, as psi(N) = psi(N-1) + 1/(N-1).

Both estimates are 0 for **every sample satisfying T**. For example, take N = 2, k = 1 and (X, Y) Gaussian with correlation 1/2: I(X,Y) = (1/2) log(4/3) > 0, but I1 = I2 = 0. This case is degenerate: at k = N-1 the estimators ignore the data.

### 6b. Non-degenerate counterexample, N = 3, k = 1, circle-valued variables (PROVED)

**Law.** X and Y take values in the circle R/Z with arc distance |u| = distance from u to the nearest integer, so 0 <= |u| <= 1/2. For 0 < t <= 1 the joint density is

  f(x,y) = 1 + t cos 2pi(x + 2y).

It is non-negative and smooth, both marginals are uniform, and it is not the constant 1. So X and Y are dependent and I(X,Y) > 0. Arc-distance spheres have at most two points, so T holds as in section 0.

**Claim.** At N = 3, k = 1, I1 = I2 = 0 for every such t.

**Contributions.** Use z_0 as centre and z_1, z_2 as the others; by symmetry I1 and I2 are the mean contributions of z_0. Put u_j = x_j - x_0, v_j = y_j - y_0, a_j = |u_j|, b_j = |v_j|. Let s = sgn(a_1 - a_2) sgn(b_1 - b_2). So s = 1 when the same point is nearest in both coordinates, and s = -1 otherwise. Let B be the event that both a's are below both b's, or both b's are below both a's. From the table in section 5 (orders AABB, BBAA are B), the contributions are

- first estimator: F1 = (s/2)(1 - 1_B),
- second estimator: F2 = s/2.

**Expansion in t.** Let G(z) = cos 2pi(x + 2y) and let E0 be the mean over independent uniform points. For F = F1 or F2 the mean under f is E0[F (1 + tG(z_0))(1 + tG(z_1))(1 + tG(z_2))]. F does not change when all three points are moved by the same vector, so each product of G's may be replaced by its average over common translations.

- *t^0*: E0[F] = 0. Theorem 1 is for normed spaces and this calculation uses arc distance, so apply it after the Euclidean embedding P described at the end of 6b: independent uniform points on the two circles in R^2 satisfy NS and T, and P preserves every comparison of distances, hence every count.
- *t^1*: the translation average of G is 0.
- *t^3*: the product of three G's is a sum of waves with frequency (±1±1±1)(1,2), which is never 0. The average is 0.
- *t^2, pair (1,2)*: the average is (1/2) cos 2pi((u_1-u_2) + 2(v_1-v_2)). F depends only on the |u_j|, |v_j|, so we may average over the sign of each u_j and v_j. This leaves (1/2) cos(2pi u_1) cos(2pi u_2) cos(4pi v_1) cos(4pi v_2). Now exchange u_1 and u_2 only. The product and the event B are unchanged, but s changes sign. So the mean is 0.
- *t^2, pairs (0,1) and (0,2)*: these are equal. For (0,1) the average is (1/2) cos 2pi(u_1 + 2v_1), and averaging over signs leaves (1/2) cos(2pi u_1) cos(4pi v_1).

Put alpha_j = 2a_j and beta_j = 2b_j. These are independent and uniform on [0,1]. The mean contribution is therefore exactly

  t^2 E0[F cos(pi alpha_1) cos(2pi beta_1)] = (t^2/2) ∫∫ w(a,b) cos(pi a) cos(2pi b) da db over [0,1]^2,  (4)

with w = w_2 for the second estimator and w = w_2 - w_B for the first, where (from here a, b are in [0,1])

  w_2(a,b) = E[s | alpha_1 = a, beta_1 = b],  w_B(a,b) = E[s 1_B | alpha_1 = a, beta_1 = b].

**Second estimator.** w_2(a,b) = (2a-1)(2b-1). The integral of (2b-1) cos(2pi b) over [0,1] is 0, since b -> 1-b changes the sign of the first factor only. So (4) is 0 and **I2 = 0**.

**First estimator.** Let a < b. Then B can only occur as "both alpha's below both beta's", that is alpha_2 < b and beta_2 > c, where c = max(a, alpha_2) < b. For given alpha_2, integrating sgn(b - beta_2) over beta_2 in (c,1) gives (b-c) - (1-b) = 2b-1-c. Multiply by sgn(a - alpha_2) and integrate over alpha_2 in (0,b):

  w_B = a(2b-1-a) - ∫_a^b (2b-1-c) dc = 4ab - 2a + b - (3/2)(a^2 + b^2).

For a > b exchange a and b. Both cases are given by

  w_B(a,b) = 4ab - (3/2)(a^2 + b^2) + a + b - 3 min(a,b).

(Check: its integral over the square is 1 - 1 + 1 - 1 = 0, as it must be by symmetry.) Integrate each term against cos(pi a) cos(2pi b):
- Terms in a alone or b alone give 0, because each cosine integrates to 0 over [0,1].
- 4ab gives 0, because ∫ b cos(2pi b) db = 0.
- min(a,b): ∫_0^1 min(a,b) cos(2pi b) db = (cos(2pi a) - 1)/(4pi^2), and ∫_0^1 (cos(2pi a) - 1) cos(pi a) da = 0.

So w_B contributes 0, as does w_2, and **I1 = 0**. ∎

**Scope of 6b.** The variables are phases with arc distance, not vectors with a norm. The paper allows "some metrics" (page 2) and mentions x being a phase, points on a torus (page 4), and values "in some metric space" (page 3), but it also says "any norms" (page 2). The result is for N = 3, k = 1 only. Nothing is claimed about this law at other (N, k).

**The same example with ordinary vectors and Euclidean norms (PROVED; pointed out by an AI reviewer).** Send each phase x to P(x) = (cos 2pi x, sin 2pi x) in R^2, and each y to P(y). The Euclidean distance between P(x) and P(x') is 2 sin(pi |x - x'|), where |x - x'| is the arc distance. This is one and the same increasing function of arc distance on [0, 1/2] for both variables, so every comparison (a against a, b against b, a against b) is unchanged. All counts are therefore unchanged, T still holds, and I1 = I2 = 0. The map is one-to-one, so the mutual information is unchanged and positive. So there is a dependent law on R^2 x R^2 with Euclidean norms, at k < N-1, with I1 = I2 = 0. It satisfies null spheres and T. It lives on a product of two circles, so it has no joint density with respect to volume on R^2 x R^2.

## 7. Limits

Not covered: samples that are not iid (for example autocorrelated time series, even when the two series are independent of each other: for N = 3, k = 1 and two independent Gaussian random walks, I2 > 0: from either end point the middle point is nearer with probability p > 1/2 in each coordinate, contributing (2p-1)^2/2 on average, and the middle point contributes 0); tied or rounded data; more than two variables; conditional mutual information or transfer entropy; the spread of the estimates; the validity or power of any test; eqs. (12) and (33) of the paper.

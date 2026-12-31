# SC-07: proof that k2 falls strictly with n on [0,5)

**Theorem (PROVED here, by hand).** For Newtonian polytropes with p = K rho^(1+1/n) when 0 < n < 5, and with the uniform-density sphere at n = 0,
k2(m) > k2(n) whenever 0 <= m < n < 5.
The same holds for k_l for every l >= 2. Here k_l is the apsidal constant; the factor-2 convention for Love numbers does not matter.
The trend itself is classical (tables of Brooker & Olle, MNRAS 115, 101, 1955); only the proof is given here.

## Setting
theta(0)=1, theta'(0)=0, theta''+2theta'/xi = -theta^n, first zero xi_1 (finite for n<5, CITED: classical). For 0<n<5 on (0,xi_1) put
x = xi/xi_1, t = ln x, U = xi theta^n/(-theta') = 3 rho/(mean density inside x), q = -xi theta'/theta > 0, Q = nq.

    dU/dt = U(3-U-Q),   dq/dt = q(U-1+q),   dQ/dt = Q(U-1+Q/n).                     (1)

Centre: U = 3 - n xi^2/5 + O(xi^4), q = xi^2/3 + O(xi^4). Surface (t=0): U -> 0, Q -> infinity. U > 0 inside.

## Step 1. U falls strictly outward, from 3 to 0: Q > 3-U inside
(a) *U + 3q > 3 for n<5.* Let E = U+3q. Near the centre E-3 = (1-n/5) xi^2 + ... > 0. At a first point with E = 3 we would have
E' <= 0, and q < 1 since U > 0. But there U = 3-3q and (1) gives E' = 3q(1-q)(5-n) > 0. Contradiction.
(b) *n >= 3:* U + nq >= U + 3q > 3.
(c) *0 < n < 3:* let F = U+nq. Near the centre F-3 = (2n/15) xi^2 + ... > 0. At a first point with F = 3, dU/dt = 0 and
0 >= F' = nq(U-1+q) = nq(2-(n-1)q). So n > 1 and q >= 2/(n-1). But U > 0 gives q < 3/n, so 2/(n-1) < 3/n, i.e. n > 3. Contradiction.
Hence dU/dt < 0, and U maps (centre, surface) one-to-one onto (3,0).

## Step 2. At equal U, Q falls strictly with n
Let s = 3-U in (0,3) and write Q = Q_n(s), with Q > s by Step 1. From (1)

    dQ/ds = Q (U-1+Q/n) / (U (Q-s)) =: G(s,Q;n),   U = 3-s.                          (2)

Expanding at the centre (theta is analytic in xi^2 near 0 since theta(0)=1), Q_n = (5/3)s + (5/63)(5/n - 1)s^2 + O(s^3).
Take 0 < m < n < 5. (The scalar equation and this quadratic coefficient are already in Kennedy and Bludman, astro-ph/9812191, eqs. (10) and (27), with w = Q, z = 3-U.)
The s^2 coefficient is smaller for n, so Q_n < Q_m for small s > 0. If they first met at s* in (0,3), with
common value Q > s*, then d(Q_n-Q_m)/ds >= 0 there. But G(s*,Q;n) - G(s*,Q;m) = Q^2(1/n-1/m)/(U(Q-s*)) < 0. Contradiction.
So Q_n(s) < Q_m(s) for all s in (0,3).

## Step 3. At fixed x, U falls strictly with n
By (1) and the finite radius, the point where U takes the value u lies at

    -t_n(u) = integral from 0 to u of dU / (U (Q_n - s)),   s = 3-U,

a finite integral. The mass identity gives -xi_1^2 theta'(xi_1) = int_0^{xi_1} xi^2 theta^n dxi > 0. Hence U ~ C_n (1-x)^n with C_n > 0, and
Q ~ n/(1-x), at the surface t = 0. The integrand is therefore O(U^(1/n-1)) at zero and is integrable for each n > 0. By Step 2 it is strictly larger
for n than for m throughout 0 < U < u, so
t_n(u) < t_m(u). Since U_n and U_m fall outward, U_n(x) < U_m(x) for every x in (0,1).
For m = 0, U_0 = 3 on (0,1) and U_n < 3 by Step 1.

## Step 4. From U to k_l
With D = U/3, Radau: x eta' = l(l+1) - eta(eta-1) - 2U(eta+1), eta(0) = l-2, k_l = (l+1-eta(1))/(2(l+eta(1))).
This is Yip and Leung's modified-potential equation (1709.02469, 5.2-5.3) with eta = 1 + r h'/h. The regular Frobenius solution is h ~ r^(l-3), which gives eta(0) = l-2.
eta >= l-2 >= 0: with the solution regular at the centre, y = eta-(l-2) satisfies x y' = -(eta+l-3+2U) y + 2(3-U)(l-1), where
the last term is >= 0; the integrating factor argument below gives y >= 0.
At eta = l+1 the right side of Radau's equation is -2U(l+2) < 0, so l-2 <= eta < l+1 on (0,1). Hence eta exists up to x = 1 with a
limit there, and A and S below are bounded.
Let d = eta_n - eta_m. Subtracting,

    x d' = -A d + S,   A = eta_n+eta_m-1+2U_n,   S = 2(U_m-U_n)(eta_m+1) > 0 on (0,1).

A -> 2l+1 > 0 at x=0, so the integrating factor I(x) = exp(int_{x0}^x A dx'/x'), x0 fixed in (0,1), satisfies I(x) = O(x^c) near the centre for some c > 0 (take A >= c > 0 there), so I d -> 0 at the centre
(d -> 0 there) and the integral of I S dx/x converges. (For y the coefficient also tends to 2l+1.) So d(1) = I(1)^(-1) int_0^1 I S dx/x > 0. The function (l+1-eta)/(2(l+eta)) is strictly decreasing for
eta > -l, so k_l(n) < k_l(m). For m = 0 the interior solution is eta = l-2. The linear
equation for h has bounded coefficients near R, so h and h' match continuously through the density step. The exterior logarithmic derivative used in the apsidal
formula is then R h'/h = l-3, giving k_l(0) = 3/(4(l-1)), so k2(0) = 3/4, the usual value. QED

## Corollaries (same pointwise inequality, 0 <= m < n < 5)
- Enclosed mass fraction mu(x) = exp(-int_x^1 U dx/x) is strictly larger for n at every x in (0,1).
- Central concentration rho_c/mean rho = exp(int_0^1 (3-U) dx/x) rises strictly with n.
- Inertia factor I/(MR^2) = (2/3) int x^2 dmu = (2/3)(1 - 2 int_0^1 x mu dx) falls strictly with n.

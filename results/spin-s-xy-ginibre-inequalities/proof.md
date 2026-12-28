# One-site positivity for every spin, and the spin-S XY Ginibre inequalities

**Status.** Work in progress, AI-written and AI-reviewed; no human has checked it, and no novelty or priority is claimed. This proves inequality (8) of Pearce and Monroe (1979, doi:10.1088/0305-4470/12/7/005), which they conjectured for general spin s on p. L177. Hence ⟨S¹⟩ ≥ 0, ⟨S³⟩ ≥ 0 and the Ginibre-type inequalities ⟨S¹;S¹⟩ ≥ 0 and ⟨S¹;S³⟩ ≤ 0 for truncated correlations hold for the ferromagnetic spin-S quantum XY model at every positive temperature on finite systems, including many-body couplings. The reduction is due to Ginibre, Pearce–Monroe and Benassi–Lees–Ueltschi.

Credit: Pearce-Monroe (1979) reduce the
inequalities to one-site trace positivity and conjecture it for spin s; Ginibre (1970) the doubling;
Benassi-Lees-Ueltschi (BLU, arXiv:1510.03215v3) the spin-1/2 basis and the reduction used in section 4.

## 1. Statement
S in {1/2, 1, 3/2, ...}, n = 2S, V_S the spin-S space. On V_S (x) V_S put
X± = S^1(x)1 ± 1(x)S^1 and Z± = S^3(x)1 ± 1(x)S^3.

**Theorem A [PROVED].** For every finite word w in the four letters X+, X-, Z+, -Z-: Tr w >= 0.
Equivalently (-1)^{number of Z- in w} Tr w >= 0 for words in X±, Z±.

The sign cannot be dropped: at S = 1/2, Tr(sigma-version of X+ Z+ X- Z-) = -16 (`sign_literal.py`,
`sign_literal.txt`). Swapping the two tensor factors sends X-, Z- to minus themselves, so Tr w = 0 unless the
total number of minus letters is even; hence using -X- instead of -Z- gives the same statement.
That is Pearce-Monroe's (8): their factors are sigma^z ± sigma~^z and sigma~^x ± sigma^x, so their
x-difference is -X- (p. L176).

## 2. The representation as a quotient of a polynomial ring
Let P = C[p+, p-, q+, q-], P_n its degree-n part, with, in C^2 (x) C^2 (BLU eq. 3.7),
p± = (|++> ± |-->)/sqrt2, q± = (|-+> ± |+->)/sqrt2.
By BLU Lemma 8 (rechecked by hand) the four letters at spin 1/2 each swap one pair of variables and
kill the other two. Extended to P as derivations they are

  X+ = p+ d/dq+ + q+ d/dp+      X- = p- d/dq- + q- d/dp-
  Z+ = p+ d/dp- + p- d/dp+     -Z- = q+ d/dq- + q- d/dq+          (2.1)

**Lemma 1 [PROVED].** Let Q = p+^2 - p-^2 - q+^2 + q-^2. Then P_n / Q P_{n-2} = V_S (x) V_S, with the
derivations (2.1) acting as the spin-S letters. Hence for every word w
  Tr_{V_S(x)V_S} w = Tr_{P_n} w - Tr_{P_{n-2}} w   (P_{-1} = 0).   (2.2)

Proof. Each operator in (2.1) kills Q: X+ Q = -2 p+q+ + 2 q+p+ = 0, X- Q = 2 p-q- - 2 q-p- = 0,
Z+ Q = -2 p+p- + 2 p-p+ = 0, -Z- Q = 2 q+q- - 2 q-q+ = 0. As they are derivations, multiplication by Q
commutes with them; it is injective, so Q P_{n-2} is an invariant subspace of P_n isomorphic to P_{n-2}, and
the trace on the quotient is the difference (2.2).
Identify the quotient: let phi be the algebra homomorphism P -> C[x1,x2] (x) C[y1,y2] with
|++> -> x1y1, |+-> -> x1y2, |-+> -> x2y1, |--> -> x2y2. It intertwines the derivations extending
s(x)1 and 1(x)s with those acting on the x's and on the y's (check on generators; both sides are derivations
along phi). The degree-n polynomials in x1,x2 are V_{n/2}. So phi maps P_n equivariantly to V_S (x) V_S, and
onto it: a monomial of bidegree (n,n) is a product of n factors x_i y_j. Since p+^2 - p-^2 = 2|++>|--> and
q+^2 - q-^2 = 2|+->|-+>, phi(Q) = 2(x1y1 x2y2 - x1y2 x2y1) = 0. So phi factors through P_n/QP_{n-2}, whose
dimension C(n+3,3) - C(n+1,3) = (n+1)^2 equals dim V_S(x)V_S; the surjection is an isomorphism. QED

## 3. Spectators only help
Use the monomial basis of P. For a monomial m write <m'|w|m> for the coefficient of m' in w m.

**Lemma 2 [PROVED].** For all monomials m, m', every variable z and every word w in the letters (2.1),
<m' z^2| w |m z^2> >= <m'|w|m> >= 0.

Proof. One letter is a d/db + b d/da with a, b different variables. Its two terms send m to different
monomials, so at most one of them contributes to a given matrix entry and no two terms are combined.
A term a d/db sends m to e_b(m) (a m / b), where e_b(m) is the exponent of b. So all
entries are >= 0, and <m'z^2| a d/db |m z^2> = e_b(m z^2) >= e_b(m) when m' = am/b; when m' is not am/b both
are 0. (If e_b(m) = 0 the right side is 0.) Product of letters: expand the left entry over intermediate
monomials. All terms are >= 0; keep only the paths m_0 z^2 -> m_1 z^2 -> ...; each is >= the corresponding
path m_0 -> m_1 -> ... factor by factor. QED

**Proof of Theorem A.** Fix z = p+. The map m -> m z^2 is injective from monomials of degree n-2 to monomials
of degree n, so by Lemma 2
  Tr_{P_n} w >= sum_{deg m = n-2} <m z^2|w|m z^2> >= sum_{deg m = n-2} <m|w|m> = Tr_{P_{n-2}} w,
the first step because the omitted diagonal entries are >= 0. With (2.2), Tr_{V_S(x)V_S} w >= 0. QED

(For n = 1, P_{-1} = 0 and this is BLU's spin-1/2 argument.)

**Mechanism.** Tr w on V_S (x) V_S is a trace of monomial coefficients on degree 2S minus the same trace on
degree 2S-2. Each trace is a sum over closed paths of monomials, a step a d/db having as weight the exponent
of b, so all weights are >= 0. Lift a degree-(2S-2) path to degree 2S by adding two quanta in one fixed mode z.
Each step's weight changes by +0 (b not z) or +2 (b = z), and the lift is injective. So the degree-2S sum
contains a term at least as large for every degree-(2S-2) term, and the difference is >= 0.

## 4. The correlation inequalities
Finite set of sites, spin S_x at site x (may differ between sites). For a multi-index m (m_x >= 0) put
S^i_m = prod_x (S^i_x)^{m_x}. Let H = - sum_m ( J^1_m S^1_m + J^3_m S^3_m ), finitely many J >= 0; beta > 0;
<a;b>_s = Z^{-1} Tr a e^{-s beta H} b e^{-(1-s) beta H}, 0 <= s <= 1.

**Theorem B [PROVED, given Theorem A].** For all multi-indices k, l and s in [0,1]:
  <S^1_k ; S^1_l>_s - <S^1_k><S^1_l> >= 0,     <S^1_k ; S^3_l>_s - <S^1_k><S^3_l> <= 0.
Rotating about axis 1 gives the same with S^2 in place of S^3: the XY model. This covers BLU Theorem 1 for
every spin at every positive temperature on finite systems, with powers of one-site spins allowed. With H as above,
  d<S^1_k>/dJ^i_l = beta * int_0^1 ( <S^1_k ; S^i_l>_s - <S^1_k><S^i_l> ) ds,
which is >= 0 for i = 1 and <= 0 for i = 3.

Proof (BLU section 3, with Theorem A replacing their Lemma 8). With a_± = a(x)1 ± 1(x)a the left sides are
(1/2)<<a_-; b_->>_s in the doubled system with Hamiltonian H_+. Expand both exponentials: a sum with
coefficients >= 0 of traces of products of a_-, b_- and factors (S^i_m)_+. By
(ab)_± = (1/2) a_+ b_± + (1/2) a_- b_∓ each factor (S^i_m)_- (resp. _+) is a combination with coefficients
>= 0 of products of one-site letters of type i containing an odd (resp. even) number of minus letters. The
trace of a product factorises over sites into one-site words, and by Theorem A it has sign
(-1)^{total number of Z-} or is 0. That number is even if a, b are both of type 1, odd if b is of type 3. QED

**Corollary C [PROVED, given Theorem A].** For i in {1,3} and every multi-index k, let a = S^i_k = prod_x (S^i_x)^{k_x}. In the doubled Gibbs state, <a> = (1/2) <<a_+>>. Expand the doubled Gibbs exponential and apply the product identity above to a_+ and each interaction factor (S^j_m)_+. Each expands with nonnegative coefficients into words with an even number of minus letters of its own type, counting repeated factors separately. Each resulting trace therefore has an even total number of Z- letters and is nonnegative by site factorization and Theorem A. Thus <S^i_k> >= 0. Taking the k_x to be the multiplicities in A gives <sigma_A^z> >= 0, which together with Theorem B covers all of Pearce-Monroe's (6).

## 5. Checks (all COMPUTED)
| Check | File | Result |
|---|---|---|
| K1, known answer S = 1/2 | `words_L12.txt` | all 4^L words, L <= 12: no negative trace |
| K1, S = 1, 3/2, 2 | `words_L12.txt` | same, L <= 12, exact integers |
| K2 (2.2), K3 Lemma 2 | `symmat_L8.txt` | all words of length 8, S = 1/2 to 5/2, all z: 0 mismatches, 0 violations |
| K2, K3, pure-Python loops | `sym_L6.txt` | all cyclic classes, L <= 6 (L <= 5 at S = 2): 0, 0 |
| Theorem B from Gibbs states, first powers only | `gibbs.txt` | 6 systems of 1-3 sites, 60 random models each, s = 0, .2, .5: right sign up to 3e-15 rounding |
| Theorem B from Gibbs states, one-site powers 0 to 3 in couplings and observables | `gibbs_powers.txt` | 7 systems of 1-3 sites (some with mixed spins), 40 random models each, same s: right sign up to 5e-16 rounding |

Limits of these checks:
- **Independence.** `symmat.py` and `sym.py` share the polynomial-action code (`act`; `sym_core.py` is a copy of
  the definitions in `sym.py`), so their K2/K3 checks are not fully independent. They differ in the direct
  V_S(x)V_S trace (Kronecker matrices against sums over one-spin traces) and in how words are multiplied out.
  `words.py` and the two Gibbs scripts do not use `act`.
- **Odd lengths.** All odd-length traces vanish. X± flip the parity of e_{p+} + e_{p-} and keep that of
  e_{p+} + e_{q+}; Z± do the reverse. A diagonal entry therefore needs an even number of X-letters and an even
  number of Z-letters. So odd lengths do not test (2.2): both sides are 0.

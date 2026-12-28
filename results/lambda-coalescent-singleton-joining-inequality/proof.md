# Proof: joining a block B is at least |B| times as likely as joining a given singleton

Setting and notation as in arXiv 2611.30994v2, Section 2. Λ finite nonzero measure on [0,1], θ>0, r=θ/2,
h_j=∫(1-x)^jΛ(dx), λ_{n,m}=∫x^{m-2}(1-x)^{n-m}Λ(dx), so λ_{n,2}=h_{n-2}. ρ_n>0 is the total event rate with n lineages.
p_n is the EPPF of Π_n; c denotes any finite (possibly empty) list of positive integers with sum |c|.

Recursion (CITED: Möhle 2006; Dong-Gnedin-Pitman eq. (2.7); Proposition 2.2 "recursion" of the source, proved there):

    ρ_n p_n(n_1..n_k) = r Σ_{j: n_j=1} p_{n-1}(remove part j) + Σ_{m≥2} λ_{n,m} Σ_{j: n_j≥m} C(n_j,m) p_{n-m+1}(n_j → n_j-m+1).   (R)

Only three facts are used: (R); λ_{n,m} ≥ 0; and h_0 ≥ h_1 ≥ h_2 ≥ ... ≥ 0.

"c-moves" below are the terms of (R) in which the event happens in a part belonging to c. For two compositions
(u,c) and (v,c) of the same n these terms have the same coefficients and the same resulting c' on both sides.

Arithmetic identity, for 2 ≤ m ≤ k:   C(k+1,m) - k C(k,m)/(k+1-m) = C(k,m)/(k+1-m) ≥ 0.   (I)
(Since C(k+1,m) = (k+1)C(k,m)/(k+1-m).) For m=2 the right side is k/2.

## Lemma (joining B versus being a new allele). PROVED

For every a ≥ 1 and c, with N = a+1+|c|:

    L_N(a;c) := r p_N(a+1,c) - (a/2) h_{N-1} p_N(a,1,c) ≥ 0.

Proof. Induction on N. The base case N=2 (a=1, c empty) is covered by the case a=1 below, where there are no c-moves.
Let the claim hold for smaller N and multiply L_N by ρ_N, expanding with (R).

*c-moves.* A c-move takes c to c' and N to N' < N. It contributes a nonnegative coefficient (r, or λ_{N,m} times a binomial) times
r p_{N'}(a+1,c') - (a/2)h_{N-1}p_{N'}(a,1,c') ≥ L_{N'}(a;c') ≥ 0, because h_{N-1} ≤ h_{N'-1}.

*Other moves, a=1.* p_N(2,c) gives λ_{N,2}p_{N-1}(1,c); p_N(1,1,c) gives 2r p_{N-1}(1,c) (either singleton mutates).
Contribution: r(h_{N-2} - h_{N-1}) p_{N-1}(1,c) ≥ 0.

*Other moves, a≥2.* Contribution:
r Σ_{m=2}^{a+1} λ_{N,m}C(a+1,m)p(a+2-m,c) - (a/2)h_{N-1}[ r p(a,c) + Σ_{m=2}^{a} λ_{N,m}C(a,m)p(a+1-m,1,c) ].
For 2≤m≤a, the induction hypothesis at N-m+1 (with a+1-m ≥ 1 in place of a) and h_{N-1} ≤ h_{N-m} give
h_{N-1}p(a+1-m,1,c) ≤ h_{N-m}p(a+1-m,1,c) ≤ 2r p(a+2-m,c)/(a+1-m).
So the contribution is at least r times
Σ_{m=2}^{a} λ_{N,m}[C(a+1,m) - aC(a,m)/(a+1-m)]p(a+2-m,c) + λ_{N,a+1}p(1,c) - (a/2)h_{N-1}p(a,c).
By (I) all brackets are ≥ 0 and the m=2 bracket is a/2, with λ_{N,2}=h_{N-2}. Hence the expression before multiplication by r is
≥ (a/2)(h_{N-2} - h_{N-1})p(a,c) ≥ 0.  ∎

## Theorem (answer: yes). PROVED

For every b ≥ 1 and c, with n = b+2+|c|:   D_n(b;c) := p_n(b+1,1,c) - b p_n(b,2,c) ≥ 0.

Proof. b=1 is an identity (both terms equal p_n(2,1,c)). Let b ≥ 2; induct on n (smallest case n=4, b=2, c empty: there are no c-moves, and the induction hypothesis is used only at b=1, where it is an identity). Multiply D_n by ρ_n and expand with (R).

*c-moves* contribute nonnegative coefficients times D_{n'}(b;c') ≥ 0.

*Other moves.* p_n(b+1,1,c) gives r p_{n-1}(b+1,c) + Σ_{m=2}^{b+1} λ_{n,m}C(b+1,m)p(b+2-m,1,c).
b p_n(b,2,c) gives bλ_{n,2}p_{n-1}(b,1,c) + Σ_{m=2}^{b} λ_{n,m} b C(b,m)p(b+1-m,2,c); no mutation, since b ≥ 2.
By induction p(b+1-m,2,c) ≤ p(b+2-m,1,c)/(b+1-m) for 2≤m≤b. With (I), the difference is at least

    r p_{n-1}(b+1,c) + (b/2 - b)λ_{n,2}p_{n-1}(b,1,c) + Σ_{m=3}^{b} λ_{n,m} C(b,m)/(b+1-m) p(b+2-m,1,c) + λ_{n,b+1}p(1,1,c).

The first two terms are r p_{n-1}(b+1,c) - (b/2)h_{n-2}p_{n-1}(b,1,c) = L_{n-1}(b;c) ≥ 0 by the Lemma. The rest are ≥ 0.  ∎

**Translation.** Let π be a partition of [n-1] with P(Π_{n-1}=π)>0, B a block with |B|=b, {j}≠B a singleton block, c the other block sizes.
Then P(n∈B | π) = p_n(b+1,1,c)/p_{n-1}(b,1,c) and P(n∈{j} | π) = p_n(b,2,c)/p_{n-1}(b,1,c). So the theorem is exactly the inequality asked for.

## Equality. PROVED

If |B| ≥ 2 and P(Π_{n-1}=π)>0, equality holds if and only if Λ=c_0δ_0 (Kingman).
- Kingman: equality by the Ewens formula (source, Corollary 2.3).
- Λ=c_0δ_1: p(b,2,c)=0 for b≥2 (the only merger takes all lineages at once, giving one non-singleton block). P(π)>0 forces c to be all ones,
  and then p(b+1,1,c)>0 (all singletons mutate first, then the star merger). Strict.
- Otherwise h_j>0 for all j and h_0>h_1, so λ_{n,2}>0 and all p>0. Lemma, N=2: ρ_2L_2(1;∅)=r(h_0-h_1)>0. Strictness passes to every (a,c):
  if c is nonempty, a c-move with positive coefficient (mutation of a singleton, or a pair merger) leads to a smaller case;
  if c is empty and a≥2, the slack dropped in the m=2 step is at least λ_{N,2} C(a,2) (a/(a-1)) L_{N-1}(a-1;c), a smaller case with positive coefficient. So L_N(a;c)>0 always,
  and ρ_nD_n(b;c) ≥ L_{n-1}(b;c) > 0 for b ≥ 2.

## By-product
The Lemma says: given Π_{N-1}=π, θ P(N∈B | π) ≥ |B| h_{N-1} P(N is a new allele | π), for every block B (including non-singletons), with
equality for Kingman.

## Where the argument uses the singleton
The mutation term r p(b+1,c) of the singleton pays for the deficit -(b/2)λ_{n,2}p(b,1,c). With {j} replaced by a block of size ≥2 there is no such term;
so this proof does not extend to that case, where the source's counterexample 3633/2554 < 3/2 shows the inequality can fail. Absence of the term does not by itself force failure: under Kingman equality still holds. No reason for the failure is claimed.

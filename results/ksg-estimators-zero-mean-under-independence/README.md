# Are the Kraskov–Stögbauer–Grassberger mutual-information estimators exactly zero on average for independent data?

*AI-written, checked by AI reviewers only. No human peer review. Lean proves Theorem 1's mean-zero result, Corollary 2, the counterexamples at k = N-1 and at N = 3, k = 1, and Theorem 2 with its corollary ([record](lean/README.md)). The fixed-k converses (Theorems 3 and 4), Corollary 2 of CONVERSE.md and Remark 5 are paper proofs only. No claim of novelty.*

## Short answer
**Yes (the main result).** Take N independent, identically distributed points (x_i, y_i), with x and y in finite-dimensional
normed spaces, X and Y independent, and no distance ties (true if both have densities). Then both nearest-neighbour estimators
of Kraskov, Stögbauer and Grassberger have mean exactly zero, for every N >= 2 and every 1 <= k <= N-1 (PROOF.md, Theorem 1).
A consequence: the average over all shuffles of fixed marginal samples satisfying the cross-centre no-ties condition in Corollary 2 is exactly zero.

This says nothing about one sample, which can be far from zero, about the spread of the estimates, or about autocorrelated data.

## The published conjecture
A. Kraskov, H. Stögbauer, P. Grassberger, "Estimating mutual information", Phys. Rev. E 69, 066138 (2004), p. 066138-3
(preprint arXiv cond-mat/0305641):

> Conjecture. Equations (8) and (9) are exact for independent X and Y, i.e., I(1)(X,Y)=I(2)(X,Y)=0 if and only if
> I(X,Y)=0. We have no proof for this very surprising result.

I(1) and I(2) are averages over points and over samples, so expected values. **The sentence does not say for which N and k**,
and the two ways of reading its "only if" have different answers. So this work is a scoped answer, not a full resolution.

## The "only if" direction, scoped
"Null spheres": for almost every centre, every sphere round it has probability 0, for X and for Y (true with densities).

| Reading | Answer | Where |
|---|---|---|
| Zero at every (N, k) implies independence, for each estimator | true, with null spheres | CONVERSE.md, Theorem 2 |
| Fixed k, zero for infinitely many N implies independence | true: I(1) with null spheres, I(2) when X and Y have densities (paper only) | Theorems 3, 4 |
| At every single (N, k), zero there implies independence | **false** | PROOF.md 6a, 6b; CONVERSE.md, Remark 5 |

The counterexamples, and what each covers:
- k = N-1: both estimators are zero for every law satisfying [Assumption T](PROOF.md) (no ties, including between an x-distance and a y-distance). Degenerate: they then ignore the data.
- N = 3, k = 1: a dependent law on two circles, both estimators zero at once. It has null spheres and no joint density in R^2 x R^2.
- (N, k) = (4, 2) for each estimator separately, and (3, 1) for I(2): dependent laws with joint densities (computer-assisted, not in Lean).

**Not settled:** most other single settings with k < N-1; one fixed N >= 4 with every k; both estimators zero at once, for one
law with a joint density, at any k < N-1; I(1) at (3, 1) with a density. The table in CONVERSE.md gives the detail.

**Not covered:** tied data; general metric spaces (the paper mentions them); more than two variables; rates; variance.

## Files
- lean/: Lean proof of the mean-zero result, Corollary 2, two counterexamples and Theorem 2 with its corollary.
- PROOF.md: Theorem 1, Corollary 2, hand checks, the two hand counterexamples.
- CONVERSE.md: Theorems 2 to 4 and Remark 5.
- PRIOR-WORK.md: what was searched and read, and what was not.
- REVIEWS.md: who checked what.
- exact.py / exact.out: exact rational computation behind Remark 5. exact-check.py / .out: simulation check.
  negative.py / .out: the earlier search, imported by exact-check.py. Python 3 with NumPy.
  negative.out is `python negative.py 3 1` followed by `python negative.py 4 2`.
- SHA256SUMS: checksums of every other file.

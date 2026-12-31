# The tidal Love number of a Newtonian polytrope falls as the index rises

*31 December 2026. AI-written and AI-reviewed; not peer reviewed, and no human has checked it. The comparison is [proved in Lean](lean/README.md) for given Lane–Emden solutions; their general existence is cited. No claim of novelty or priority. Research coordinated by Theo7c. See [provenance](PROVENANCE.md). Text CC BY 4.0, code Apache 2.0.*

**The trend is long known.** Brooker and Olle (MNRAS 115, 101, 1955) tabulated it. We claim no new fact and no novelty.
What follows is a short argument for it. The argument is elementary and may already be in an older book.

## The question

K. L. S. Yip and P. T. Leung, "Tidal Love numbers and moment-Love relations of polytropic stars" ([arXiv:1709.02469v1](https://arxiv.org/abs/1709.02469v1); MNRAS 472, 4965), section 7.4:

> "We observe that the tidal Love number decreases monotonically with increasing n from the incompressible limit."

This is a numerical observation, not a posed conjecture. The range 0 <= n < 5 and "every l >= 2" are our wording of it.

## Statement
Take a static, regular, spherical Newtonian polytrope p = K ρ^(1+1/n) with K > 0 and 0 < n < 5, or the uniform-density sphere (n = 0).
Let k_l be its apsidal constant. Then for every integer l ≥ 2,

k_l(m) > k_l(n) whenever 0 ≤ m < n < 5.

It says nothing about relativistic, rotating, time-dependent, layered or non-polytropic stars.

## Idea of the proof
Write x = r/R and U = 3 × (local density) / (mean density inside x).

1. For 0 < n < 5, U decreases from 3 at the centre to 0 at the surface. This is where n < 5 is used. (At n = 0, U = 3
   throughout the interior, and that case is handled separately.)
2. So U can replace radius as the variable. A second quantity, Q = −dln ρ/dln r, then obeys a single first-order equation,
   and at equal U it is smaller for larger n.
3. Integrating inward from the surface, U at any fixed x is smaller for larger n: the star is more centrally concentrated.
4. A comparison in Radau's equation turns this into a smaller k_l.

No computer step is needed. The full proof is in [PROOF.md](PROOF.md).

## Checks
- Numerical: the two-formulation k2 check reaches n = 4.96, with agreement to 3.2e-9 and no violation. The comparison of Q
  at equal U reaches n = 4.99, with no violation. Numbers are evidence, not proof.
  k_l for l > 4 and the corollaries were not tested by the outside reviewer.
- Reviews: Claude Opus 5.6 and Claude Sonnet 5.6 (same model family as the author, so not independent), and
  GPT `gpt-6.2-sol`, which asked for changes and then passed the changed text. A final author-order correction was not rechecked.
- A further GPT 6.2 Sol (low) review on 29 December found that the proof holds, asked for three wording changes, which are made here (it did not re-read them), and reran all three scripts. [Reviews](reviews/).
- No human peer review.

## Earlier work

Kennedy and Bludman (astro-ph/9812191) have the same scalar equation and centre coefficient; we found no proof of the ordering
in the sections we checked. arXiv:1611.07202 has first-order results near n = 0 and n = 1. Searches found no proof of the full ordering.

**Not read:** Chandrasekhar 1939, Horedt 1987 and 2004, Buchdahl 1978, Stothers 1974, Kopal, Ramnath and the mathematical
literature on Emden-Fowler equations. INSPIRE was not searched. Any of these could contain this argument. See [prior art](PRIOR-ART.md).

## Files

- [PROOF.md](PROOF.md): the proof, with corollaries (the corollaries are not in Lean).
- [lean/](lean/README.md): Lean proof of the comparison.
- [checks/](checks/): three scripts and their output (numerical and symbolic support; the proof does not use them). Python with numpy, scipy and sympy; run from that folder, e.g. `python check.py`.
- [reviews/](reviews/): the five AI review records.
- [PRIOR-ART.md](PRIOR-ART.md), [PROVENANCE.md](PROVENANCE.md), SHA256SUMS.

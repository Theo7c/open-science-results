# Lean proof: `k_l` falls strictly with the polytropic index

Written proof: [../PROOF.md](../PROOF.md). Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
AI-written; checked by the Lean kernel; not reviewed by a human. No claim of novelty.

## Result

For any two regular Lane–Emden solutions with finite first zeros and indices `0 ≤ m < n < 5`, and every integer
`l ≥ 2`, Lean proves that the regular Radau solutions exist and `k_l(n) < k_l(m)`. General Lane–Emden existence with a finite
first zero is cited (Heinzle and Uggla, [arXiv:astro-ph/0211628](https://arxiv.org/abs/astro-ph/0211628), Theorem 6.2), and the physical
identification of the Radau formula, with the uniform-density surface jump, follows Yip and Leung. GPT 6.2 Sol compared the statements
with the written proof on 31 December 2026 ([record](../PROVENANCE.md)).
No `sorry`, `admit`, `native_decide` or new axiom. `#print axioms` (in `Row7/Axioms.lean`) shows
only `propext`, `Classical.choice`, `Quot.sound`.

## Exact statements

```lean
theorem apsidal_strictly_falls {n m ξn ξm : ℝ} {θn θn' θm θm' ηn ηm : ℝ → ℝ} {l : ℕ}
    (hm0 : 0 ≤ m) (hmn : m < n) (hn5 : n < 5) (hl : 2 ≤ l)
    (Hn : LaneEmden n ξn θn θn') (Hm : LaneEmden m ξm θm θm')
    (Rn : Radau l (W n ξn θn θn') ηn) (Rm : Radau l (W m ξm θm θm') ηm) :
    apsidal l ηn < apsidal l ηm
```

- `apsidal_strictly_falls'`: the same without `Rn`, `Rm`; their existence is part of the conclusion.
- `apsidal_strictAntiOn`: for a family indexed by `n`, `n ↦ k_l(n)` is `StrictAntiOn` on `[0,5)`.
- `surface_value`: `η` has a limit at `x = 1`, lying in `[l-2, l+1]`.

## Definitions and hypotheses

- `LaneEmden n ξ₁ θ θ'` (the one assumed fact, classical existence): `0 < ξ₁`; `θ` continuous on
  `[0,ξ₁]`; on `(0,ξ₁)`, `θ` has derivative `θ'` and `θ'` has derivative `-(θ^n) - 2θ'/ξ`;
  `θ 0 = 1`; `θ' → 0` at `0+`; `θ > 0` on `[0,ξ₁)`; `θ ξ₁ = 0`. `θ^n` is the real power.
- `W n ξ₁ θ θ' x = U(ξ₁x)`, with `U(ξ) = ξ θ^n / (-θ')`.
- `Radau l W η`: on `(0,1)`, `x η' = l(l+1) - η(η-1) - 2W(η+1)`, and `η → l-2` at `0+`.
- `surf η` is the limit of `η` at `1-`; `apsidal l η = (l+1-surf η) / (2(l+surf η))`.

`k_l` here **means** this formula applied to the Radau solution, as in the source. The derivation of
Radau's equation and of the formula from stellar perturbation theory is not formalised. That
includes the source's remark that at `n = 0` the formula stays right across the density jump at the
surface.

## What is not assumed

- Radau's solution: its existence is proved (`Row7/Existence.lean`, contraction argument).
- Analyticity in `ξ²`: not used. The centre expansions are proved from the equation
  (`Row7/Centre.lean`).
- Finiteness of the surface integral in Step 3: not used (see below).

## Are the hypotheses satisfiable? Which `n` are covered?

- `n = 0` (`θ = 1 - ξ²/6`, `ξ₁ = √6`): `laneEmden_zero`.
- `n = 1` (`θ = sin ξ/ξ`, `ξ₁ = π`): `laneEmden_one`.
- `one_below_zero` is a fully unconditional instance: `k_l(1) < k_l(0)` for all `l ≥ 2`.
- `radau_uniform`: at `W = 3`, `η = l-2` is a regular solution and `k_l = 3/(4(l-1))`.
- Every real `n` in `[0,5)` is covered by the theorem. For `n` other than 0 and 1 the existence of a
  Lane–Emden solution with a first zero is **not** proved in Lean; it is the hypothesis (CITED:
  classical).

## Where the Lean argument differs from the written one

No error was found in the result. The integrating-factor sentence of Step 4 was later made precise following review.

- Centre: expansions to the needed order by repeated integration, instead of analyticity.
- Step 3: `ln x_n - ln x_m`, as a function of `s = 3-U`, increases and tends to 0 at the surface.
  This replaces the integral formula and needs no surface asymptotics of `U` or `Q`.
- Step 4: monotonicity arguments with a power weight instead of the integral form of the
  integrating factor.

Not formalised: the source's three corollaries (mass fraction, central concentration, inertia).

## Files

| file | content |
|---|---|
| `Row7/Basic.lean` | Lane–Emden structure, `θ' < 0`, surface slope |
| `Row7/Centre.lean` | centre expansions |
| `Row7/Structure.lean` | `U`, `q`, Step 1 |
| `Row7/Compare.lean` | Steps 2 and 3 |
| `Row7/Radau.lean` | Step 4 |
| `Row7/Main.lean` | the theorem |
| `Row7/Existence.lean`, `Row7/Complete.lean` | existence of Radau's solution |
| `Row7/Examples.lean` | `n = 0`, `n = 1` |

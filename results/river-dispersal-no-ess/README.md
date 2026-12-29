# No uninvadable persistent dispersal rate in long rivers (Speirs–Gurney competition model)

*Work in progress, 29 December 2026. AI-written and AI-reviewed; not peer reviewed, and no human has checked it. Negative answer to the non-vacuous interpretation of a published conjecture for rL/α ≥ 350; not a disproof of the literal conjecture. No claim of novelty or priority (see the priority disclosure in [PROOF.md](PROOF.md), section 8). Research coordinated by Theo7c. See [provenance](PROVENANCE.md). Text CC BY 4.0, code Apache 2.0.*

This is an abstract theorem about a mathematical model of competing populations. It is an original proof. It gives no advice about real rivers, species, management or engineering.

## The published question

King-Yeung Lam, Shuang Liu and Yuan Lou, "Selected topics on reaction-diffusion-advection models from spatial ecology" ([arXiv:2004.07978v2](https://arxiv.org/abs/2004.07978), Sec. 3.2, model (15); journal version Math. Appl. Sci. Eng., model (3.9)), state Conjecture 3 for a competition model in a river of length L with flow speed α, growth rate r, no flux at the upstream end and a lethal downstream end. The authors ask whether some positive resident dispersal rate D*(α) makes its resident-only equilibrium globally stable against each different competitor rate d, conditional on that equilibrium existing.

Read literally, the conjecture is trivially true. For rates outside the persistence interval (d_low, d_high) the resident steady state does not exist, so there is nothing to check. We study the intended reading: some *persistent* rate D* makes the resident-only state globally stable against every d ≠ D*.

## What is claimed

**Original result.** negative answer to the nonvacuous existence-of-optimal-dispersal interpretation of Conjecture 3, for rL/α ≥ 400 (that is: for every r, α, L > 0 with rL/α ≥ 400, no persistent dispersal rate D* makes (0, v_{D*}) globally stable against every d ≠ D*); not a disproof of the literal Conjecture 3. PROVED, conditional on cited standard facts: the persistence interval and uniqueness of the resident (Speirs–Gurney), the principal-eigenvalue variational formula, and the parabolic comparison and maximum principles.

- **Global stability versus non-invasibility.** The conjecture asks for *global stability* of the resident-only state. Non-invasibility (no rare competitor has a positive invasion rate) is a necessary condition for global stability, not the same thing. We prove that, for every viable resident, the necessary condition fails: some rare competitor can invade. This rules out global stability for every viable resident. We do not claim that global stability and non-invasibility are equivalent.
- **What is shown is local invasion only.** For every resident rate D in (d_low, d_high), some rare competitor with a different rate has a positive invasion rate. Global stability therefore fails. We make no claim about what happens after invasion, such as replacement or coexistence.
- **[Candidate extension to rL/α ≥ 350](LENGTH-350.md).** The same conclusion follows with a split at δ = 27. Run `python checks/check350.py` for the endpoint and sine estimates. Claude Opus 5.6 proposed the constants, Astra wrote and checked the extension, and a fresh Claude Opus 5.6 review checked the argument and interval bounds. This is AI review only.
- **Original proof for rL/α ≥ 400.** [PROOF.md](PROOF.md), sections 3–6.
  - For δ = Dr/α² ≤ 30, a slightly faster competitor invades: the selection gradient is positive.
  - For δ ≥ 30, the competitor with rate 1.05α²/r invades at a rate of at least 0.049r.
  - Every viable D is covered.
- **Checks:** the numerical constants are certified by interval arithmetic from exact inputs. Script [checks/check.py](checks/check.py) and output [checks/check.txt](checks/check.txt) (sympy 1.14.0, mpmath 1.3.0; no random seeds, no differential equation solved).

## What is not claimed

- No conclusion for rL/α < 350. The bound is sufficient and may be improvable. Exploratory numerics in the first review suggest an uninvadable rate may exist in short rivers.
- Nothing at the endpoints of the persistence interval.
- Nothing about the literal conjecture, a finite downstream loss, or variable growth.
- No novelty or priority. Four relevant full texts were not read; they are listed in PROOF.md section 8.

## Earlier work

- Speirs and Gurney: the model and its persistence results.
- Lam, Liu and Lou, and earlier Lam, Lou and Lutscher: the conjecture.
- Lou and Zhou (2015): the selection-gradient formula.
- Hao, Lam and Lou: evolutionarily stable strategy theory for finite downstream loss.
- Lou and Lutscher (2014): hostile-boundary analysis.
- Xiang and Fang (2019): the two-patch result.
- Jin and Zhou (2026) and Li, Cheng, Feng and Zhou (2025): patch models.

Details are in PROOF.md section 8.

## Files

- [PROOF.md](PROOF.md): statement, proof, kill tests, limits, credits, priority disclosure.
- [checks/](checks/): certificate script and its raw output.
- [reviews/](reviews/): the three AI review replies, lightly redacted (see each header).
- [PROVENANCE.md](PROVENANCE.md): who did what, with exact models and commits.
- SHA256SUMS: hashes of every other file.

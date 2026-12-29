# Candidate extension to rL/α ≥ 350

This supplement uses the notation, hypotheses and cited inputs of [the paper](PROOF.md). The earlier reviews of the paper do not cover this extension.

For every ℓ = rL/α ≥ 350 and every persistent resident, a distinct mutant has positive invasion rate. Thus no persistent resident satisfies (I), by Lemma 3. This addresses only the non-vacuous interpretation. The argument gives a sufficient length, with no claim of sharpness.

Write δ for the dimensionless resident rate. For δ ≤ 1/2, section 5, A1 gives G > 0. For 1/2 ≤ δ ≤ 27, the paper's bound ℓ₀ < 24.5 still applies. By Lemmas 5–7 it suffices to check (8). A increases, R increases in δ and decreases in ℓ for ℓ ≥ δ. On each of [1/2,5], [5,20], [20,24] and [24,27], the interval check below gives A(left)³ > R(right,350). Hence G > 0 throughout. By Lemma 4, every slightly faster mutant invades.

For δ ≥ 27, repeat the sine test in section 4 with dimensionless mutant rate D = 51/50 and width w = 319/50 < ℓ. The mutant differs from the resident. Since P decreases, the dimensionless invasion rate is at least

    1 − 1/(4D) − (1 + √10)w/54 − Dπ²/w² > 0.015.

Here P(27) = (1 + √10)/27. In original units the rate exceeds 0.015r. At δ = 27 both arguments apply. The stronger margin in the original theorem remains available under its original hypotheses.

Run `python checks/check350.py` with python-flint (tested with 0.9.0). It compares 128-bit Arb enclosures for the four endpoint pairs and the sine bound. These calculations check constants only. The analytic implications and the cited inputs remain separate proof obligations.

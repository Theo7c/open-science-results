# Growth of the expected number of internal equilibria in random multi-strategy games

*28 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. The five claims below are [proved in Lean](lean/README.md), but only AI models, no human, compared the Lean statements with the written theorem. Research coordinated by Theo Coates (Theo7c). See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

M. H. Duong and T. A. Han, *Analysis of the expected density of internal equilibria in random evolutionary multi-player multi-strategy games*, [arXiv:1505.04676v3](https://arxiv.org/abs/1505.04676), Section 4.1, pp. 19-20 (J. Math. Biol. 73, 1727-1760 (2016)). In a d-player game with n strategies and independent standard Gaussian payoff differences, let E(n,d) be the expected number of internal equilibria and f_{n,d} its density. Conjecture 2 (eq. 44): "f_{n,d} ∼ (d−1)^{(n−1)/2} and lim ln E(n,d)/ln(d−1) = (n−1)/2". Directly after it (eq. 45) the authors "envisage that even a stronger statement holds E(n,d) ∼ (d−1)^{(n−1)/2}". Their "∼" means two-sided bounds up to constants. Their Remark 3 asks whether the independence assumption can be removed.

## What is claimed

The number of strategies n ≥ 2 is fixed and the number of players d grows. For each such n:

1. E(n,d) / ((d−1)/2)^{(n−1)/2} → 1 as d → ∞. The sharp constant 2^{−(n−1)/2} goes beyond what was conjectured.
2. c_n (d−1)^{(n−1)/2} ≤ E(n,d) ≤ √n (e√n)^{(n−1)/2} (d−1)^{(n−1)/2} for all d ≥ 2, with some c_n > 0 (not explicit), which gives eq. 44 for E and the stronger eq. 45.
3. The density form holds at each fixed point t ∈ (0,∞)^{n−1}, with an explicit limit. No constant C independent of t and d bounds f_{n,d}(t) above by C (d−1)^{(n−1)/2} throughout the positive orthant for all d ≥ 2.
4. The rescaled expected distribution of equilibria on the simplex tends to Dirichlet(½,…,½).
5. Remark 3: for independent Gaussian payoff entries indexed by focal strategy and opponent composition, with a common mean and strictly positive variance, both models give the same distribution for the number of equilibria in every Borel set, for every n ≥ 2 and d ≥ 2. Every nonnegative functional of the equilibrium set that is almost-everywhere measurable in model (A) has the same expectation in both models. For n ≥ 3, payoff differences for different focal strategies at the same composition are dependent because they share a baseline payoff.

## What is not claimed

An explicit c_n, a rate of convergence, n growing with d, non-Gaussian payoffs, and variance or limit laws for the number of equilibria. The written proof cites, without proving, the Edelman-Kostlan form of the Kac-Rice formula and the classical local limit theorem and central limit theorem for the multinomial distribution. The Lean proof assumes none of these.

## Files

- [proof.md](proof.md): the proof, step by step, with labels and credits.
- [lean/](lean/README.md): the Lean proof, which theorem covers which claim, what it leaves out, and how to build it.
- `checks/`: numerical checks, independent of the proof. `kr.py` computes E(n,d) by quadrature of the Kac-Rice integral; `checks.py A|B|C|D|F` tests the lemmas; `mc_remark3.py` counts roots directly for independent and dependent payoffs; `neighbour.py` tests the explanation of the constant on a neighbouring ensemble. Outputs are the `log_*.txt` files (Python 3.12.5, NumPy 2.3.5; seeds in the scripts). They reproduce the theoretical values in the source's Table 1 (n = 3, d = 2..5) and give E(3,401)/400 = 0.4737, rising towards the limit 0.5.

## Run the checks again

Needs Python 3 with NumPy and SciPy. From the `checks` folder:

```
python checks.py A          # also B, C, D, F
python kr.py 3,3,8,8        # n, d, panels, order
python neighbour.py 0.5 50 6 6
python mc_remark3.py 2 400000 1
```

Compare the numbers with the matching `log_*.txt` file.

## Background and credit

Duong and Han (conjecture, model, Kac-Rice reduction); Edelman and Kostlan (Kac-Rice form); Can, Duong and Pham (the case n = 2 with the same constant, arXiv:2010.14198); Malajovich and Rojas (the moment-map plus Cauchy-Schwarz bound used in Steps 2-3); Mathis (arXiv:2411.11345, exact volume formula of the same structure). Full credits are at the end of proof.md.

## Licence

To the extent the contributors hold licensable rights, the text here is licensed under CC BY 4.0 and the code under the Apache License 2.0. Third-party papers, quotations and citations are not relicensed; the short quotations from the source are given for citation only. The work is in progress and has not been peer reviewed by humans. No novelty or priority is claimed, and the licences do not restrict the scientific ideas as such.

# Prior art

28 December 2026. A bounded search, not a novelty finding. Repeated and extended on the same day before release (see "Fresh check"). "Nothing found" does not mean "new".

**Outcome.** No earlier proof found in the sources listed. Most citing papers were seen by title only.

| Source | What it has |
|---|---|
| [arXiv:1505.04676](https://arxiv.org/abs/1505.04676) v3 and the accepted manuscript of the journal version | the conjecture, unchanged in both |
| Duong et al., arXiv [1408.3850](https://arxiv.org/abs/1408.3850), [1708.01672](https://arxiv.org/abs/1708.01672), [1711.03848](https://arxiv.org/abs/1711.03848), [1904.09805](https://arxiv.org/abs/1904.09805), [2304.13831](https://arxiv.org/abs/2304.13831), [2611.23223](https://arxiv.org/abs/2611.23223) | no n > 2 asymptotics for this model; 2304.13831 Remark 2.2 still calls the dependent case open |
| [arXiv:2010.14198](https://arxiv.org/abs/2010.14198), Can, Duong and Pham | the case n = 2, with the same constant |
| [math/0212179](https://arxiv.org/abs/math/0212179), Malajovich and Rojas, Thm 3 | a bound on bounded sets of log-variables by the same mechanism; not summable over all of space, no limit |
| [arXiv:2204.06081](https://arxiv.org/abs/2204.06081), Malajovich, Thms 1.3, 1.6 | exact square-root scaling only for convolution-power variances; squared multinomials are not of that form |
| Armentano and Dedieu, J. Complexity 25 (2009), [doi:10.1016/j.jco.2009.03.001](https://doi.org/10.1016/j.jco.2009.03.001) | typeset journal version read in full (4 pages). Its systems are Σ_α a_α x^α (1−x_1−…−x_n)^{d_i−|α|} with the a_α independent centred Gaussians of variance equal to the multinomial coefficient (not its square), the orthogonally invariant (Kostlan/Weyl) model. Theorem 1(3) gives √(d_1…d_n)/2^n roots on the simplex. In this problem's notation that is (d−1)^{(n−1)/2}/2^{n−1}, the elliptic count, which our neighbouring-ensemble check reproduces exactly (case a = ½: 0.25 at every d for n = 3). This problem's coefficients have variance equal to the squared multinomial coefficient, and its limit constant is 2^{−(n−1)/2}, larger. A different model; not an earlier answer. Same content as the author draft of 10 March 2009 |
| [arXiv:1010.3295](https://arxiv.org/abs/1010.3295), Armentano, Thm 2 | restates the above for standard Gaussian coefficients in the Bernstein basis, which is this model. As printed it gives 0.5 for n = 3, d = 3; the true value is 0.5692 (source Table 1, our quadrature, direct root counting). We read it as a misprint, not an earlier answer. The final reviewer confirmed the numbers |
| [arXiv:2411.11345](https://arxiv.org/abs/2411.11345), Mathis, Thm A | an exact volume formula covering this model as an identity; no large-d limit for squared multinomial variances found |
| Kazarnovskii, arXiv [2404.07596](https://arxiv.org/abs/2404.07596), [2510.10301](https://arxiv.org/abs/2510.10301), [2601.01458](https://arxiv.org/abs/2601.01458) | mixed volumes of ellipsoids; not this model or limit (first two by abstract) |
| [Zenodo 25023946](https://doi.org/10.5281/zenodo.25023946) and its other versions (25023327, 25023328); GitHub repository Toolbloxindex/solved-problems | the two-strategy Conjecture 1 only |
| Duong and Han, Proc. R. Soc. A 481 (2025), [doi:10.1098/rspa.2024.0911](https://doi.org/10.1098/rspa.2024.0911) (journal version of 2304.13831) | read (open repository copy). Asymmetric games only, plus a lower bound for two-strategy symmetric games; calls the general dependent case for n > 2 "a challenging open problem" |
| Duong and Han, EPL (2025), [doi:10.1209/0295-5075/ada0d8](https://doi.org/10.1209/0295-5075/ada0d8), [arXiv:2410.22010](https://arxiv.org/abs/2410.22010) | read. A survey with open problems; states only the n = 2 asymptotics for symmetric games |

**Not opened or not searched.** The typeset journal version of the source (its accepted manuscript was read). Azaïs-Wschebor (described by Armentano-Dedieu and others as needing orthogonal invariance, which this model lacks), Kozma-Zeitouni [1109.2316](https://arxiv.org/abs/1109.2316), Breiding et al. [2109.14996](https://arxiv.org/abs/2109.14996) and Ergür et al. [2306.06784](https://arxiv.org/abs/2306.06784) by search summary only. Citing lists (Semantic Scholar 38, OpenAlex 36) by title. Google Scholar and MathSciNet were not available. MathOverflow gave no usable output. GitHub code search for the arXiv number found only the two-strategy material above.

## Fresh check (28 December 2026, before release)

Search terms named only the source and the question, never this work or its method.

- **GitHub** (shared search tool, run finished 17:49 UTC, COMPLETE). Repositories and issues: the arXiv number, "internal equilibria", "random evolutionary games", "expected number of internal equilibria", "multi-strategy random games". Code search was narrowed to the arXiv number and "internal equilibria"; the three broader terms were not code-searched. Hits opened: two Lean-library pull requests and one issue on random evolutionary games (two-strategy results and the known two-player formula of Duong and Han 2016 only); an open-problem list whose game entry asks about random signs with two strategies; the Toolbloxindex material above; a formalization of a replicator-dynamics integrator; a copy of this package's proof prepared for a possible Lean check. Most other code hits were textbooks and unrelated text corpora, read by file name and line only. Nothing for n > 2 in this model.
- **Citing works.** OpenAlex list of works citing the source (35), screened by title, newest first; the 2025 papers above read. Newer items are two-strategy only or unrelated (arXiv 2611.23223, 2311.14480; a Research Square preprint on dominated strategies; the Zenodo deposits above).
- **Other.** Two web searches by the question; the recent arXiv listing for "internal equilibria"; DataCite (only the Zenodo deposits and an unrelated bimatrix item). Nothing found.
- **Not checked.** Semantic Scholar (rate-limited on the day), Google Scholar and MathSciNet. The three broad terms in GitHub code search. Code hits beyond the first 100 shown.

# Different-family review of the Lean statements

*Reply of the reviewer, 30 December 2026. Local file paths removed; nothing else changed. The wording fixes it asks for were made afterwards and were not read again by the reviewer.*

- Provider and model: Codex `gpt-6.2-sol`, medium effort, read-only
- Commit reviewed: `c09590aa` (private lab branch); the Lean sources in `../lean/` are those files

---

**PASS WITH FIXES**

The two Lean headline theorems cover the full claim in row 5. The bound holds for every Ξ in the paper’s class for \(3 \le n \le 5\), and one fixed, admissible two-atom Λ measure violates it for every \(n \ge 6\). I found no statement mismatch or vacuity that blocks calling the headline result Lean-verified **with the paintbox encoding disclosed**. An end-to-end formalization starting from Schweinsberg’s summation formula would still need the rate-equivalence lemma.

### Definitions and coverage

- **Ξ and the rates are faithful.** Lean splits off the Kingman atom and allows unsorted frequencies, so every measure on the paper’s ranked simplex is covered. Both the counterexample and the attainment witnesses use single-coordinate frequency vectors and therefore lie on the ranked simplex. For a specified merger partition, the merging groups must take distinct colours. Any singleton either takes an unused colour or gets its own dust label. Grouping colourings by the number of coloured singletons gives exactly Schweinsberg’s summation numerator. Dividing by \(\sum_i x_i^2\) and adding the Kingman term gives his rate, including simultaneous mergers. Summing over partitions with \(j\) surviving blocks gives `Xi.q b j`. Lean also proves that the genuine merger rates are finite before conversion to reals. [Spence–Kamm–Song, arXiv v2](https://arxiv.org/pdf/1510.05631v2) · [Schweinsberg, Theorem 2 and Proposition 12](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/68/68-135-1-PB.pdf)
- **The matrix, indices and bound match.** `Xi.InClass` requires \(Q_{k,k-1}>0\) for every \(k\ge2\). `Xi.good` gives strictly increasing exit rates, `Good.exists_factor` supplies a factor, and `Good.factor_inv` fixes its inverse uniquely. Unit triangularity gives determinant one, so the inverse is genuine. Lean column zero is paper column one, and the count includes all \(n\) rows. Natural-number division gives the required floor, and subtraction agrees with the paper for \(n\ge3\). The bounds at \(n=3,4,5\) are \(0,0,1\).
- **Claims (A)–(D) match the written results.** (A) includes the first four nonzero entries, \(a_3=1/2\), and the formula and sign for \(a_4\). (B) has the stated finite, nonzero, symmetric measure hypotheses and covers every odd index from five. (C) uses the stated Λ* and includes the exact counts at six and seven. (D) proves attainment for every \(n=5,\ldots,9\), using Λ* at five where the written proof uses \(\delta_{1/2}\). The \(a_6=0\) calculation for Λ* and the sign and continuity argument for (D) are inside Lean.

### Wording and limits

- Replace **“the equality … is by definition”** with **“the paintbox definition agrees with Schweinsberg’s equation (11) by grouping colourings. This equivalence is checked mathematically outside Lean.”**
- The written Section 4 formulas have a wider Λ domain than their Lean versions, which assume \(\Lambda=x^2\mu\) with finite \(\mu\) carried by \((0,1)\). List that difference explicitly alongside the unformalized moment biconditional, asymmetric example, and supplementary computations. These limits leave the headline and (A)–(D) intact.
- Update the Lean README’s second-review sentence. If row 5 is updated to advertise this Lean record, link the record, state the paintbox scope, and use \(3\le n\le5\) in the status cell. The current public row makes no Lean coverage claim.

I read the relevant arXiv v2 sections and Schweinsberg’s rate formula, compared the Lean definitions and theorem statements with the written proof and public wording, and verified that all hashes listed in `BUILD.txt` match. The compilation and axiom results are from the saved record. I ran no build, kernel replay, or Python certificates and wrote no files.

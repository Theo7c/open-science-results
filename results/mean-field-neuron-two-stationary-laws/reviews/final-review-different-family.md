# Different-family final review

Final reply of the reviewer, from the review session "MFSTAT final review (Sol)".

*Public copy, lightly redacted: material on a neighbouring model that is not part of this package, a near-verbatim quotation of the source and session housekeeping are replaced by bracketed notes, where present. Section numbers in the reply refer to the private record of the proof, which also contains that neighbouring model, so they can differ from the public PROOF.md. The unredacted reply is kept in the private record. Nothing else changed.*

- Provider and model that ran: Codex `gpt-6.2-sol`, medium effort, read-only
- Commit reviewed: `9e0a02d`

---

Rules: open-science-lab v1

Final review of `9e0a02d`.

**Result — HOLDS WITH CHANGES.** The proof answers Remark 3.5 for finite-mean laws and starts, including convergence in \(W_1\). Reset compensation bounds the time integral of the second moment by the expected initial potential plus expected input. This supplies the integrability needed for coupling even with infinite initial variance.

Write out the same short fixed-point argument in §0 [and for a neighbouring model not in this package]. For fixed bounded input \(\alpha\), the path bound gives continuity of the mean by dominated convergence, since the process has no jumps at deterministic times. Lemma 4 makes \(\alpha\mapsto\kappa\gamma\,E[Y^\alpha]\) a contraction on intervals with \(\kappa\gamma(1-e^{-T})<1\). Concatenating these intervals gives global existence and uniqueness. [Words on a neighbouring model removed.] [ACJL, Theorem 3.2](https://arxiv.org/pdf/2108.06386v1#page=8)

I recomputed \(a^*\) by integrating the Poisson-series antiderivative of \(g\) and bisecting. I obtained **3.51976935** at \((\gamma,\theta)=(1,2)\) and **30.46022652** at \((20,2)\). [Material on a neighbouring model that is not part of this package removed.]

**Explanation — HOLDS.** The uniform survival bound gives every translated limit the same renewal mass. Differentiating it gives the strictly positive, integrable averaging kernel. At the limsup and liminf translates, positivity forces their entire past to be constant, and the unique stationary root identifies both constants. [Material on a neighbouring model that is not part of this package removed.]

**Novelty — HOLDS WITH CHANGES.** Fresh searches found no earlier answer to Remark 3.5 [or a neighbouring claim not in this package]. Correct §§7–8 and the campaign record. Robert–Touboul’s Proposition 9 proof explicitly proves uniqueness for \(\delta=0,\rho>1\). Credit both existence and uniqueness there, and describe \(\delta\) as baseline firing. [Robert–Touboul, p. 30](https://arxiv.org/pdf/1410.4072#page=30)

The closest results cover a saturating rate, restricted starts in a different model, weak coupling with positive baseline drift, or local stability. The Drogoul–Veltz indexed text confirms local scope. HAL was left untouched. [Löcherbach–Monmarché](https://arxiv.org/pdf/2004.13353#page=7), [Fournier–Löcherbach](https://arxiv.org/pdf/1410.3263#page=7), [Cormier–Tanré–Veltz](https://arxiv.org/pdf/1810.08562#page=7), [Cormier](https://arxiv.org/pdf/2002.08649), [Drogoul–Veltz](https://romainveltz.pythonanywhere.com/static/media/publications/1-s2.0-S0022039620304459-main.pdf#page=3)

**Suggested outcome** — full answer.  
**Ready for the publishing agent's gate: No**. Apply the fixes and recheck the revised text.

**Reviewer** — Codex `gpt-6.2-sol`, medium effort. [Session housekeeping removed.]

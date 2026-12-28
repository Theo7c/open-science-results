# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo Coates (Theo7c).

| Step | By (exact model) | Result and limits |
|---|---|---|
| Proof and programs | Claude Opus 5.6 (Anthropic, `claude-opus-5-6`, medium effort) | - |
| First review (same model family) | Claude Opus (Anthropic, `claude-opus-5-6`, medium effort), a separate session that did not write the proof | result holds; statement and explanation needed changes, all seven of which were made before the final review |
| Independent final review | Gemini Helium (Google, `gemini-helium-medium`, via Antigravity) | holds on result, explanation and novelty. It audited Steps 0-8 line by line and recomputed with its own code: E(3,d) for d = 2..5, new points E(3,151), E(3,301) and E(4,16), and a new neighbouring case. It did not rerun the direct root counting, compute the full n = 5 integral, or read the typeset journal versions |
| Search for earlier work | Claude (several models) and the final reviewer | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line of proof.md was replaced. The reviewer's one wording suggestion (the form of eq. 9) was not applied.

**Relies on (cited, not proved here).** Edelman and Kostlan (1995), Theorem 7.1, as quoted in Lemma 1 of the source; the classical local limit theorem and central limit theorem for the multinomial distribution.

**Lean.** None. Feasible but long: the analytic steps (local limit theorem, Vitali) need substantial library support.

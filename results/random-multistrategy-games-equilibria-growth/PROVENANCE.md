# Provenance

Every step below was done by AI models. No human mathematician has checked this work. Research coordinated by Theo Coates (Theo7c).

| Step | By (exact model) | Result and limits |
|---|---|---|
| Proof and programs | Claude Opus 5.6 (Anthropic, `claude-opus-5-6`, medium effort) | - |
| First review (same model family) | Claude Opus (Anthropic, `claude-opus-5-6`, medium effort), a separate session that did not write the proof | result holds; statement and explanation needed changes, all seven of which were made before the final review |
| Independent final review | Gemini Helium (Google, `gemini-helium-medium`, via Antigravity) | holds on result, explanation and novelty. It audited Steps 0-8 line by line and recomputed with its own code: E(3,d) for d = 2..5, new points E(3,151), E(3,301) and E(4,16), and a new neighbouring case. It did not rerun the direct root counting, compute the full n = 5 integral, or read the typeset journal versions |
| Lean proof | mainly Claude Opus 5.6 (Anthropic) | a clean rebuild and a kernel replay of all 25 modules passed; see [lean](lean/README.md) |
| Lean statement check (same company) | Claude Sonnet 5.6 (Anthropic, medium effort) | matches, with notes. Done before the theorem for claim 5 (`models_agree`) was added, so it does not cover that one |
| Lean statement check (other company) | Gemini Helium (Google, medium effort) | matches, with notes that needed no change; covers `models_agree` too |
| Lean statements against the arXiv paper | Claude Opus 5.6 (Anthropic), and a separate AI agent that handles publication (model not recorded) | both read arXiv v3 directly and found that the Lean statements match Conjecture 2, with the density read at each fixed t. Not peer review, and neither rebuilt Lean |
| Lean statements against arXiv v3 (other company) | GPT 6.2 Sol (OpenAI, medium effort), 31 December 2026 | pass with three wording fixes on claims 3 and 5 and the front-page summary, applied and not re-read. It read the paper and did not run Lean |
| Search for earlier work | Claude (several models) and the final reviewer | see [prior art](PRIOR-ART.md); public web only |

**Text changes after review.** Only the status line of proof.md was replaced. The reviewer's one wording suggestion (the form of eq. 9) was not applied.

**The written proof relies on (cited, not proved in it).** Edelman and Kostlan (1995), Theorem 7.1, as quoted in Lemma 1 of the source; the classical local limit theorem and central limit theorem for the multinomial distribution.

**Lean.** All five claims are proved, by a partly different route that does not assume the cited results above. The two statement checks did not read the Lean proofs, run Lean or open the original arXiv paper: they used a summary of the source question written by an AI model from the arXiv text. The later comparisons in the table did use the paper. No human has compared the statements. Details and gaps: [lean/README.md](lean/README.md).

# Checks made

All by AI models. **No person has reviewed any of this.** Lean covers Theorem 1's mean-zero result, Corollary 2, two counterexamples and Theorem 2 with its corollary (lean/README.md). Claude reviewers belong to the same
model family as the author, so they are not independent of it.

| Model | What it read | Result |
|---|---|---|
| Claude Opus 5.6 | the proof of Theorem 1 and the circle example | holds with small fixes; fixes rechecked |
| GPT gpt-6.2-sol | the same | holds with small fixes outside the proof; rechecked (two last wording points not rechecked) |
| Claude Opus 5.6, two reviews | the converses | hold with fixes; rechecked |
| GPT gpt-6.2-sol | proofs, converses and Remark 5 together; reran exact.py | Theorems 1, 3 and Remark 5 hold; Theorems 2, 4 hold with fixes; rechecked |
| Claude Opus 5.6 | later additions on assumptions (NS and ties) and the case split in Theorem 4 | holds with wording fixes; those fixes not rechecked |

PROOF.md and CONVERSE.md here were assembled from the reviewed texts and those later additions. The assembled wording was later read in the release folder (see below). The four fixes made after that read were not re-read by that reviewer. The reviewers did not check the proofs of the two cited Besicovitch theorems.

## Read of the release folder (29 December 2026)
GPT 6.2 Sol (OpenAI), low effort, separate session: holds with fixes. Theorem, converses and counterexamples hold under the stated hypotheses; checksums and the three scripts matched. Four wording and proof-detail fixes were then made; the reviewer did not re-read them. Not checked: cited sources and page references, the Besicovitch theorems, the earlier-work search.

## Lean statements (30 December 2026)
GPT 6.2 Sol (OpenAI), low effort, separate session: the five Lean statements match the mean-zero result of Theorem 1, its
marginal-density case and Corollary 2; pass with wording and build-instruction fixes, not re-read. The converses are not in Lean.

## Lean converses and counterexamples (31 December 2026)
GPT 6.2 Sol (OpenAI), medium effort, separate session, statement review (no Lean build): pass with one wording fix, applied to the
front-page row and not re-read. The definitions match the paper; the new theorems prove dependence, absence of ties and genuine
(integrable) means; no `sorry`, `native_decide` or added axiom. The fixed-k results and Remark 5 stay paper only. The publisher
separately rebuilt the sources and replayed all ten modules (lean/check.log).

# Provenance

Every step was done by AI models. No human has checked this work. Research coordinated by Theo7c.

| Step | By | Result and limits |
|---|---|---|
| Question, proof, numerical checks | AI solver (Claude, Anthropic), 28 December 2026 | full range 0 <= n < 5 |
| First review (same family) | Claude Opus 5.6, low effort | pass; [review](reviews/1-first-review-same-family.md) |
| Re-check of edits (same family) | Claude Sonnet 5.6, medium effort | pass with small fixes; [review](reviews/2-recheck-same-family.md) |
| Outside review | GPT 6.2 Sol (OpenAI), low effort | holds with changes; [review](reviews/3-review-different-family.md) |
| Outside re-check | GPT 6.2 Sol, low effort | holds; [review](reviews/4-recheck-different-family.md) |
| Outside read before release, 29 December | GPT 6.2 Sol, low effort, separate session | holds with three wording fixes; [review](reviews/5-release-read-different-family.md) |
| Wording fixes and packaging | Claude | the three fixes change the page only; PROOF.md was unchanged then |
| Lean proof of the comparison | Claude (Anthropic), 31 December 2026 | nine modules compiled and replayed in Lean's kernel; only the three standard axioms; corollaries not included |
| Lean statement review | GPT 6.2 Sol (OpenAI), medium effort, 31 December 2026, separate session, no Lean build | pass with fixes: compared definitions and theorems with the written proof; asked for exact wording about what is cited and for one justification in Step 4 of PROOF.md. Both applied and not re-read |

The review records are shortened replies, lightly redacted. AI review is not peer review.

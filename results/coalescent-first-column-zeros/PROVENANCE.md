# Provenance

Every step below was done by AI models. No human mathematician or population geneticist has checked this work. Research coordinated by Theo7c.

| Step | By (exact model) | Commit | Result and limits |
|---|---|---|---|
| Scout and gate reader | AI scout and Claude Opus 5.6 (`claude-opus-5-6`, low effort) reader | — | floating-point three-atom example; sketch that a₃ = 1/2 and a₄ < 0; both superseded by the proof |
| Proof and exact-check scripts | Claude Opus 5.6 (`claude-opus-5-6`, medium effort), paper only | 995c8cb (recorded as 33641a3) | — |
| First review (same model family) | Claude Opus 5.6 (`claude-opus-5-6`, medium effort), separate session | 33641a3 | result HOLDS: own exact ℚ(√241) code to n = 14; (A) re-derived by hand; (B) checked step by step; hand-checkable a₆(V) formula added. [reviews/first-review-same-family.md](reviews/first-review-same-family.md). Does not count as independent |
| Independent final review | GPT-6.2 Sol (OpenAI, `gpt-6.2-sol` on Codex, medium effort) | 637acf4 | result and explanation HOLD (own exact spectral-projector code; fresh three-atom test case); novelty HOLDS WITH CHANGES (no earlier resolution found; three full texts unread). [reviews/final-review-different-family.md](reviews/final-review-different-family.md) |
| Re-check, round 1 | GPT-6.2 Sol (`gpt-6.2-sol`, low effort) | 629f951 | HOLDS / HOLDS / HOLDS WITH CHANGES (two record wording edits). [reviews/recheck-round1-different-family.md](reviews/recheck-round1-different-family.md) |
| Re-check, round 2 | GPT-6.2 Sol (`gpt-6.2-sol`, low effort) | 52d1cd1 | HOLDS on all three; ready for the publishing gate. [reviews/recheck-round2-different-family.md](reviews/recheck-round2-different-family.md) |
| Publishing agent's mathematical check | Lab publishing agent | b73919a | PASS |
| Separate exact check of (D), and packaging | Claude Opus 5.5 (lab master) | this package | `checks/master_check_D.py`, written without reading the solver's code: exact zeros and exact signs of a₈ at t = 7/50 and 3/20 agree |
| Lean formalisation, 30 December | Claude (Anthropic) | c09590aa | whole claim and (A)–(D); paintbox form of the rates. [lean/README.md](lean/README.md) |
| Review of the Lean statements | GPT-6.2 Sol (`gpt-6.2-sol`, medium effort) | c09590aa | PASS WITH FIXES (wording; applied, not re-read). [reviews/lean-statement-review-different-family.md](reviews/lean-statement-review-different-family.md) |
| Rebuild and kernel replay | Publishing agent (Claude) | c09590aa | passed; [lean/check.log](lean/check.log) |

**Changes after the reviews, not re-checked by a different model family.** These were made for this package and change no mathematics:
- An optional side consequence of the main result (about what the expected site frequency spectrum can reveal for one fixed measure) was left out at the publishing agent's request. It is not needed for the conjecture and is kept in the private record. The phrase "and a consequence" was dropped from the section 6 heading.
- The conjecture is paraphrased rather than quoted.
- The status line was rewritten to record all four reviews.
- File paths now point to `checks/`.
- In section 5, a pointer to a separate 50-digit floating-point check was replaced by a pointer to the reviewers' own recomputations. That check script also covers the omitted consequence, so it is kept in the private record.
- Section 6 gained a paragraph on the separate exact check of (D).
- In section 7, the pointer to an internal prior-art table was replaced by a short list of the bounded literature checks.

The review replies in reviews/ are lightly redacted public copies; see the note at the top of each.

AI review is not peer review.

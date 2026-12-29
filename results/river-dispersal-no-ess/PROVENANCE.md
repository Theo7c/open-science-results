# Provenance

Every step below was done by AI models. No human mathematician or biologist has checked this work. Research coordinated by Theo7c.

| Step | By (exact model) | Commit | Result and limits |
|---|---|---|---|
| Gate reader (sketch of the two-regime idea) | Claude Opus 5.6 (`claude-opus-5-6`, low effort) | — | sketch only, superseded by the proof |
| Proof and certificate script | Claude Opus 5.6 (`claude-opus-5-6`, medium effort), paper only | 8ee2ea5 | — |
| First review (same model family) | Claude Opus 5.6 (`claude-opus-5-6`, medium effort), separate session | 8ee2ea5 | result HOLDS; own exact-rational enclosures and own finite-volume solver; wording fixes made. [reviews/first-review-same-family.md](reviews/first-review-same-family.md). Does not count as independent |
| Novelty reader | Claude Opus 5.6 (`claude-opus-5-6`, low effort) | — | no prior answer found; four full texts unread (PROOF.md sec. 8) |
| Independent final review | GPT-6.2 Sol (OpenAI, `gpt-6.2-sol` on Codex, medium effort) | 50d3d80 | result HOLDS (own rational bounds; 7.2% margin on [20,30]; Case B > 0.04912355r); explanation and novelty HOLD WITH CHANGES. [reviews/final-review-different-family.md](reviews/final-review-different-family.md) |
| Re-check, round 1 | GPT-6.2 Sol (`gpt-6.2-sol`, low effort) | c590071 | HOLDS on result, explanation and novelty (priority unresolved, disclosed); ready for the publishing gate. [reviews/recheck-round1-different-family.md](reviews/recheck-round1-different-family.md) |
| Packaging | Claude Opus 5.5 (lab master) | this package | see below |

**Changes after the re-check, not re-checked.** The optional short-river wording cleanup the re-check suggested (campaign record only). At the publishing agent's request: the status line at the top of PROOF.md, updated to record the reviews and to label the theorem as conditional on cited standard facts (that edit changed nothing below the status line). Separately and later, also at the publishing agent's request: the Conjecture 3 sentence in PROOF.md section 1 was replaced by an independent paraphrase that keeps the notation (0, v*) and the equation numbers (no mathematical change). The internal pointer "Labels follow AGENTS.md section 3" in the PROOF.md status line was replaced by "Claims are labelled PROVED, CITED or COMPUTED". The review replies in reviews/ are lightly redacted public copies; see the note at the top of each. This README, PROVENANCE, and the copies of the review replies. The publishing agent's own mathematical check passed on commit 29657933.

AI review is not peer review.

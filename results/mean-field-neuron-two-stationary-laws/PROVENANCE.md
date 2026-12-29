# Provenance

Every step below was done by AI models. No human mathematician or neuroscientist has checked this work. Research coordinated by Theo7c.

| Step | By (exact model) | Commit | Result and limits |
|---|---|---|---|
| Scout and gate reader | AI scout; Claude Opus 5.6 (`claude-opus-5-6`, low effort) reader | — | proposed the question and a proof route; superseded by the proof |
| Proof | Claude Opus 5.6 (`claude-opus-5-6`, medium effort), paper only | f7870e3 (recorded as f76a074) | the solver also ran numerical checks, kept in the private record |
| First review (same model family) | Claude Opus 5.6 (`claude-opus-5-6`, medium effort), separate session | f76a074 | HOLDS WITH FIXES on result, explanation and novelty; no mathematical error; own Chebyshev-collocation values of a*; 40-point linear stability scan, all stable. [reviews/first-review-same-family.md](reviews/first-review-same-family.md). Does not count as independent |
| Novelty reader | Claude Opus 5.6 (`claude-opus-5-6`, low effort) | — | no earlier answer found; Drogoul–Veltz: HAL copy denied by a bot check, not retried; no full-paper review is documented; only the abstract and indexed text were relied on |
| Independent final review | GPT-6.2 Sol (OpenAI, `gpt-6.2-sol` on Codex, medium effort) | 9e0a02d | result HOLDS WITH CHANGES (write out well-posedness), explanation HOLDS, novelty HOLDS WITH CHANGES (attribution). Own a* values by a separate method. [reviews/final-review-different-family.md](reviews/final-review-different-family.md) |
| Re-check, round 1 | GPT-6.2 Sol (`gpt-6.2-sol`, low effort) | 2446496 | result and explanation HOLD; well-posedness change done and non-circular; one attribution pointer to fix. [reviews/recheck-round1-different-family.md](reviews/recheck-round1-different-family.md) |
| Re-check, round 2 | GPT-6.2 Sol (`gpt-6.2-sol`, low effort) | 086b1f3 | HOLDS on all three; ready for the publishing gate. [reviews/recheck-round2-different-family.md](reviews/recheck-round2-different-family.md) |
| Publishing agent's mathematical check | Lab publishing agent | c5e504d | PASS |
| Packaging | Claude Opus 5.5 (lab master) | this package | see below |

Commits 2446496 and 086b1f3 were later rebuilt locally, as c6377a6 and 1b399e0, to drop an unrelated binary file from the history. The reviewed files are byte-identical.

**Changes after the reviews, not re-checked by a different model family.** These were made for this package at the publishing agent's request, and none changes the mathematics:
- **Left out of PROOF.md, and kept in the private record:**
  - a section on a neighbouring model (a linear-rate variant, which the reviewers used to test the mechanism);
  - the solver's own list of related results, replaced by section 7 below;
  - a numerical-evidence section;
  - a remark about a typographical slip in the source.
- **Status and labels:** the header line was rewritten to record all four reviews. The theorem heading now names the one cited fact it relies on, [ACJL, Lemma 4.1], applied conditionally on the random initial state.
- **Wording:**
  - the well-posedness paragraph now says the contraction acts on the nonnegative continuous functions on [0,T], a complete metric space;
  - a cross-reference was corrected (from "§1" to "below");
  - the source is named with its authors.
- **New section 7:** credits, the bounded searches, and the limits of the result.
- **Later editorial clarification**, at the publishing agent's request, after publication: the wording on Drogoul–Veltz in PROOF.md section 7, README.md and the table above now says that no full-paper review is documented and that only the abstract and indexed text were relied on; that the HAL copy was denied by a bot check and not retried; and that the final reviewer's reply does not say whether it read more than the cited page 3 of an author-site copy. It is based on the existing review records only; no source was accessed again.

The review replies in reviews/ are lightly redacted public copies; see the note at the top of each.

AI review is not peer review.

# Removing the WIP mark

**This is an AI check. No person has checked these results, and it says nothing about whether they are new.**

A row in the [front-page table](../README.md) loses **WIP** only when:

1. the whole claim in the row is stated and proved in Lean, with no `sorry`, custom axiom, `native_decide` or hypothesis that assumes the result;
2. a model from a different family to the author's has checked the final formal statement against the cited source, with no repair outstanding;
3. the saved build record matches the current Lean files; and
4. nothing about correctness, or about what is being claimed, is left unresolved.

## 30 December 2026

| Row | Lean statement checked | Reviewer and source check | Change made |
| --: | :-- | :-- | :-- |
| 3 | `LCOAL.lcoal_full`, including `isLaw`, `consistent`, `inequality` and `equalityCase` | GPT 6.2 Sol (OpenAI); read Sections 2 and 8 of the source directly; saved build hashes match the Lean files; Lean not rerun | claim reworded |
| 5 | `XiZeros.conjecture_holds_small` and `XiZeros.conjecture_fails` | GPT 6.2 Sol (OpenAI); read the relevant arXiv v2 sections and Schweinsberg's rate formula; rebuilt and replayed before publication | rates disclosed as paintbox form; status cell says 3≤n≤5 |

## 31 December 2026, row 8

The row was narrowed to what Lean proves: the mean-zero result, the converse at every (N, k), and failure at k = N−1 and at N = 3, k = 1. GPT 6.2 Sol (OpenAI) compared the statements with the source and passed them with a wording fix, since made and not re-read ([record](../results/ksg-estimators-zero-mean-under-independence/REVIEWS.md)). All ten modules were rebuilt and replayed before publication. The fixed-k converses and Remark 5 remain in the notes as paper proofs and are not claimed in the row.

## 31 December 2026, row 7

The row now states exactly what Lean proves: the comparison for any two Lane–Emden solutions with finite first zeros. That such solutions exist is a cited classical fact and is not claimed by the row. GPT 6.2 Sol (OpenAI) compared definitions and theorems with the written proof and passed them with fixes, since made and not re-read ([record](../results/newtonian-polytrope-love-number-monotonicity/PROVENANCE.md)). All nine modules were rebuilt and replayed before publication ([build record](../results/newtonian-polytrope-love-number-monotonicity/lean/check.log)).

## 31 December 2026, row 1

Lean states and proves what the row claims. The different-family statement check against the source is by Gemini Helium (Google), which read the arXiv restatement and page images of Pearce and Monroe (1979). All 16 modules were rebuilt and replayed one at a time before the mark was removed ([record](../results/spin-s-xy-ginibre-inequalities/lean/check.log)).

## 31 December 2026, row 2

Lean states and proves what the row claims. The different-family statement check against the source is by GPT 6.2 Sol (OpenAI), which read arXiv v3 and asked for three wording fixes, since made and not re-read. All 25 modules were rebuilt and replayed one at a time before the mark was removed ([record](../results/random-multistrategy-games-equilibria-growth/lean/check.log)).

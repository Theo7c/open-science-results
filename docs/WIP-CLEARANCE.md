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

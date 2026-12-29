# Earlier work: searched and read, 29 December 2026

**No earlier proof or counterexample was found in what was read. That is not a claim of novelty.**

## Searched
About 24 web searches; two AI-result registries (open-math-research, physics-commons); the titles of 4,677 papers listed by
Semantic Scholar as citing the 2004 paper (titles only, screened by keyword); one DataCite search by the authors' surnames
(18 records, no thesis or proof note by title).

## Read
| Source | How much | What it says on this question |
|---|---|---|
| The 2004 paper, journal version | in full | states the conjecture as numerical; no quantifier over N or k |
| Erratum, Phys. Rev. E 83, 019903 (2011) | in full | withdraws only the proof of eq. (A5); "no effect on the other results" |
| Kraskov, PhD thesis, Wuppertal 2004 (WUB-DIS 2004-1) | sec. 3.2, keyword scan of the rest | same conjecture, "We have no proof" |
| Stögbauer, Kraskov, Astakhov, Grassberger, arXiv physics/0405044 | relevant passages, keyword scan | unbiasedness stated as numerical |
| arXiv q-bio/0311039 | keyword scan | nothing found |
| Witter and Houghton, arXiv 2403.00556 | all 11 pages (extracted text) | says the bias under independence cannot be calculated without further assumptions |
| Witter and Houghton, arXiv 2105.08682 | in full | a different estimator |
| Gao, Oh, Viswanath, arXiv 1604.03006 | pp. 1, 3-4, 11-14, keyword scan | consistency and bias bounds as N grows |
| arXiv 2610.37941 | pp. 1-3, 20-21, part of 35, one theorem statement, keyword scan | variance bound; does not treat independence |
| Runge, arXiv 1709.01447 | pp. 1-5, keyword scan | says no exact results on the estimator's distribution were available |
| J. Suzuki, SIG-FPAI-B802-03 (2018), pp. 12-17 | in full | a different (binned, penalised) estimator; nothing on eqs. (8), (9) |

## Not read
- J. Suzuki, "Mutual Information Estimation: Independence Detection and Consistency", ISIT 2019, pp. 2514-2518,
  doi 10.1109/ISIT.2019.8849612. Full text unread. The open 2018 paper above has the same author and English title; that the
  two treat the same estimator is inferred, not checked.
- Stögbauer's PhD thesis (no open copy found).
- The journal versions of the authors' 2004 independent-component-analysis papers.
- Foster and Grassberger (2010), judged by title only.
- The citing papers themselves, and the parts marked above as scanned or partly read.

## GitHub search (added at release)
Completed 29 December 2026 over repositories, issues and code, for the paper's arXiv identifier and two phrasings of the claim. Most hits are implementations citing the 2004 paper. Only a few close-looking hits were opened or keyword-searched (sepahead/pid-rs, ayberkdt/uncertis, tomsiwik/spaghetti), with no matching claim seen; most hits were not opened.

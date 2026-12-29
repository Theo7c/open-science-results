# Different-family final review

Final reply of the reviewer, from the review session "RIVERESS final review (Sol)".

*Public copy, lightly redacted: a near-verbatim quotation of the source and session housekeeping details are replaced by bracketed notes. The unredacted reply is kept in the private record. Nothing else changed.*

- Provider and model that ran: codex `gpt-6.2-sol`, medium effort, read-only
- Commit reviewed: `50d3d80`
- Reply time (UTC): 2026-12-29T01:45:14.250Z

---

Rules: open-science-lab v1

**Result — HOLDS. Explanation — HOLDS WITH CHANGES. Novelty — HOLDS WITH CHANGES.** The theorem at `50d3d80` survives review. **Ready for the publishing agent’s gate: No.** The proof needs no mathematical repair. The mechanism, source quotation and priority wording need the edits below and a re-check.

**Independent result checks**

- In Lemma 6, an interval of radius \(y\) contains at most \(y/2\) of the mass of \(W\). Integrating the remaining mass from \(0\) to \(2m\) gives the required \(m^2\) bound for each center and \(m^3\) for the double integral. In Lemma 7, a first contact gives \(\delta h''-h'<0\), which is impossible at an interior minimum or at the upstream endpoint where \(h=h'=0\). In Lemma 5, the bound upstream of the peak follows from \(\theta(x)\leq\theta(x_0)\leq P_0(\ell-x_0)\).
- I recovered the Rayleigh numerator derivative \(G/\delta\) and checked its positive sign in both Case A ranges. On \([20,30]\), independent rational bounds give \(A(20)^3>0.02588038\) and \(R(30,400)<0.02414269\), a **7.2% margin**. The other two intervals pass. At \(\delta=30\), the Case B lower bound exceeds **\(0.04912355r\)**. The certificate uses exact integer inputs and outward-rounded `mpmath.iv` operations. I independently reproduced the inequalities with rational bounds for square roots and exponentials.
- At \(r=\alpha=1,\ L=400\), the critical length at \(D=1\) is \(2.41839915\). Bisection gives \(d_{\rm low}\approx0.2500038458\) and \(d_{\rm high}\approx64683.29454\). The cases cover every strictly viable \(D\), including arbitrarily close to both endpoints. No resident exists at either endpoint. In Lemma 3, positivity and Hopf’s lemma supply a positive eigenfunction multiple at a late time. Uniform convergence would then force that multiple to grow exponentially by comparison, a contradiction for every admissible start with \(u_0\not\equiv0\).

**Minimal changes before the gate**

1. In the campaign’s Mechanism section, explain Case A by the positive upstream contribution to the weighted gradient outweighing the downstream loss. Explain Case B by the slow mutant exploiting **low resident density near the lethal mouth**. The trial function is supported there. As a neighbouring check at \(\ell=399\), the tight Case A comparison still has a gap above \(0.00098178\), and at \(\delta=31\) the mouth test gives an invasion bound above \(0.05905532r\). Describe the shorter-river runs as finite searches that detected no invader at \(\ell=10,20\).
2. Keep the exact nonvacuous label and its certified range \(rL/\alpha\geq400\). Restore \(D^*(\alpha)\), \(D^*\) and \(v^*\) in both source transcriptions. The journal uses equation (3.9), and arXiv v2 uses (15). The surrounding discussion supports the persistent-resident interpretation. [arXiv v2, §3.2](https://arxiv.org/pdf/2004.07978v2#page=10) · [Journal version, §3.2](https://ojs.lib.uwo.ca/index.php/mase/article/download/10644/8576#page=10)
3. Put all four unread full texts in one priority disclosure in §8, including **Li et al. 2025**, currently listed separately in the credits. Carry forward the incomplete code-search disclosure. Two fresh literature searches found no proof or counterexample for the same continuous problem. Attribute the Lou–Lutscher finding to their spatially implicit analysis of hostile boundaries, with the Dirichlet wording attributed to the later summary. Describe Xiang–Fang’s result as local stability in two patches, and state the finite-\(b\) range in which Hao–Lam–Lou establish a finite ESS. Change “only for” to “prove for” so the sentence describes the scope of their theorem. [Lou–Lutscher abstract](https://pubmed.ncbi.nlm.nih.gov/24132380/) · [Survey discussion of Xiang–Fang](https://arxiv.org/pdf/2004.07978v2#page=10) · [Hao–Lam–Lou](https://www.aimsciences.org/article/doi/10.3934/dcdsb.2020283)

Reviewed as `gpt-6.2-sol` in Codex, medium effort. [Session housekeeping details omitted.] 

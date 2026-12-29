# Ginibre-type inequalities for the spin-S quantum XY model

*Work in progress, 28 December 2026. AI-written and AI-reviewed. Not peer reviewed; novelty and priority are not established. No human has checked the proof. Inequality (8) for every spin and the finite-system correlation and monotonicity results are [proved in Lean](lean/README.md), but only AI models, no human, compared the Lean statements with the published question. Research coordinated by Theo Coates (Theo7c). See [provenance](PROVENANCE.md) and [prior art](PRIOR-ART.md). Text CC BY 4.0, code Apache 2.0.*

## The published question

P. A. Pearce and J. L. Monroe, *A simple proof of spin-1/2 X-Y inequalities*, J. Phys. A 12, L175–L177 (1979), [doi:10.1088/0305-4470/12/7/005](https://doi.org/10.1088/0305-4470/12/7/005). They put a second copy σ̃ of each spin next to the first and prove, for spin 1/2, their inequality (8) on p. L176:

> Tr Π(σ^z ± σ̃^z)(σ̃^x ± σ^x) ≥ 0,

where the product is any product of the four one-site factors σ^z + σ̃^z, σ^z − σ̃^z, σ̃^x + σ^x and σ̃^x − σ^x. From it they derive their inequalities (6), one-point positivity and Ginibre-type correlation inequalities, and (7), monotonicity of correlations in the couplings, for the ferromagnetic spin-1/2 XY model. In their concluding paragraph (p. L177) they conjecture that (8) also holds when σ is a general spin-s angular momentum operator, which would give (6) and (7) for the spin-s XY model, and they say they could neither prove this nor find a counterexample.

Benassi, Lees and Ueltschi, [arXiv:1510.03215](https://arxiv.org/abs/1510.03215), state the same open case in modern form: spin 1/2 is proved at all temperatures, and for S = 1 they obtain an inequality only in the ground state.

## What is claimed

**Yes, for inequality (8).** Write S for the spin, σ = S⁻¹ · (spin-S angular momentum operator), and on V_S ⊗ V_S put X± = S¹⊗1 ± 1⊗S¹ and Z± = S³⊗1 ± 1⊗S³.

- **Theorem A.** For every spin S ∈ {1/2, 1, 3/2, …} and every finite word w in the four letters X₊, X₋, Z₊, −Z₋: Tr w ≥ 0. Swapping the two copies maps Pearce and Monroe's four factors onto these four letters and leaves traces unchanged, so Theorem A is their (8) for general spin. The factor 1/S only multiplies a word of length L by S⁻ᴸ > 0.
- **Theorem B.** For a finite set of sites, each with its own spin, and H = −Σ_m (J¹_m S¹_m + J³_m S³_m) with finitely many couplings J ≥ 0 (S^i_m a product of powers of one-site spin components, so many-body couplings are allowed), at every positive temperature: the truncated correlations satisfy ⟨S¹_k ; S¹_l⟩ ≥ 0 and ⟨S¹_k ; S³_l⟩ ≤ 0, also for Schwinger (imaginary-time) functions. Hence ⟨S¹_k⟩ is nondecreasing in every J¹ and nonincreasing in every J³. Rotating about axis 1 gives the same with S² in place of S³.
- **Corollary C.** In the same setting ⟨S¹_k⟩ ≥ 0 and ⟨S³_k⟩ ≥ 0 for every product k over sites, repeated factors allowed. With Theorem B this gives the spin-S versions of Pearce and Monroe's (6) and (7).

**Scope.** Every spin, every positive temperature, finite systems only. Labels in [proof.md](proof.md): Theorem A and the two lemmas PROVED; Theorem B and Corollary C PROVED given Theorem A; the doubling reduction CITED.

## What is not claimed

Nothing about infinite volume or phase transitions, about strict positivity, about an entrywise-nonnegative basis of V_S ⊗ V_S itself, or about Heisenberg or other models with all three spin components coupled. No novelty or priority is claimed.

## How the proof goes

V_S ⊗ V_S is the space of degree-2S polynomials in four variables modulo multiples of one invariant quadratic, on which the four letters act as first-order differential operators (Lemma 1). So the trace of a word on V_S ⊗ V_S is its trace on degree 2S minus its trace on degree 2S − 2. In the monomial basis every matrix entry of a word is nonnegative, and multiplying by the square of one fixed variable never lowers a diagonal entry (Lemma 2), so the difference is ≥ 0. At S = 1/2 this is Benassi, Lees and Ueltschi's argument. Theorem B then follows by Ginibre's doubling, in the form Benassi, Lees and Ueltschi use in their Section 3, with Theorem A in place of their spin-1/2 lemma. See [proof.md](proof.md).

## Files

- [proof.md](proof.md): the proof, with labels.
- [lean/](lean/README.md): the Lean proof, what it covers and what it leaves out (finite systems at positive temperature; monotonicity as an order statement, not the derivative formula; not the remark that the sign in Theorem A cannot be dropped), and how to build it.
- `checks/`: exact and numerical checks. The word enumeration and Gibbs scripts do not use the polynomial model tested by `sym.py` and `symmat.py`.
  - `words.py`: exact integer traces of every word of length ≤ 12 at S = 1/2, 1, 3/2, 2. No negative trace (`words_L12.txt`; the shorter first run is `words_L10.txt`).
  - `symmat.py`: the trace identity of Lemma 1 and the inequality of Lemma 2 for every word of length 8 at S = 1/2 to 5/2. No mismatch and no violation (`symmat_L8.txt`).
  - `sym.py`: the same two checks on cyclic classes of words of length ≤ 6 (≤ 5 at S = 2), in pure-Python integers (`sym_L6.txt`). `sym_core.py` holds its definitions for `symmat.py`, so these two checks share code and are not fully independent.
  - `gibbs.py` and `gibbs_powers.py`: Theorem B computed directly from Gibbs states with standard spin matrices on systems of 1 to 3 sites, with random nonnegative couplings. Signs right up to rounding of about 3e-15 (`gibbs.txt`, `gibbs_powers.txt`). The seeds are fixed in the scripts.
  - `sign_literal.py`: at spin 1/2, the test word X₊Z₊X₋Z₋ has trace −16, while the same word with Pearce and Monroe's order of the x-difference has trace +16. This is why the order of the factors matters (`sign_literal.txt`).
- Odd-length words always have trace 0, so they do not test anything; see proof.md, section 5.

## Run the checks again

Needs Python 3 with NumPy. From the `checks` folder:

```
python words.py 12
python symmat.py 8
python sym.py 6
python gibbs.py
python gibbs_powers.py
python sign_literal.py
```

Compare the output with the matching `.txt` file. Run times printed in the output will differ. `words.py 12` goes through 4¹² ≈ 17 million words per spin.

## Background and credit

Pearce and Monroe (1979): the doubling reduction for the XY model, inequality (8) and the conjecture. Ginibre (1970): the duplicate-variable framework. Benassi, Lees and Ueltschi ([arXiv:1510.03215](https://arxiv.org/abs/1510.03215)): the spin-1/2 basis (their eq. 3.7 and Lemma 8) and the form of the reduction used in Section 4 of proof.md. Pearce, Phys. Lett. A 70, 117 (1979), proved a different general-spin result, a comparison with the Ising model, and records that general-spin Ginibre-type inequalities were still unproved. Gallavotti (1971) and Suzuki (1973) proved spin-1/2 inequalities of this kind. Earlier work and its limits are in [prior art](PRIOR-ART.md).

## Licence

To the extent the contributors hold licensable rights, the text here is licensed under CC BY 4.0 and the code under the Apache License 2.0. Third-party papers, quotations and citations are not relicensed: inequality (8) is reproduced as a formula from Pearce and Monroe (1979), with citation, their conjecture is paraphrased, and no other text, figure or code from any paper is reproduced beyond short cited phrases in the prior-art notes. The work is in progress and has not been peer reviewed by humans. No novelty or priority is claimed, and the licences do not restrict the scientific ideas as such.

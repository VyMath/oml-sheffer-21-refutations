# Refutation of Three 3-Variable Length-21 Sheffer-Stroke Candidates for Orthomodular Lattices

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25777425.svg)](https://doi.org/10.5281/zenodo.25777425)

This archive provides **Lean 4 kernel-verified refutations** of **3 of the 4** open 3-variable, length-21 Sheffer-stroke single-axiom candidates (`#1`, `#2`, and `#4` in `58-survivors`) left open by McCune, Padmanabhan, Rose, and Veroff (*Algebra Universalis* 52(4), 2005), together with a Lean 4 formal proof of **Acyclic Finite OMWAL Completeness** (showing that any finite orthomodular-weak-associative algebra satisfying `EQ1` whose induced relation `<` is acyclic — or any algebra where `<` is well-founded — is an orthomodular lattice).

## Summary of Formally Verified Results (`lean/MathProof/OMLSheffer21.lean`, 517 lines)
1. **Candidate `#1` refuted (`OMLSheffer21.cand1_not_single_axiom`):** Satisfied by the non-OML linear magma $f(x,y) = 81x + 111y \pmod{139}$ on $\mathbb{Z}_{139}$ (`B_SS` fails at $(1, 0)$).
2. **Candidate `#2` refuted (`OMLSheffer21.cand2_not_single_axiom`):** Satisfied by the non-OML linear magma $f(x,y) = 8x + y \pmod{13}$ on $\mathbb{Z}_{13}$ (`B_SS` fails at $(1, 0)$).
3. **Candidate `#4` refuted (`OMLSheffer21.cand4_not_single_axiom`):** Satisfied by the non-OML linear magma $f(x,y) = (b+1)x + by$ over $\mathbb{F}_8 = \mathbb{F}_2[b]/(b^3+b^2+1)$ (`B_SS` fails at $((1,0,0),(0,0,0))$).
4. **Well-Founded & Acyclic Finite OMWAL Completeness (`OMLSheffer21.OMWAL.eq1_no_three_cycle`, `wellFounded_eq1_trans`, `acyclic_finite_eq1_trans_and_isOML`):** Every OMWAL satisfying `EQ1` has no 3-cycle in `<`; if `<` is well-founded (in particular, if the algebra is finite and `<` is acyclic), then `≤` is transitive and the algebra is a genuine OML.

*Scope boundary:* Candidate `#3` (the remaining 3-variable length-21 survivor) and the 54 four-variable length-21 survivors are **left unresolved by this submission**. Additional Twee 2.6.1 equational reductions for Candidates `#50`/`#51` and `FamA`/`FamC4` are archived as external automated-theorem-prover logs in `certificates/twee_proofs/` and are **not** formalized in Lean 4.

## Key Documents
- [`RESULTS.md`](RESULTS.md) — Exact mathematical statements, constructions, Lean scope, and limitations.
- [`PRIOR_ART.md`](PRIOR_ART.md) — Multi-channel prior-art audit and originality classification.
- [`VERIFICATION.md`](VERIFICATION.md) — Clean-room Lean 4 verification results and `#print axioms` output.
- [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) — Step-by-step independent reproduction commands.
- [`CHANGELOG.md`](CHANGELOG.md) — Version history and disclosure timeline.
- [`AUTHORS.md`](AUTHORS.md) — Authorship and AI-assistance disclosure.
- [`SHA256SUMS`](SHA256SUMS) — Cryptographic digests of all source, proof, and log files.

## Quick Independent Verification
```bash
cd lean && lake exe cache get && lake build MathProof.OMLSheffer21
cd ../scripts && python3 verify.py
```

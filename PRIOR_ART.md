# Prior-Art Audit and Originality Record

Audit date: **2026-12-29 UTC**.

## Originality Classification Table

| Claim / Theorem | Category | Closest Prior Work | Source URL & Earliest Verifiable Date | Actual Incremental Contribution | Remaining Priority Risk |
|---|---|---|---|---|---|
| Refutation of 3-var length-21 Cand `#1` ($\mathbb{Z}_{139}$), `#2` ($\mathbb{Z}_{13}$), `#4` ($\mathbb{F}_8$), Lean 4 verified | **A / B** (Substantial novel partial resolution of 2005 problem) | McCune, Padmanabhan, Rose, Veroff (2005), leaving 58 length-21 survivors (4 with 3 variables) unresolved | https://www.cs.unm.edu/~mccune/papers/olsax/oml-ss.html (2005) | Lean 4 kernel-verified refutations of 3 of the 4 three-variable length-21 candidates (no earlier refutations located in searched channels through `2026-12-30 UTC`; global priority left undetermined); $\mathbb{Z}_{139}$ lies far beyond Mace2/Mace4 small-model bounds | Low–moderate: unpublished personal Mace4/Vampire runs or unindexed notes on `olsax` cannot be ruled out with 100% certainty |
| Acyclic Finite / Well-Founded OMWAL + `EQ1` Completeness (`OMLSheffer21.OMWAL`) | **B / D** (Clean structural theorem, Lean 4 formalized) | McCune et al. (2005) Sheffer-stroke OML axiomatization | Algebra Universalis 52(4), 2005 | Explicit Lean 4 formalization showing no 3-cycle in `<` and well-founded/acyclic finite transitivity implies `IsOML` | Low |
| Twee 2.6.1 equational reductions for `#50`, `#51`, `FamA`, `FamC4` | **B** (External ATP reduction; not Lean-verified) | McCune et al. (2005) `58-survivors` | https://www.cs.unm.edu/~mccune/papers/olsax/ (2005) | Collapses 58 candidates into 5 structural families and shows `#50`/`#51` derive `COMM` and `OMWAL` alone | Low; proofs archived as external Twee logs only |

## Search Coverage
Checked: McCune/Veroff `olsax` web archive (`mccune_au_v16.tex`, `oml-ss.html`, `58-survivors`), arXiv, Semantic Scholar, OpenAlex, zbMATH Open, Crossref, Zenodo, GitHub global code/repo search, MathOverflow, Metamath/Megill orthomodular lattice archives, Fitelson/Veroff/Kinyon literature references, `lefttosolve.com`, `the-omega-institute/trureturing`, `palomar-registry.org`, and `unsolvedmath.com`. No post-2005 refutation of Candidates `#1`, `#2`, or `#4` was found.

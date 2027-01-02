# Mathematical Results Statement

## Problem
W. McCune, R. Padmanabhan, M. A. Rose, and R. Veroff (*Algebra Universalis* 52(4), 2005, pp. 541–549) established a single Sheffer-stroke axiom of length 23 for orthomodular lattices (OML) and left open **58 survivor equations of length 21** (`58-survivors` in the `olsax` archive), of which **exactly 4** (`#1`, `#2`, `#3`, `#4`) use 3 variables. The question is which of these length-21 equations are single axioms for OML (defined by the MPRV Sheffer-stroke 3-basis `A_SS`, `B_SS`, `OM_SS`).

## Previous State of Knowledge
- McCune et al. (2005) verified that all 58 length-21 candidates hold in every OML and survived small finite-model elimination (Mace2/Mace4) as of 2005.
- No published refutation of any of the 4 three-variable length-21 candidates (`#1`–`#4`) was found in post-2005 literature or public archives (see [`PRIOR_ART.md`](PRIOR_ART.md)).

## Exact Theorems (Formally Verified in Lean 4)
Let a `ShefferMagma α` be a binary operation `op : α → α → α`, and let `IsOML M` denote the conjunction of the MPRV 3-basis (`A_SS`, `B_SS`, `OM_SS`) verbatim from McCune et al. (2005).

1. **Theorem 1 (`OMLSheffer21.cand1_not_single_axiom`):** There exists a finite `ShefferMagma (ZMod 139)` satisfying Candidate `#1` that does not satisfy `IsOML` (`B_SS` fails at `(1, 0)`). Hence Candidate `#1` is not a single axiom for OML.
2. **Theorem 2 (`OMLSheffer21.cand2_not_single_axiom`):** There exists a finite `ShefferMagma (ZMod 13)` satisfying Candidate `#2` that does not satisfy `IsOML` (`B_SS` fails at `(1, 0)`). Hence Candidate `#2` is not a single axiom for OML.
3. **Theorem 3 (`OMLSheffer21.cand4_not_single_axiom`):** There exists a finite `ShefferMagma GF8` (`|GF8| = 8`) satisfying Candidate `#4` that does not satisfy `IsOML` (`B_SS` fails at `((1,0,0), (0,0,0))`). Hence Candidate `#4` is not a single axiom for OML.
4. **Theorem 4 (`OMLSheffer21.OMWAL.eq1_no_three_cycle`, `wellFounded_eq1_trans`, `acyclic_finite_eq1_trans_and_isOML`):** Let `W` be an `OMWAL` (commutative Sheffer magma satisfying `INV`, `ONE`, `B_SS`, `OM_SS`, and `LUB`) additionally satisfying `EQ1`. Then:
   - `W.lt` contains no 3-cycle;
   - if `WellFounded W.lt`, then `W.le` is transitive and `W.toShefferMagma.IsOML`;
   - in particular, if `α` is finite and `W.lt` is acyclic (`Relation.Irreflexive (Relation.TransGen W.lt)`), then `W.le` is transitive and `W.toShefferMagma.IsOML`.

## Explicit Constructions
- **Candidate `#1`** (`f(f(f(v0,v2),v2),f(f(f(v2,v1),f(v0,v2)),f(f(v0,v0),v1))) = v2`): $f(x,y) = 81x + 111y \pmod{139}$ on $\mathbb{Z}_{139}$.
- **Candidate `#2`** (`f(f(f(v0,v2),v2),f(f(f(v1,v2),f(v0,v2)),f(v1,f(v0,v0)))) = v2`): $f(x,y) = 8x + y \pmod{13}$ on $\mathbb{Z}_{13}$.
- **Candidate `#4`** (`f(f(f(v0,v2),v2),f(f(v1,f(v0,v0)),f(f(v0,v2),f(v2,v1)))) = v2`): $f(x,y) = (b+1)x + by$ over $\mathbb{F}_8 = \mathbb{F}_2[b]/(b^3+b^2+1)$.

## Proof Mechanism
- **Countermodels:** Symbolic expansion of each length-21 equation over linear magmas $f(x,y) = ax + by$ in a commutative ring $R$ yields polynomial conditions $P_0(a,b) = 0, P_1(a,b) = 0, P_2(a,b) = 1$; exact resultant elimination yields prime divisors $139$ (Cand `#1`), $13$ (Cand `#2`), and $\mathbb{F}_8$ over $\mathbb{F}_2$ (Cand `#4`). In Lean 4, each identity is proved in $O(1)$ by commutative ring arithmetic (`ring` + `decide` on scalar coefficients) with zero brute-force enumeration and zero `native_decide`.
- **OMWAL Completeness:** Pure first-order/order-theoretic proof in Lean 4 using `EQ1`, orthocomplementation, and well-founded induction (`WellFounded.induction`).

## Formal Verification Scope
- **Fully Lean 4 kernel-verified (`lean/MathProof/OMLSheffer21.lean`, 517 lines):** Theorems 1, 2, 3, and 4 above (`0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
- **Not formalized in Lean 4 (external Twee 2.6.1 proof logs only):** Derivations in `certificates/twee_proofs/` showing that 4-variable Candidates `#50` and `#51` individually imply `COMM`, `INV`, `ONE`, `B_SS`, `OM_SS`, `LUB` (reducing their OML completeness to `OMWAL + EQ1 ⊢ TRANS`), and that `FamA + COMM ⊢ OML` and `FamC4 + COMM ⊢ OML`.

## Computational Evidence
- `scripts/verify.py` exhaustively evaluates Candidates `#1` (all $139^3 = 2{,}685{,}619$ triples via NumPy), `#2` (all $13^3 = 2{,}197$ triples), and `#4` (all $8^3 = 512$ triples) and checks the 23 archived Twee proof logs in `certificates/twee_proofs/`.

## Limitations
- Candidate `#3` (the remaining 3-variable length-21 candidate) is **left unresolved by this submission** (no published refutation or proof was located in our search through `2026-12-30 UTC`).
- The 54 four-variable length-21 candidates (including `#50` and `#51`) are **left unresolved by this submission** (whether `OMWAL + EQ1` admits an infinite or cyclic non-transitive model is left unresolved here).
- Twee proof logs in `certificates/twee_proofs/` are external ATP proofs not re-checked inside Lean 4.

## References
1. W. McCune, R. Padmanabhan, M. A. Rose, and R. Veroff, *Automated Discovery of Single Axioms for Ortholattices*, Algebra Universalis **52**(4) (2005), 541–549. Companion archive: https://www.cs.unm.edu/~mccune/papers/olsax/ and https://www.cs.unm.edu/~mccune/papers/olsax/oml-ss.html.

## Date of Public Disclosure
- Initial public GitHub release (`v1.0.0`): **2026-12-29 UTC** (see [`CHANGELOG.md`](CHANGELOG.md) for exact commit SHA, GitHub release timestamp, RFC 3161 timestamp, and Software Heritage archive status).

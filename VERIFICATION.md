# Independent Verification Record

## Lean 4 Clean-Room Verification
- **Toolchain:** `leanprover/lean4:v4.37.1` (Lake `5.0.0`)
- **Mathlib4 revision:** pinned in `lean/lake-manifest.json` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`)
- **Isolated clean-room build:** Rebuilt `MathProof.OMLSheffer21` from scratch with zero precompiled `MathProof/*.olean` files. Full log archived in [`verification/cleanroom_lean_build.log`](verification/cleanroom_lean_build.log).
- **Forbidden-token scan:** Zero occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, or `implemented_by` in executable code.
- **Definition fidelity:** `A_SS`, `B_SS`, `OM_SS`, and `Cand1`–`Cand4` were independently audited character-for-character against `mccune_au_v16.tex` (lines 238–251) and `58-survivors` (lines 1–4).

### `#print axioms` Results
- `OMLSheffer21.cand1_not_single_axiom`: `[propext, Classical.choice, Quot.sound]`
- `OMLSheffer21.cand2_not_single_axiom`: `[propext, Classical.choice, Quot.sound]`
- `OMLSheffer21.cand4_not_single_axiom`: `[propext, Classical.choice, Quot.sound]`
- `OMLSheffer21.OMWAL.eq1_no_three_cycle`: `[propext]`
- `OMLSheffer21.OMWAL.wellFounded_eq1_trans`: `[propext, Classical.choice, Quot.sound]`
- `OMLSheffer21.OMWAL.acyclic_finite_eq1_trans_and_isOML`: `[propext, Classical.choice, Quot.sound]`

## Independent Python & Archive Verification
- Executed `scripts/verify.py` (log in [`verification/verify_py.log`](verification/verify_py.log)):
  - Cand `#1`: exact symbolic ring check + exhaustive check on all $139^3 = 2{,}685{,}619$ triples of $\mathbb{Z}_{139}$.
  - Cand `#2`: exact symbolic ring check + exhaustive check on all $13^3 = 2{,}197$ triples of $\mathbb{Z}_{13}$.
  - Cand `#4`: exhaustive check on all $8^3 = 512$ triples of $\mathbb{F}_8$.
  - Verified presence and `Unsatisfiable` markers of all 23 archived Twee proof logs in `certificates/twee_proofs/`.

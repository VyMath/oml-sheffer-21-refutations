# Reproducibility Guide

## 1. Clean-Room Lean 4 Verification
Requires `elan` / Lean 4 (`lean-toolchain` pins `leanprover/lean4:v4.37.1`):
```bash
git clone https://github.com/VyMath/oml-sheffer-21-refutations.git
cd oml-sheffer-21-refutations/lean
lake exe cache get
lake build MathProof.OMLSheffer21
lake env lean --stdin << 'LEAN'
import MathProof.OMLSheffer21
#print axioms OMLSheffer21.cand1_not_single_axiom
#print axioms OMLSheffer21.cand2_not_single_axiom
#print axioms OMLSheffer21.cand4_not_single_axiom
#print axioms OMLSheffer21.OMWAL.eq1_no_three_cycle
#print axioms OMLSheffer21.OMWAL.wellFounded_eq1_trans
#print axioms OMLSheffer21.OMWAL.acyclic_finite_eq1_trans_and_isOML
LEAN
```

## 2. Independent Python Countermodel & Certificate Verification
```bash
cd ../scripts
python3 verify.py
```

## 3. Checksum Verification
```bash
cd ..
sha256sum -c SHA256SUMS
```

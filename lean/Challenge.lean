module

public import Mathlib.Order.WellFounded
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Finite.Defs

public section

/-!
# Refutation of Three 3-Variable Length-21 Sheffer-Stroke OML Candidates and Acyclic Finite OMWAL Completeness

This file states the exact mathematical claims for our results on the open problem of
W. McCune, R. Padmanabhan, M. A. Rose, and R. Veroff (*Algebra Universalis* 52(4), 2005,
pp. 541–549; companion archive `https://www.cs.unm.edu/~mccune/papers/olsax/`) concerning
length-21 single axioms in terms of the Sheffer stroke (`|`, written `op`) for orthomodular
lattices (`OML`).

MPRV (2005) proved that the 3-basis `{A_SS, B_SS, OM_SS}` is definitionally equivalent to
standard join/meet/complement orthomodular lattices, found a length-23 single axiom, and
left open 58 length-21 survivor identities (`58-survivors`), of which exactly four (`#1`–`#4`)
use three variables.

## Principal Claims Compared by Palomar
1. **Candidates `#1`, `#2`, `#4` are not single axioms for OML** (`cand1_not_single_axiom`,
   `cand2_not_single_axiom`, `cand4_not_single_axiom`): each admits a non-OML Sheffer magma
   model (witnessed in `Solution` by explicit finite linear magmas over `ZMod 139`,
   `ZMod 13`, and `GF(8)`).
2. **Well-Founded and Acyclic Finite OMWAL Completeness** (`OMWAL.eq1_no_three_cycle`,
   `OMWAL.wellFounded_eq1_trans`, `OMWAL.acyclic_finite_eq1_trans_and_isOML`): in any
   orthomodular weakly associative lattice (`OMWAL`) satisfying conditional orthomodular
   absorption `EQ1`, the induced strict relation `<` has no directed 3-cycle, and whenever
   `<` is well-founded (in particular, when the carrier is finite and `<` is acyclic), `≤`
   is transitive and the algebra satisfies `IsOML`.

## Scope and Open Problems
- Candidate `#3` (the remaining 3-variable length-21 survivor) and the 54 four-variable
  length-21 survivors are left unresolved by this submission.
- External Twee 2.6.1 equational reductions archived in `certificates/twee_proofs/` are not
  formalized in Lean and are excluded from this specification.
-/

namespace OMLSheffer21

/-- A magma equipped with a single binary Sheffer-stroke operation `op`. -/
structure ShefferMagma (α : Type*) where
  op : α → α → α

namespace ShefferMagma

variable {α : Type*}

/-- Derived unary orthocomplementation `x' := x | x`. -/
@[expose] def compl (M : ShefferMagma α) (x : α) : α := M.op x x

/-- Derived meet `x ∧ y := (x | y)'`. -/
@[expose] def meet (M : ShefferMagma α) (x y : α) : α := M.compl (M.op x y)

/-- Derived join `x ∨ y := x' | y'`. -/
@[expose] def join (M : ShefferMagma α) (x y : α) : α := M.op (M.compl x) (M.compl y)

/-- Derived order relation `x ≤ y ↔ x ∧ y = x`. -/
@[expose] def le (M : ShefferMagma α) (x y : α) : Prop := M.meet x y = x

/-- Strict order relation `x < y ↔ x ≤ y ∧ x ≠ y`. -/
@[expose] def lt (M : ShefferMagma α) (x y : α) : Prop := M.le x y ∧ x ≠ y

/-- MPRV (2005) axiom `A_SS` (`\hat{A}`): `x | ((y | z) | (y | z)) = y | ((x | z) | (x | z))`. -/
@[expose] def A_SS (M : ShefferMagma α) : Prop :=
  ∀ x y z : α, M.op x (M.op (M.op y z) (M.op y z)) = M.op y (M.op (M.op x z) (M.op x z))

/-- MPRV (2005) axiom `B_SS` (`\hat{B}`): `(x | x) | (x | y) = x`. -/
@[expose] def B_SS (M : ShefferMagma α) : Prop :=
  ∀ x y : α, M.op (M.op x x) (M.op x y) = x

/-- MPRV (2005) axiom `OM_SS` (`\hat{OM}`): `x | (x | (x | y)) = x | y`. -/
@[expose] def OM_SS (M : ShefferMagma α) : Prop :=
  ∀ x y : α, M.op x (M.op x (M.op x y)) = M.op x y

/-- Standard 3-basis for Sheffer-stroke orthomodular lattices (McCune et al., 2005). -/
@[expose] def IsOML (M : ShefferMagma α) : Prop :=
  M.A_SS ∧ M.B_SS ∧ M.OM_SS

/-- Candidate `#1` from MPRV (2005) `58-survivors` (line 1):
    `f(f(f(v0,v2),v2),f(f(f(v2,v1),f(v0,v2)),f(f(v0,v0),v1))) = v2`. -/
@[expose] def Cand1 (M : ShefferMagma α) : Prop :=
  ∀ v0 v1 v2 : α,
    M.op (M.op (M.op v0 v2) v2)
      (M.op (M.op (M.op v2 v1) (M.op v0 v2)) (M.op (M.op v0 v0) v1)) = v2

/-- Candidate `#2` from MPRV (2005) `58-survivors` (line 2):
    `f(f(f(v0,v2),v2),f(f(f(v1,v2),f(v0,v2)),f(v1,f(v0,v0)))) = v2`. -/
@[expose] def Cand2 (M : ShefferMagma α) : Prop :=
  ∀ v0 v1 v2 : α,
    M.op (M.op (M.op v0 v2) v2)
      (M.op (M.op (M.op v1 v2) (M.op v0 v2)) (M.op v1 (M.op v0 v0))) = v2

/-- Candidate `#3` from MPRV (2005) `58-survivors` (line 3, still open):
    `f(f(f(v0,v2),v2),f(f(v1,f(v0,v0)),f(f(v2,v1),f(v2,v0)))) = v2`. -/
@[expose] def Cand3 (M : ShefferMagma α) : Prop :=
  ∀ v0 v1 v2 : α,
    M.op (M.op (M.op v0 v2) v2)
      (M.op (M.op v1 (M.op v0 v0)) (M.op (M.op v2 v1) (M.op v2 v0))) = v2

/-- Candidate `#4` from MPRV (2005) `58-survivors` (line 4):
    `f(f(f(v0,v2),v2),f(f(v1,f(v0,v0)),f(f(v0,v2),f(v2,v1)))) = v2`. -/
@[expose] def Cand4 (M : ShefferMagma α) : Prop :=
  ∀ v0 v1 v2 : α,
    M.op (M.op (M.op v0 v2) v2)
      (M.op (M.op v1 (M.op v0 v0)) (M.op (M.op v0 v2) (M.op v2 v1))) = v2

end ShefferMagma

/-- Candidate `#1` of MPRV (2005) `58-survivors` is not a single axiom for orthomodular lattices:
    there exists a Sheffer magma satisfying `Cand1` that fails `IsOML`. -/
theorem cand1_not_single_axiom :
    ∃ (α : Type) (M : ShefferMagma α), M.Cand1 ∧ ¬ M.IsOML := by
  sorry

/-- Candidate `#2` of MPRV (2005) `58-survivors` is not a single axiom for orthomodular lattices:
    there exists a Sheffer magma satisfying `Cand2` that fails `IsOML`. -/
theorem cand2_not_single_axiom :
    ∃ (α : Type) (M : ShefferMagma α), M.Cand2 ∧ ¬ M.IsOML := by
  sorry

/-- Candidate `#4` of MPRV (2005) `58-survivors` is not a single axiom for orthomodular lattices:
    there exists a Sheffer magma satisfying `Cand4` that fails `IsOML`. -/
theorem cand4_not_single_axiom :
    ∃ (α : Type) (M : ShefferMagma α), M.Cand4 ∧ ¬ M.IsOML := by
  sorry

/-- An orthomodular weakly associative lattice (`OMWAL`) in Sheffer-stroke form:
    a commutative Sheffer magma with a top element satisfying double-negation involution `inv`,
    constant orthocomplement stroke `one`, `B_SS`, `OM_SS`, and the least-upper-bound law `lub`,
    without assuming transitivity of `≤`. -/
structure OMWAL (α : Type*) extends ShefferMagma α where
  top : α
  comm : ∀ x y : α, op x y = op y x
  inv : ∀ x : α, toShefferMagma.compl (toShefferMagma.compl x) = x
  one : ∀ x : α, op x (toShefferMagma.compl x) = top
  b_ss : toShefferMagma.B_SS
  om_ss : toShefferMagma.OM_SS
  lub : ∀ p q x : α, toShefferMagma.le p x → toShefferMagma.le q x →
    toShefferMagma.le (toShefferMagma.join p q) x

namespace OMWAL

variable {α : Type*} (W : OMWAL α)

/-- Bottom element `0 := 1'`. -/
@[expose] def bot : α := W.compl W.top

/-- Conditional orthomodular absorption `EQ1`:
    `a ≤ b → b ≤ c → (b ∧ a') ∨ (c ∧ a) = b`. -/
@[expose] def EQ1 : Prop :=
  ∀ a b c : α, W.le a b → W.le b c →
    W.join (W.meet b (W.compl a)) (W.meet c a) = b

/-- In any `OMWAL` satisfying `EQ1`, the strict relation `<` contains no directed 3-cycle. -/
theorem eq1_no_three_cycle (heq1 : W.EQ1) {a b c : α}
    (hab : W.lt a b) (hbc : W.lt b c) : ¬ W.lt c a := by
  sorry

/-- Every well-founded `OMWAL` satisfying `EQ1` has a transitive order relation `≤`. -/
theorem wellFounded_eq1_trans (hwf : WellFounded W.lt) (heq1 : W.EQ1) :
    ∀ a b c : α, W.le a b → W.le b c → W.le a c := by
  sorry

/-- Every finite `OMWAL` satisfying `EQ1` whose strict relation `<` is acyclic
    (`∀ x, ¬ Relation.TransGen W.lt x x`) has transitive `≤` and is a Sheffer-stroke
    orthomodular lattice (`IsOML`). -/
theorem acyclic_finite_eq1_trans_and_isOML [Finite α]
    (hacyc : ∀ x : α, ¬ Relation.TransGen W.lt x x) (heq1 : W.EQ1) :
    (∀ a b c : α, W.le a b → W.le b c → W.le a c) ∧ W.toShefferMagma.IsOML := by
  sorry

end OMWAL

end OMLSheffer21

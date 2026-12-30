module

public import Mathlib.Order.WellFounded
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

public section

/-!
# Length-21 Three-Variable Sheffer-Stroke OML Axioms and Acyclic Finite OMWAL Completeness

This file formalizes our core results on the open problem of McCune, Padmanabhan, Rose, and Veroff
(*Algebra Universalis* 52(4), 2005, 541–549) concerning length-21 single Sheffer-stroke axioms for
orthomodular lattices (`OML`):

1. **Exact MPRV (2005) definitions**: `ShefferMagma`, the standard 3-basis (`A_SS`, `B_SS`, `OM_SS`)
   for Sheffer-stroke OMLs, and the four 3-variable length-21 candidates (`Cand1`–`Cand4` from
   `58-survivors`).
2. **Formal refutation of 3 of the 4 three-variable length-21 candidates** (`#1`, `#2`, `#4`) via
   algebraic linear countermodels over `ZMod 139`, `ZMod 13`, and `GF(8) = 𝔽₂[b]/(b³ + b² + 1)`,
   each verified in O(1) by ring arithmetic without `native_decide` or brute force.
3. **Acyclic Finite (and Well-Founded) OMWAL Completeness Theorem**:
   In any orthomodular weakly associative lattice (`OMWAL`) satisfying conditional orthomodular
   absorption `EQ1`:
   - `EQ1` forbids directed 3-cycles (`a < b < c < a`);
   - every well-founded OMWAL satisfying `EQ1` is transitive;
   - every acyclic finite OMWAL satisfying `EQ1` is transitive and therefore a full Sheffer-stroke
     orthomodular lattice (`IsOML`).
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

/-- Axiom `A_SS` (`\hat{A}`): `x | ((y | z) | (y | z)) = y | ((x | z) | (x | z))`. -/
@[expose] def A_SS (M : ShefferMagma α) : Prop :=
  ∀ x y z : α, M.op x (M.op (M.op y z) (M.op y z)) = M.op y (M.op (M.op x z) (M.op x z))

/-- Axiom `B_SS` (`\hat{B}`): `(x | x) | (x | y) = x`. -/
@[expose] def B_SS (M : ShefferMagma α) : Prop :=
  ∀ x y : α, M.op (M.op x x) (M.op x y) = x

/-- Axiom `OM_SS` (`\hat{OM}`): `x | (x | (x | y)) = x | y`. -/
@[expose] def OM_SS (M : ShefferMagma α) : Prop :=
  ∀ x y : α, M.op x (M.op x (M.op x y)) = M.op x y

/-- Standard 3-basis for Sheffer-stroke orthomodular lattices (MPRV 2005). -/
@[expose] def IsOML (M : ShefferMagma α) : Prop :=
  M.A_SS ∧ M.B_SS ∧ M.OM_SS

/-- Candidate `#1` from MPRV (2005) `58-survivors`:
    `f(f(f(v0,v2),v2),f(f(f(v2,v1),f(v0,v2)),f(f(v0,v0),v1))) = v2`. -/
@[expose] def Cand1 (M : ShefferMagma α) : Prop :=
  ∀ v0 v1 v2 : α,
    M.op (M.op (M.op v0 v2) v2)
      (M.op (M.op (M.op v2 v1) (M.op v0 v2)) (M.op (M.op v0 v0) v1)) = v2

/-- Candidate `#2` from MPRV (2005) `58-survivors`:
    `f(f(f(v0,v2),v2),f(f(f(v1,v2),f(v0,v2)),f(v1,f(v0,v0)))) = v2`. -/
@[expose] def Cand2 (M : ShefferMagma α) : Prop :=
  ∀ v0 v1 v2 : α,
    M.op (M.op (M.op v0 v2) v2)
      (M.op (M.op (M.op v1 v2) (M.op v0 v2)) (M.op v1 (M.op v0 v0))) = v2

/-- Candidate `#3` from MPRV (2005) `58-survivors`:
    `f(f(f(v0,v2),v2),f(f(v1,f(v0,v0)),f(f(v2,v1),f(v2,v0)))) = v2`. -/
@[expose] def Cand3 (M : ShefferMagma α) : Prop :=
  ∀ v0 v1 v2 : α,
    M.op (M.op (M.op v0 v2) v2)
      (M.op (M.op v1 (M.op v0 v0)) (M.op (M.op v2 v1) (M.op v2 v0))) = v2

/-- Candidate `#4` from MPRV (2005) `58-survivors`:
    `f(f(f(v0,v2),v2),f(f(v1,f(v0,v0)),f(f(v0,v2),f(v2,v1)))) = v2`. -/
@[expose] def Cand4 (M : ShefferMagma α) : Prop :=
  ∀ v0 v1 v2 : α,
    M.op (M.op (M.op v0 v2) v2)
      (M.op (M.op v1 (M.op v0 v0)) (M.op (M.op v0 v2) (M.op v2 v1))) = v2

end ShefferMagma

/-!
## Part 1: Algebraic Refutation of Candidates `#1`, `#2`, and `#4`
-/

/-- Linear magma `f(x, y) = a * x + b * y` over a commutative ring `R`. -/
private def linearMagma {R : Type*} [CommRing R] (a b : R) : ShefferMagma R where
  op x y := a * x + b * y

private lemma cand1_of_linear {R : Type*} [CommRing R] {a b : R}
    (h0 : a ^ 3 + 2 * a ^ 2 * b ^ 2 + a * b ^ 3 = 0)
    (h1 : a ^ 2 * b ^ 2 + b ^ 3 = 0)
    (h2 : a ^ 3 * b + a ^ 2 * b + a * b ^ 3 + a * b = 1) :
    (linearMagma a b).Cand1 := by
  intro v0 v1 v2
  dsimp [linearMagma]
  calc
    a * (a * (a * v0 + b * v2) + b * v2) +
        b * (a * (a * (a * v2 + b * v1) + b * (a * v0 + b * v2)) +
          b * (a * (a * v0 + b * v0) + b * v1))
      = (a ^ 3 + 2 * a ^ 2 * b ^ 2 + a * b ^ 3) * v0 +
        (a ^ 2 * b ^ 2 + b ^ 3) * v1 +
        (a ^ 3 * b + a ^ 2 * b + a * b ^ 3 + a * b) * v2 := by ring
    _ = 0 * v0 + 0 * v1 + 1 * v2 := by rw [h0, h1, h2]
    _ = v2 := by ring

private lemma cand2_of_linear {R : Type*} [CommRing R] {a b : R}
    (h0 : a ^ 3 + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4 = 0)
    (h1 : a ^ 3 * b + a * b ^ 2 = 0)
    (h2 : a ^ 2 * b ^ 2 + a ^ 2 * b + a * b ^ 3 + a * b = 1) :
    (linearMagma a b).Cand2 := by
  intro v0 v1 v2
  dsimp [linearMagma]
  calc
    a * (a * (a * v0 + b * v2) + b * v2) +
        b * (a * (a * (a * v1 + b * v2) + b * (a * v0 + b * v2)) +
          b * (a * v1 + b * (a * v0 + b * v0)))
      = (a ^ 3 + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) * v0 +
        (a ^ 3 * b + a * b ^ 2) * v1 +
        (a ^ 2 * b ^ 2 + a ^ 2 * b + a * b ^ 3 + a * b) * v2 := by ring
    _ = 0 * v0 + 0 * v1 + 1 * v2 := by rw [h0, h1, h2]
    _ = v2 := by ring

/-- Countermodel to Candidate `#1`: `f(x, y) = 81*x + 111*y` on `ZMod 139`. -/
private def cand1Countermodel : ShefferMagma (ZMod 139) := linearMagma 81 111

private theorem cand1Countermodel_satisfies : cand1Countermodel.Cand1 :=
  cand1_of_linear (by decide) (by decide) (by decide)

private theorem cand1Countermodel_not_B_SS : ¬ cand1Countermodel.B_SS := by
  intro h
  have h10 := h 1 0
  dsimp [cand1Countermodel, linearMagma] at h10
  revert h10
  decide

private theorem cand1Countermodel_not_isOML : ¬ cand1Countermodel.IsOML :=
  fun h => cand1Countermodel_not_B_SS h.2.1

/-- Candidate `#1` is NOT a single axiom for orthomodular lattices. -/
theorem cand1_not_single_axiom :
    ∃ (α : Type) (M : ShefferMagma α), M.Cand1 ∧ ¬ M.IsOML :=
  ⟨ZMod 139, cand1Countermodel, cand1Countermodel_satisfies, cand1Countermodel_not_isOML⟩

/-- Countermodel to Candidate `#2`: `f(x, y) = 8*x + y` on `ZMod 13`. -/
private def cand2Countermodel : ShefferMagma (ZMod 13) := linearMagma 8 1

private theorem cand2Countermodel_satisfies : cand2Countermodel.Cand2 :=
  cand2_of_linear (by decide) (by decide) (by decide)

private theorem cand2Countermodel_not_B_SS : ¬ cand2Countermodel.B_SS := by
  intro h
  have h10 := h 1 0
  dsimp [cand2Countermodel, linearMagma] at h10
  revert h10
  decide

private theorem cand2Countermodel_not_isOML : ¬ cand2Countermodel.IsOML :=
  fun h => cand2Countermodel_not_B_SS h.2.1

/-- Candidate `#2` is NOT a single axiom for orthomodular lattices. -/
theorem cand2_not_single_axiom :
    ∃ (α : Type) (M : ShefferMagma α), M.Cand2 ∧ ¬ M.IsOML :=
  ⟨ZMod 13, cand2Countermodel, cand2Countermodel_satisfies, cand2Countermodel_not_isOML⟩

/-- Elements of `GF(8) ≅ 𝔽₂[b]/(b³ + b² + 1)` represented by coordinates `(c0, c1, c2)`
    corresponding to `c0 + c1·b + c2·b²`. -/
private abbrev GF8 := ZMod 2 × ZMod 2 × ZMod 2

/-- Countermodel to Candidate `#4` on `GF(8)`: `f(x, y) = (b + 1)·x + b·y` in `𝔽₂[b]/(b³ + b² + 1)`.
    In basis `(1, b, b²)`:
    - `b · (x0, x1, x2) = (x2, x0, x1 + x2)` (since `b³ = b² + 1`),
    - `(b + 1) · (x0, x1, x2) = (x0 + x2, x0 + x1, x1)` (since `2 = 0`). -/
private def cand4Countermodel : ShefferMagma GF8 where
  op x y := (x.1 + x.2.2 + y.2.2, x.1 + x.2.1 + y.1, x.2.1 + y.2.1 + y.2.2)

private theorem cand4Countermodel_satisfies : cand4Countermodel.Cand4 := by
  rintro ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩ ⟨z0, z1, z2⟩
  dsimp [cand4Countermodel]
  simp only [Prod.mk.injEq]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h3 : (3 : ZMod 2) = 1 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  have h5 : (5 : ZMod 2) = 1 := by decide
  have h6 : (6 : ZMod 2) = 0 := by decide
  have h8 : (8 : ZMod 2) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · ring_nf; simp only [h2, h4, h5, h6]; ring
  · ring_nf; simp only [h2, h3, h4, h6, h8]; ring
  · ring_nf; simp only [h4, h5, h6, h8]; ring

private theorem cand4Countermodel_not_B_SS : ¬ cand4Countermodel.B_SS := by
  intro h
  have h10 := h (1, 0, 0) (0, 0, 0)
  dsimp [cand4Countermodel] at h10
  revert h10
  decide

private theorem cand4Countermodel_not_isOML : ¬ cand4Countermodel.IsOML :=
  fun h => cand4Countermodel_not_B_SS h.2.1

/-- Candidate `#4` is NOT a single axiom for orthomodular lattices. -/
theorem cand4_not_single_axiom :
    ∃ (α : Type) (M : ShefferMagma α), M.Cand4 ∧ ¬ M.IsOML :=
  ⟨GF8, cand4Countermodel, cand4Countermodel_satisfies, cand4Countermodel_not_isOML⟩

/-!
## Part 2: Orthomodular Weakly Associative Lattices (`OMWAL`) and Acyclic Finite Completeness
-/

/-- An orthomodular weakly associative lattice (`OMWAL`) in Sheffer-stroke form:
    commutative `B_SS + OM_SS + INV + ONE + LUB`, i.e., everything derived from
    length-21 Candidates `#50` and `#51` except transitivity of `≤`. -/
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

/-- Conditional orthomodular absorption `EQ1` (instantiation of `FamE` / `#50` / `#51` at `q = 0`):
    `a ≤ b → b ≤ c → (b ∧ a') ∨ (c ∧ a) = b`. -/
@[expose] def EQ1 : Prop :=
  ∀ a b c : α, W.le a b → W.le b c →
    W.join (W.meet b (W.compl a)) (W.meet c a) = b

lemma meet_comm (x y : α) : W.meet x y = W.meet y x := by
  dsimp [ShefferMagma.meet]
  rw [W.comm]

lemma join_comm (x y : α) : W.join x y = W.join y x := by
  dsimp [ShefferMagma.join]
  rw [W.comm]

lemma compl_meet (x y : α) : W.compl (W.meet x y) = W.op x y :=
  W.inv (W.op x y)

lemma compl_join (x y : α) : W.compl (W.join x y) = W.meet (W.compl x) (W.compl y) :=
  rfl

lemma op_eq_compl_meet (x y : α) : W.op x y = W.compl (W.meet x y) :=
  (W.compl_meet x y).symm

lemma le_iff_op (x y : α) : W.le x y ↔ W.op x y = W.compl x := by
  constructor
  · intro h
    calc W.op x y = W.compl (W.meet x y) := W.op_eq_compl_meet x y
    _ = W.compl x := congrArg W.compl h
  · intro h
    dsimp [ShefferMagma.le, ShefferMagma.meet]
    rw [h, W.inv]

lemma le_iff_join (x y : α) : W.le x y ↔ W.join x y = y := by
  constructor
  · intro h
    have hop : W.op x y = W.compl x := (W.le_iff_op x y).mp h
    calc W.join x y = W.op (W.compl x) (W.compl y) := rfl
    _ = W.op (W.compl y) (W.compl x) := W.comm _ _
    _ = W.op (W.compl y) (W.op x y) := by rw [hop]
    _ = W.op (W.compl y) (W.op y x) := by rw [W.comm x y]
    _ = y := W.b_ss y x
  · intro h
    rw [W.le_iff_op]
    have hb := W.b_ss (W.compl x) (W.compl y)
    change W.op (W.compl (W.compl x)) (W.join x y) = W.compl x at hb
    rw [W.inv, h] at hb
    exact hb

lemma le_iff_compl (x y : α) : W.le x y ↔ W.le (W.compl y) (W.compl x) := by
  rw [W.le_iff_join]
  constructor
  · intro h
    calc W.meet (W.compl y) (W.compl x)
      = W.meet (W.compl x) (W.compl y) := W.meet_comm _ _
    _ = W.compl (W.join x y) := rfl
    _ = W.compl y := congrArg W.compl h
  · intro h
    have h1 : W.compl (W.join x y) = W.compl y := by
      calc W.compl (W.join x y) = W.meet (W.compl x) (W.compl y) := rfl
      _ = W.meet (W.compl y) (W.compl x) := W.meet_comm _ _
      _ = W.compl y := h
    calc W.join x y = W.compl (W.compl (W.join x y)) := (W.inv _).symm
    _ = W.compl (W.compl y) := congrArg W.compl h1
    _ = y := W.inv y

lemma le_refl (x : α) : W.le x x := W.inv x

lemma le_antisymm {x y : α} (hxy : W.le x y) (hyx : W.le y x) : x = y := by
  calc x = W.meet x y := hxy.symm
  _ = W.meet y x := W.meet_comm x y
  _ = y := hyx

lemma meet_le_left (x y : α) : W.le (W.meet x y) x := by
  rw [W.le_iff_join, W.join_comm]
  change W.op (W.compl x) (W.compl (W.meet x y)) = x
  rw [W.compl_meet]
  exact W.b_ss x y

lemma meet_le_right (x y : α) : W.le (W.meet x y) y := by
  rw [W.meet_comm]
  exact W.meet_le_left y x

lemma le_join_left (x y : α) : W.le x (W.join x y) := by
  rw [W.le_iff_compl, W.compl_join]
  exact W.meet_le_left (W.compl x) (W.compl y)

lemma le_join_right (x y : α) : W.le y (W.join x y) := by
  rw [W.join_comm]
  exact W.le_join_left y x

lemma glb {x p q : α} (hp : W.le x p) (hq : W.le x q) : W.le x (W.meet p q) := by
  have hp' : W.le (W.compl p) (W.compl x) := (W.le_iff_compl x p).mp hp
  have hq' : W.le (W.compl q) (W.compl x) := (W.le_iff_compl x q).mp hq
  have hjoin : W.le (W.join (W.compl p) (W.compl q)) (W.compl x) := W.lub _ _ _ hp' hq'
  have hcm : W.join (W.compl p) (W.compl q) = W.compl (W.meet p q) := by
    dsimp [ShefferMagma.join]
    rw [W.inv, W.inv, W.compl_meet]
  rw [hcm] at hjoin
  exact (W.le_iff_compl x (W.meet p q)).mpr hjoin

lemma meet_compl_self (x : α) : W.meet x (W.compl x) = W.bot := by
  dsimp [ShefferMagma.meet, bot]
  rw [W.one]

lemma le_top (x : α) : W.le x W.top := by
  rw [W.le_iff_op]
  have hb := W.b_ss (W.compl x) (W.compl (W.compl x))
  change W.op (W.compl (W.compl x)) (W.op (W.compl x) (W.compl (W.compl x))) = W.compl x at hb
  rw [W.inv, W.comm (W.compl x) x, W.one] at hb
  exact hb

lemma bot_le (x : α) : W.le W.bot x := by
  rw [W.le_iff_compl]
  dsimp [bot]
  rw [W.inv]
  exact W.le_top (W.compl x)

lemma join_bot (x : α) : W.join x W.bot = x := by
  rw [W.join_comm]
  exact (W.le_iff_join W.bot x).mp (W.bot_le x)

/-- Orthomodular law in meet form: `a ≤ b → b ∧ (b ∧ a')' = a`. -/
lemma oml_meet {a b : α} (hab : W.le a b) : W.meet b (W.compl (W.meet b (W.compl a))) = a := by
  have hba : W.op b a = W.compl a := by
    rw [W.comm]
    exact (W.le_iff_op a b).mp hab
  have hom := W.om_ss b a
  rw [hba] at hom
  have h1 : W.op b (W.compl (W.meet b (W.compl a))) = W.compl a := by
    rw [W.compl_meet]
    exact hom
  change W.compl (W.op b (W.compl (W.meet b (W.compl a)))) = a
  rw [h1, W.inv]

/-- Orthomodular law in join form: `a ≤ b → a ∨ (b ∧ a') = b`. -/
lemma oml_join {a b : α} (hab : W.le a b) : W.join a (W.meet b (W.compl a)) = b := by
  have hba' : W.le (W.compl b) (W.compl a) := (W.le_iff_compl a b).mp hab
  have hm := W.oml_meet hba'
  rw [W.inv] at hm
  have hcomm : W.meet (W.compl a) b = W.meet b (W.compl a) := W.meet_comm _ _
  rw [hcomm] at hm
  have h2 : W.compl (W.join a (W.meet b (W.compl a))) = W.compl b := by
    rw [W.compl_join]
    exact hm
  calc W.join a (W.meet b (W.compl a))
    = W.compl (W.compl (W.join a (W.meet b (W.compl a)))) := (W.inv _).symm
  _ = W.compl (W.compl b) := congrArg W.compl h2
  _ = b := W.inv b

/-- In any OMWAL, `0 < a ≤ b` implies `¬ (b ≤ a')`. -/
lemma not_le_compl_of_ne_bot {a b : α} (ha : a ≠ W.bot) (hab : W.le a b) :
    ¬ W.le b (W.compl a) := by
  intro hba'
  have hm := W.oml_meet hab
  have heq : W.meet b (W.compl a) = b := hba'
  rw [heq, W.meet_compl_self] at hm
  exact ha hm.symm

/-- If `0 < w < a`, then `g := a ∧ w'` satisfies `0 < g < a`. -/
lemma oml_lt_diff {w a : α} (hw0 : w ≠ W.bot) (hwa : W.lt w a) :
    W.lt (W.meet a (W.compl w)) a ∧ W.meet a (W.compl w) ≠ W.bot := by
  refine ⟨⟨W.meet_le_left a (W.compl w), ?_⟩, ?_⟩
  · intro heq
    have hm := W.oml_meet hwa.1
    rw [heq, W.meet_compl_self] at hm
    exact hw0 hm.symm
  · intro h0
    have hj := W.oml_join hwa.1
    rw [h0, W.join_bot] at hj
    exact hwa.2 hj

/-- **(i) `EQ1` forbids directed 3-cycles**: even `a ≤ b ≤ c ≤ a` collapses to `a = b = c`. -/
theorem eq1_three_cycle_eq (heq1 : W.EQ1) {a b c : α}
    (hab : W.le a b) (hbc : W.le b c) (hca : W.le c a) : a = b ∧ b = c := by
  have h1 := heq1 a b c hab hbc
  have hca_eq : W.meet c a = c := hca
  rw [hca_eq] at h1
  have hcb : W.le c b := by
    rw [← h1]
    exact W.le_join_right (W.meet b (W.compl a)) c
  have hbc_eq : b = c := W.le_antisymm hbc hcb
  subst hbc_eq
  exact ⟨W.le_antisymm hab hca, rfl⟩

/-- **(i) `EQ1` forbids strict directed 3-cycles `a < b < c < a`.** -/
theorem eq1_no_three_cycle (heq1 : W.EQ1) {a b c : α}
    (hab : W.lt a b) (hbc : W.lt b c) : ¬ W.lt c a := by
  intro hca
  exact hab.2 (W.eq1_three_cycle_eq heq1 hab.1 hbc.1 hca.1).1

/-- **Well-Founded OMWAL + `EQ1` ⇒ Transitivity**:
    Any OMWAL satisfying `EQ1` with no infinite strictly descending chain has a transitive `≤`. -/
theorem wellFounded_eq1_trans (hwf : WellFounded W.lt) (heq1 : W.EQ1) :
    ∀ a b c : α, W.le a b → W.le b c → W.le a c := by
  intro a
  induction a using hwf.induction with
  | h a ih =>
    intro b c hab hbc
    by_cases ha0 : a = W.bot
    · subst ha0; exact W.bot_le c
    by_cases hac : W.le a c
    · exact hac
    exfalso
    set w := W.meet c a
    have hwa_le : W.le w a := W.meet_le_right c a
    have hwa_ne : w ≠ a := by
      intro hwa_eq
      apply hac
      rw [← hwa_eq]
      exact W.meet_le_left c a
    have hw0 : w ≠ W.bot := by
      intro hw_eq
      have h1 := heq1 a b c hab hbc
      change W.join (W.meet b (W.compl a)) w = b at h1
      rw [hw_eq, W.join_bot] at h1
      exact W.not_le_compl_of_ne_bot ha0 hab h1
    set g := W.meet a (W.compl w)
    have ⟨hga_lt, hg0⟩ := W.oml_lt_diff hw0 ⟨hwa_le, hwa_ne⟩
    have hgb : W.le g b := ih g hga_lt a b hga_lt.1 hab
    have hgc : W.le g c := ih g hga_lt b c hgb hbc
    have hgw : W.le g w := W.glb hgc hga_lt.1
    have hgw' : W.le g (W.compl w) := W.meet_le_right a (W.compl w)
    have hg_bot : W.le g W.bot := by
      rw [← W.meet_compl_self w]
      exact W.glb hgw hgw'
    exact hg0 (W.le_antisymm hg_bot (W.bot_le g))

/-- Transitivity of `≤` in an OMWAL implies associativity of `∧` and hence `A_SS` and `IsOML`. -/
theorem isOML_of_trans (htrans : ∀ a b c : α, W.le a b → W.le b c → W.le a c) :
    W.toShefferMagma.IsOML := by
  refine ⟨?_, W.b_ss, W.om_ss⟩
  intro x y z
  have hle1 : W.le (W.meet x (W.meet y z)) (W.meet y (W.meet x z)) := by
    have h1 : W.le (W.meet x (W.meet y z)) x := W.meet_le_left _ _
    have h2 : W.le (W.meet x (W.meet y z)) (W.meet y z) := W.meet_le_right _ _
    have hy : W.le (W.meet x (W.meet y z)) y := htrans _ _ _ h2 (W.meet_le_left y z)
    have hz : W.le (W.meet x (W.meet y z)) z := htrans _ _ _ h2 (W.meet_le_right y z)
    exact W.glb hy (W.glb h1 hz)
  have hle2 : W.le (W.meet y (W.meet x z)) (W.meet x (W.meet y z)) := by
    have h1 : W.le (W.meet y (W.meet x z)) y := W.meet_le_left _ _
    have h2 : W.le (W.meet y (W.meet x z)) (W.meet x z) := W.meet_le_right _ _
    have hx : W.le (W.meet y (W.meet x z)) x := htrans _ _ _ h2 (W.meet_le_left x z)
    have hz : W.le (W.meet y (W.meet x z)) z := htrans _ _ _ h2 (W.meet_le_right x z)
    exact W.glb hx (W.glb h1 hz)
  have hmeet : W.meet x (W.meet y z) = W.meet y (W.meet x z) := W.le_antisymm hle1 hle2
  have hcompl := congrArg W.compl hmeet
  rw [W.compl_meet, W.compl_meet] at hcompl
  exact hcompl

/-- On a finite type, any acyclic relation is well-founded. -/
lemma wellFounded_of_finite_acyclic [Finite α]
    (hacyc : ∀ x : α, ¬ Relation.TransGen W.lt x x) : WellFounded W.lt := by
  have : IsTrans α (Relation.TransGen W.lt) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen W.lt) := ⟨hacyc⟩
  have hwf_tc : WellFounded (Relation.TransGen W.lt) :=
    Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen W.lt)
  exact Subrelation.wf (fun h => Relation.TransGen.single h) hwf_tc

/-- **(ii) Acyclic Finite OMWAL Completeness Theorem**:
    Every acyclic finite OMWAL satisfying `EQ1` is transitive and is a full Sheffer-stroke
    orthomodular lattice (`IsOML`). -/
theorem acyclic_finite_eq1_trans_and_isOML [Finite α]
    (hacyc : ∀ x : α, ¬ Relation.TransGen W.lt x x) (heq1 : W.EQ1) :
    (∀ a b c : α, W.le a b → W.le b c → W.le a c) ∧ W.toShefferMagma.IsOML := by
  have htrans := W.wellFounded_eq1_trans (W.wellFounded_of_finite_acyclic hacyc) heq1
  exact ⟨htrans, W.isOML_of_trans htrans⟩

end OMWAL

end OMLSheffer21

# Refuting Three Open Length-21 Sheffer-Stroke Candidates for Orthomodular Lattices

**Repository:** `VyMath/oml-sheffer-21-refutations` (DOI `10.5281/zenodo.25777426`) | **Lean 4.37.1 (`0 sorry`, `0 native_decide`)**

## 1. The 2005 Open Problem (McCune, Padmanabhan, Rose, Veroff)
Orthomodular lattices (OMLs, the algebraic semantics of quantum logic) can be axiomatized in a single binary operation—the Sheffer stroke `x | y` (written `f(x, y)`)—by the MPRV (*Algebra Universalis* 52(4), 2005) 3-basis:
- **`A_SS`:** `x | ((y | z) | (y | z)) = y | ((x | z) | (x | z))`
- **`B_SS`:** `(x | x) | (x | y) = x`
- **`OM_SS`:** `x | (x | (x | y)) = x | y`

MPRV (2005) eliminated all single-axiom candidates up to length 19, found a single axiom of length 23, and left open **58 length-21 survivor identities** (`58-survivors`), of which **exactly 4** (`#1`, `#2`, `#3`, `#4`) use 3 variables.

## 2. What Is Formally Proved in Lean 4 (`lean/Challenge.lean`)
1. **Three of the four 3-variable length-21 survivors are NOT single axioms for OML** (`cand1_not_single_axiom`, `cand2_not_single_axiom`, `cand4_not_single_axiom`):
   - **Candidate `#1`:** refuted on $\mathbb{Z}_{139}$ by $f(x,y) = 81x + 111y \pmod{139}$ (`B_SS` fails at $(1,0)$: $f(f(1,1), f(1,0)) = 79 \ne 1$).
   - **Candidate `#2`:** refuted on $\mathbb{Z}_{13}$ by $f(x,y) = 8x + y \pmod{13}$ (`B_SS` fails at $(1,0)$: $f(9,8) = 80 \equiv 2 \ne 1$).
   - **Candidate `#4`:** refuted on $\mathbb{F}_8 = \mathbb{F}_2[b]/(b^3+b^2+1)$ by $f(x,y) = (b+1)x + by$ (`B_SS` fails at $((1,0,0),(0,0,0))$: yields $(1,0,1) \ne (1,0,0)$).
2. **Well-Founded & Acyclic Finite OMWAL Completeness** (`OMWAL.eq1_no_three_cycle`, `wellFounded_eq1_trans`, `acyclic_finite_eq1_trans_and_isOML`): In any orthomodular weakly associative lattice (`OMWAL`) satisfying conditional absorption `EQ1` ($a \le b \le c \implies (b \wedge a') \vee (c \wedge a) = b$), the strict order `<` has no 3-cycle, and if `<` is well-founded (in particular, finite and acyclic), then `≤` is transitive and the algebra satisfies `IsOML`.

## 3. A 5-Line Hand Check of Candidate `#2` (mod 13)
Set $f(x,y) = 8x + y \pmod{13}$ and evaluate the LHS of Candidate `#2`, `f(f(f(v0,v2),v2), f(f(f(v1,v2),f(v0,v2)), f(v1,f(v0,v0))))`:
1. $t_1 = f(v_0,v_2) = 8v_0 + v_2$, so $t_2 = f(t_1,v_2) = 64v_0 + 9v_2 \equiv -v_0 + 9v_2$.
2. $t_3 = f(v_1,v_2) = 8v_1 + v_2$, so $t_4 = f(t_3,t_1) = 8v_0 + 64v_1 + 9v_2 \equiv 8v_0 - v_1 + 9v_2$.
3. $t_5 = f(v_0,v_0) = 9v_0$, so $t_6 = f(v_1,t_5) = 9v_0 + 8v_1$.
4. $t_7 = f(t_4,t_6) = 73v_0 + 0v_1 + 72v_2 \equiv 8v_0 + 7v_2$, hence $\mathrm{LHS} = f(t_2,t_7) = 0v_0 + 79v_2 \equiv v_2 \pmod{13}$.
5. Yet `B_SS` fails at $(1,0)$: $f(1,1)=9$, $f(1,0)=8$, and $f(9,8)=80 \equiv 2 \ne 1 \pmod{13}$.

## 4. Proof Mechanism & Open Scope
- **Proof mechanism:** Expanding each length-21 equation over linear magmas $f(x,y) = ax + by$ gives three polynomial equations $P_0(a,b)=0, P_1(a,b)=0, P_2(a,b)=1$; resultant elimination yields prime moduli $139$, $13$, and $\mathbb{F}_8$. In Lean 4, each identity is proved in $O(1)$ by `ring` + `decide` on scalar coefficients (zero brute force, zero `native_decide`). The OMWAL theorem uses `WellFounded.induction`.
- **What is left unresolved by this submission:** Candidate `#3` (the remaining 3-variable length-21 survivor) and all 54 four-variable survivors are **left unresolved by this submission**. External Twee 2.6.1 equational reductions (`certificates/twee_proofs/`) are not formalized in Lean.

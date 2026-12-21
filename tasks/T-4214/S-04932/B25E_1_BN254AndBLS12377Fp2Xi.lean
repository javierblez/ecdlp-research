import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B25E_1

def fp2Mul1 {F : Type*} [Field F] (a b : F × F) : F × F :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def fp2Mul5 {F : Type*} [Field F] (a b : F × F) : F × F :=
  (a.1 * b.1 - 5 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def fp2Norm5 {F : Type*} [Field F] (a : F × F) : F := a.1 ^ 2 + 5 * a.2 ^ 2

def fp2Inv5 {F : Type*} [Field F] (a : F × F) : F × F :=
  (a.1 / fp2Norm5 a, -a.2 / fp2Norm5 a)

/-- `BN254` Non-Residue `ξ = 9 + u` & `BLS12-377` `F[u]/(u^2 + 5)` Quadratic-Tower Field Laws
    over ANY `Field F`:
    1. `BN254`: `(9, 1) * a = (9*a0 - a1, a0 + 9*a1)` and `(9, 1) * (9/82, -1/82) = (1, 0)`.
    2. `BLS12-377`: `N_5(a * b) = N_5(a) * N_5(b)`, `a * a⁻¹ = (1, 0)` when `a0^2 + 5*a1^2 ≠ 0`,
       and `u⁻¹ = (0, -1/5)` (used for `BLS12-377 G2 : Y^2 = X^3 + 1/u`!). -/
theorem bn254_xi_and_bls12377_fp2_laws {F : Type*} [Field F] (a b : F × F)
    (h82 : (82 : F) ≠ 0) (h5 : (5 : F) ≠ 0) (ha : fp2Norm5 a ≠ 0) :
    (fp2Mul1 (9, 1) a = (9 * a.1 - a.2, a.1 + 9 * a.2)) ∧
    (fp2Mul1 (9, 1) ((9 : F) / 82, -(1 : F) / 82) = (1, 0)) ∧
    (fp2Norm5 (fp2Mul5 a b) = fp2Norm5 a * fp2Norm5 b) ∧
    (fp2Mul5 a (fp2Inv5 a) = (1, 0)) ∧
    (fp2Mul5 (0, 1) (0, -(1 : F) / 5) = (1, 0)) := by
  unfold fp2Norm5 at ha
  refine ⟨?_, ?_, by unfold fp2Norm5 fp2Mul5; ring, ?_, ?_⟩
  · unfold fp2Mul1; apply Prod.ext <;> ring
  · unfold fp2Mul1; apply Prod.ext <;> (field_simp; ring)
  · unfold fp2Mul5 fp2Inv5 fp2Norm5; apply Prod.ext <;> (field_simp; ring)
  · unfold fp2Mul5; apply Prod.ext <;> (field_simp; ring)

end B25E_1

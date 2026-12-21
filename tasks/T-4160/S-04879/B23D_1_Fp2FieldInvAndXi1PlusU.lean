import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B23D_1

def fp2Mul {F : Type*} [Field F] (a b : F × F) : F × F :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def fp2Norm {F : Type*} [Field F] (a : F × F) : F := a.1 ^ 2 + a.2 ^ 2

def fp2Inv {F : Type*} [Field F] (a : F × F) : F × F :=
  (a.1 / fp2Norm a, -a.2 / fp2Norm a)

def fp2ComplexSq {F : Type*} [Field F] (a : F × F) : F × F :=
  ((a.1 + a.2) * (a.1 - a.2), 2 * a.1 * a.2)

def mulXiBLS12381 {F : Type*} [Field F] (a : F × F) : F × F := (a.1 - a.2, a.1 + a.2)

/-- Exact `F_{p^2} = F[u]/(u^2 + 1)` Field Inversion, `2M` Complex Squaring, Norm Multiplicativity,
    and `BLS12-381` Non-Residue `ξ = 1 + u` Arithmetic over ANY `Field F` (`2 ≠ 0`). -/
theorem fp2_inv_sq_and_xi_laws {F : Type*} [Field F] (a b : F × F)
    (h2 : (2 : F) ≠ 0) (ha : fp2Norm a ≠ 0) :
    (fp2Mul a (fp2Inv a) = (1, 0) ∧ fp2Mul (fp2Inv a) a = (1, 0)) ∧
    (fp2ComplexSq a = fp2Mul a a) ∧
    (fp2Norm (fp2Mul a b) = fp2Norm a * fp2Norm b) ∧
    (mulXiBLS12381 a = fp2Mul (1, 1) a ∧
     fp2Inv (1, 1) = ((1 : F) / 2, -(1 : F) / 2) ∧
     fp2Mul (1, 1) ((1 : F) / 2, -(1 : F) / 2) = (1, 0)) := by
  unfold fp2Norm at ha
  have h11 : fp2Norm ((1 : F), (1 : F)) = 2 := by unfold fp2Norm; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · unfold fp2Mul fp2Inv fp2Norm; apply Prod.ext <;> (field_simp; ring)
  · unfold fp2Mul fp2Inv fp2Norm; apply Prod.ext <;> (field_simp; ring)
  · unfold fp2ComplexSq fp2Mul; apply Prod.ext <;> ring
  · unfold fp2Norm fp2Mul; ring
  · unfold mulXiBLS12381 fp2Mul; apply Prod.ext <;> ring
  · unfold fp2Inv; rw [h11]
  · unfold fp2Mul; apply Prod.ext <;> (field_simp; ring)

end B23D_1

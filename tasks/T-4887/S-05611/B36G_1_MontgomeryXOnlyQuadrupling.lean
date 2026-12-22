import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B36G_1

def xDBL {F : Type*} [Field F] (A : F) (P : F × F) : F × F :=
  let (X, Z) := P
  ((X ^ 2 - Z ^ 2) ^ 2, 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2))

def xQPL {F : Type*} [Field F] (A : F) (P : F × F) : F × F :=
  xDBL A (xDBL A P)

/-- Montgomery `x`-Only Projective Quadrupling `xQPL` Degree-16 Homogeneity, `(X ↔ Z)` Order-2
    Translation Invariance & Exact `Z4` 4-Torsion Factorization Theorem over ANY `Field F`. -/
theorem montgomery_xonly_quadrupling_and_4torsion {F : Type*} [Field F] (A X Z : F) :
    let (X4, Z4) := xQPL A (X, Z)
    (∀ l : F, xQPL A (l * X, l * Z) = (l ^ 16 * X4, l ^ 16 * Z4)) ∧
    (xQPL A (Z, X) = (X4, Z4)) ∧
    (Z4 = 16 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) * (X ^ 2 - Z ^ 2) ^ 2 *
      ((X ^ 2 - Z ^ 2) ^ 4 + 4 * A * X * Z * (X ^ 2 - Z ^ 2) ^ 2 * (X ^ 2 + A * X * Z + Z ^ 2) +
       16 * X ^ 2 * Z ^ 2 * (X ^ 2 + A * X * Z + Z ^ 2) ^ 2)) ∧
    ((xQPL A (Z, Z)).2 = 0 ∧ (xQPL A (-Z, Z)).2 = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    unfold xQPL xDBL; dsimp only
    apply Prod.ext <;> ring
  · unfold xQPL xDBL; dsimp only
    apply Prod.ext <;> ring
  · unfold xQPL xDBL; dsimp only; ring
  · unfold xQPL xDBL; dsimp only; ring
  · unfold xQPL xDBL; dsimp only; ring

end B36G_1

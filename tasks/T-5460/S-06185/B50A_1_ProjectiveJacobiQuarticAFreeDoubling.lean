import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B50A_1

def jqProjDbl {R : Type*} [CommRing R] (X1 Y1 Z1 : R) : R × R × R :=
  let Z3 := Z1 ^ 4 - X1 ^ 4
  (2 * X1 * Y1 * Z1, 2 * Y1 ^ 2 * (Z1 ^ 4 + X1 ^ 4) - Z3 ^ 2, Z3)

/-- Projective Jacobi Quartic (`Y^2 = X^4 + 2*a*X^2*Z^2 + Z^4`) Dedicated `a`-Free Doubling:
    Exact `CommRing` Curve Syzygy `E3 = 4*Y1^2*Z3^2*E1` & Weighted Homogeneity. -/
theorem projective_jq_afree_dbl_syzygy {R : Type*} [CommRing R]
    (a X1 Y1 Z1 c : R) :
    let (X3, Y3, Z3) := jqProjDbl X1 Y1 Z1
    let E1 := Y1 ^ 2 - (X1 ^ 4 + 2 * a * X1 ^ 2 * Z1 ^ 2 + Z1 ^ 4)
    (Y3 ^ 2 - (X3 ^ 4 + 2 * a * X3 ^ 2 * Z3 ^ 2 + Z3 ^ 4) = 4 * Y1 ^ 2 * Z3 ^ 2 * E1) ∧
    jqProjDbl (c * X1) (c ^ 2 * Y1) (c * Z1) = (c ^ 4 * X3, c ^ 8 * Y3, c ^ 4 * Z3) := by
  unfold jqProjDbl; dsimp only
  refine ⟨by ring, ?_⟩
  apply Prod.ext; · ring
  apply Prod.ext <;> ring

/-- Exact Affine Jacobi Quartic Doubling Equivalence of `jqProjDbl` over ANY `Field F`. -/
theorem projective_jq_afree_dbl_affine {F : Type*} [Field F]
    (a X1 Y1 Z1 : F) (hZ : Z1 ≠ 0) (hZ3 : Z1 ^ 4 - X1 ^ 4 ≠ 0)
    (hon : Y1 ^ 2 = X1 ^ 4 + 2 * a * X1 ^ 2 * Z1 ^ 2 + Z1 ^ 4) :
    let (X3, Y3, Z3) := jqProjDbl X1 Y1 Z1
    let x1 := X1 / Z1; let y1 := Y1 / Z1 ^ 2
    X3 / Z3 = (2 * x1 * y1) / (1 - x1 ^ 4) ∧
    Y3 / Z3 ^ 2 = ((1 + x1 ^ 4) * (y1 ^ 2 + 2 * a * x1 ^ 2) + 4 * x1 ^ 4) / (1 - x1 ^ 4) ^ 2 := by
  unfold jqProjDbl; dsimp only
  have hd : 1 - (X1 / Z1) ^ 4 = (Z1 ^ 4 - X1 ^ 4) / Z1 ^ 4 := by field_simp [hZ]
  constructor
  · rw [hd]; field_simp [hZ, hZ3]
  · rw [hd]; field_simp [hZ, hZ3]
    have hnum : 2 * Y1 ^ 2 * (Z1 ^ 4 + X1 ^ 4) - (Z1 ^ 4 - X1 ^ 4) ^ 2 =
        (Z1 ^ 4 + X1 ^ 4) * (Y1 ^ 2 + 2 * a * X1 ^ 2 * Z1 ^ 2) + 4 * X1 ^ 4 * Z1 ^ 4 := by
      calc 2 * Y1 ^ 2 * (Z1 ^ 4 + X1 ^ 4) - (Z1 ^ 4 - X1 ^ 4) ^ 2
          = Y1 ^ 2 * (Z1 ^ 4 + X1 ^ 4) + (X1 ^ 4 + 2 * a * X1 ^ 2 * Z1 ^ 2 + Z1 ^ 4) * (Z1 ^ 4 + X1 ^ 4) -
            (Z1 ^ 4 - X1 ^ 4) ^ 2 := by rw [← hon]; ring
        _ = (Z1 ^ 4 + X1 ^ 4) * (Y1 ^ 2 + 2 * a * X1 ^ 2 * Z1 ^ 2) + 4 * X1 ^ 4 * Z1 ^ 4 := by ring
    rw [hnum]; ring

end B50A_1

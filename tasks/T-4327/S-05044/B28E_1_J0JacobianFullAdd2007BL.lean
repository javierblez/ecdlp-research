import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B28E_1

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

/-- Bernstein-Lange (2007) full Jacobian addition `add-2007-bl` (`11M + 5S`, `Z1, Z2` arbitrary). -/
def jacAdd2007 {R : Type*} [CommRing R] (P Q : R × R × R) : R × R × R :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  let Z1Z1 := Z1 ^ 2
  let Z2Z2 := Z2 ^ 2
  let U1 := X1 * Z2Z2
  let U2 := X2 * Z1Z1
  let S1 := Y1 * Z2 * Z2Z2
  let S2 := Y2 * Z1 * Z1Z1
  let H := U2 - U1
  let I := (2 * H) ^ 2
  let J := H * I
  let r := 2 * (S2 - S1)
  let V := U1 * I
  let X3 := r ^ 2 - J - 2 * V
  let Y3 := r * (V - X3) - 2 * S1 * J
  let Z3 := ((Z1 + Z2) ^ 2 - Z1Z1 - Z2Z2) * H
  (X3, Y3, Z3)

/-- Exact `j = 0` Full Jacobian Addition (`add-2007-bl`) Affine Equivalence, Projective Scaling
    Homogeneity `(λ1, λ2) ↦ (λ1*λ2)^3`, and CM `φ`-Equivariance Theorem over ANY `Field F`. -/
theorem j0_jacobian_full_add_2007bl_and_cm {F : Type*} [Field F]
    (β l1 l2 X1 Y1 Z1 X2 Y2 Z2 : F)
    (hβ : β ^ 3 = 1) (h2 : (2 : F) ≠ 0) (hz1 : Z1 ≠ 0) (hz2 : Z2 ≠ 0)
    (hH : X2 * Z1 ^ 2 - X1 * Z2 ^ 2 ≠ 0) :
    let (X3, Y3, Z3) := jacAdd2007 (X1, Y1, Z1) (X2, Y2, Z2)
    ((X3 / Z3 ^ 2, Y3 / Z3 ^ 3) = j0Add (X1 / Z1 ^ 2, Y1 / Z1 ^ 3) (X2 / Z2 ^ 2, Y2 / Z2 ^ 3)) ∧
    (jacAdd2007 (l1 ^ 2 * X1, l1 ^ 3 * Y1, l1 * Z1) (l2 ^ 2 * X2, l2 ^ 3 * Y2, l2 * Z2) =
      ((l1 * l2) ^ 6 * X3, (l1 * l2) ^ 9 * Y3, (l1 * l2) ^ 3 * Z3)) ∧
    (jacAdd2007 (β * X1, Y1, Z1) (β * X2, Y2, Z2) = (X3, Y3, β * Z3)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold jacAdd2007 j0Add; dsimp only
    have hdx : X2 / Z2 ^ 2 - X1 / Z1 ^ 2 = (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) / (Z1 ^ 2 * Z2 ^ 2) := by
      field_simp [hz1, hz2]
    have hZ3 : ((Z1 + Z2) ^ 2 - Z1 ^ 2 - Z2 ^ 2) * (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) =
        2 * Z1 * Z2 * (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) := by ring
    rw [hZ3]
    set H := X2 * Z1 ^ 2 - X1 * Z2 ^ 2
    have hHne : H ≠ 0 := hH
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2 h2
    have h8 : (8 : F) ≠ 0 := by
      have : (8 : F) = 2 * 4 := by ring
      rw [this]; exact mul_ne_zero h2 h4
    rw [hdx]
    apply Prod.ext
    · field_simp [h2, h4, hz1, hz2, hHne]; dsimp only [H]; ring
    · field_simp [h2, h4, h8, hz1, hz2, hHne]; dsimp only [H]; ring
  · unfold jacAdd2007; dsimp only
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  · unfold jacAdd2007; dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (by ring))
    · ring_nf; simp only [hβ]; ring
    · ring_nf; simp only [hβ]; ring

end B28E_1

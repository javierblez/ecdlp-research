import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B26E_2

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := 3 * P.1 ^ 2 / (2 * P.2)
  let x2 := lam ^ 2 - 2 * P.1
  (x2, lam * (P.1 - x2) - P.2)

def j0Add {F : Type*} [Field F] (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let x3 := lam ^ 2 - P.1 - Q.1
  (x3, lam * (P.1 - x3) - P.2)

/-- `j = 0` Affine Addition Symmetry, CM `φ`-Equivariance, and Biehl-Meyer-Müller (2000)
    Invalid-Curve `b`-Independence Theorem over ANY `Field F`. -/
theorem j0_affine_add_symmetry_and_invalid_curve_b_indep {F : Type*} [Field F]
    (b' β x1 y1 x2 y2 : F)
    (hβ : β ^ 3 = 1) (hx : x2 - x1 ≠ 0) (h2y1 : 2 * y1 ≠ 0)
    (hon1 : y1 ^ 2 - x1 ^ 3 = b') (hon2 : y2 ^ 2 - x2 ^ 3 = b') :
    (j0Add (x1, y1) (x2, y2) = j0Add (x2, y2) (x1, y1)) ∧
    (j0Add (x1, -y1) (x2, -y2) = ((j0Add (x1, y1) (x2, y2)).1, -(j0Add (x1, y1) (x2, y2)).2)) ∧
    (j0Add (β * x1, y1) (β * x2, y2) =
      (β * (j0Add (x1, y1) (x2, y2)).1, (j0Add (x1, y1) (x2, y2)).2)) ∧
    ((j0Dbl (x1, y1)).2 ^ 2 - (j0Dbl (x1, y1)).1 ^ 3 = b') ∧
    ((j0Add (x1, y1) (x2, y2)).2 ^ 2 - (j0Add (x1, y1) (x2, y2)).1 ^ 3 = b') := by
  have hβne : β ≠ 0 := by
    intro h0; rw [h0] at hβ; simp at hβ
  have hx' : x1 - x2 ≠ 0 := by
    intro h0; apply hx
    calc x2 - x1 = -(x1 - x2) := by ring
      _ = -0 := by rw [h0]
      _ = 0 := neg_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold j0Add; dsimp only
    apply Prod.ext <;> (field_simp [hx, hx']; ring)
  · unfold j0Add; dsimp only
    apply Prod.ext <;> (field_simp [hx]; ring)
  · unfold j0Add; dsimp only
    have hden : β * x2 - β * x1 = β * (x2 - x1) := by ring
    rw [hden]
    have hβx : β * (x2 - x1) ≠ 0 := mul_ne_zero hβne hx
    apply Prod.ext
    · field_simp [hx, hβx]; ring_nf; simp only [hβ]; ring
    · field_simp [hx, hβx]; ring_nf; simp only [hβ]; ring
  · unfold j0Dbl; dsimp only
    set lam := 3 * x1 ^ 2 / (2 * y1)
    have hlam : lam * (2 * y1) = 3 * x1 ^ 2 := div_mul_cancel₀ _ h2y1
    have h6ne : (2 * y1) ^ 6 ≠ 0 := pow_ne_zero 6 h2y1
    apply mul_right_cancel₀ h6ne
    rw [← hon1]
    have hcalc : ((lam * (x1 - (lam ^ 2 - 2 * x1)) - y1) ^ 2 - (lam ^ 2 - 2 * x1) ^ 3) * (2 * y1) ^ 6 =
        (lam * (2 * y1) * (3 * x1 * (2 * y1) ^ 2 - (lam * (2 * y1)) ^ 2) - y1 * (2 * y1) ^ 3) ^ 2 -
        ((lam * (2 * y1)) ^ 2 - 2 * x1 * (2 * y1) ^ 2) ^ 3 := by ring
    rw [hcalc, hlam]; ring
  · unfold j0Add; dsimp only
    have hdiff : y2 ^ 2 - y1 ^ 2 = x2 ^ 3 - x1 ^ 3 := by
      calc y2 ^ 2 - y1 ^ 2 = (y2 ^ 2 - x2 ^ 3) - (y1 ^ 2 - x1 ^ 3) + (x2 ^ 3 - x1 ^ 3) := by ring
        _ = b' - b' + (x2 ^ 3 - x1 ^ 3) := by rw [hon2, hon1]
        _ = x2 ^ 3 - x1 ^ 3 := by ring
    set lam := (y2 - y1) / (x2 - x1)
    set x3 := lam ^ 2 - x1 - x2
    have hlam_eq : lam * (x2 - x1) = y2 - y1 := div_mul_cancel₀ (y2 - y1) hx
    have hinner : -(x2 - x1) * lam ^ 2 - 2 * y1 * lam + (x1 ^ 2 + x1 * x2 + x2 ^ 2) = 0 := by
      apply mul_right_cancel₀ hx
      calc (-(x2 - x1) * lam ^ 2 - 2 * y1 * lam + (x1 ^ 2 + x1 * x2 + x2 ^ 2)) * (x2 - x1)
          = -(lam * (x2 - x1)) ^ 2 - 2 * y1 * (lam * (x2 - x1)) + (x2 ^ 3 - x1 ^ 3) := by ring
        _ = -(y2 - y1) ^ 2 - 2 * y1 * (y2 - y1) + (x2 ^ 3 - x1 ^ 3) := by rw [hlam_eq]
        _ = (x2 ^ 3 - x1 ^ 3) - (y2 ^ 2 - y1 ^ 2) := by ring
        _ = 0 * (x2 - x1) := by rw [hdiff]; ring
    calc (lam * (x1 - x3) - y1) ^ 2 - x3 ^ 3
        = (y1 ^ 2 - x1 ^ 3) + (x1 - x3) * (-(x2 - x1) * lam ^ 2 - 2 * y1 * lam + (x1 ^ 2 + x1 * x2 + x2 ^ 2)) := by
            dsimp only [x3]; ring
      _ = b' + (x1 - x3) * 0 := by rw [hon1, hinner]
      _ = b' := by ring

end B26E_2

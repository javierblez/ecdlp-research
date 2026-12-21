import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B29D_2

def j0Dbl {F : Type*} [Field F] (P : F × F) : F × F :=
  let lam := 3 * P.1 ^ 2 / (2 * P.2)
  let x2 := lam ^ 2 - 2 * P.1
  (x2, lam * (P.1 - x2) - P.2)

/-- Complete Explicit 9-Point `3`-Torsion `E[3] ≅ ℤ/3ℤ × ℤ/3ℤ` Splitting on `y^2 = x^3 + b`
    over ANY `Field F` (`2 ≠ 0, 3 ≠ 0`) containing `β^2 + β + 1 = 0`, `c^3 = 4*b`, `s^2 = b`, `t^2 = -3`. -/
theorem j0_complete_9pt_e3_splitting {F : Type*} [Field F] (b β c s t x : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hsne : s ≠ 0)
    (hβ : β ^ 2 + β + 1 = 0) (hc : c ^ 3 = 4 * b) (hs : s ^ 2 = b) (ht : t ^ 2 = -3) :
    (3 * x * (x ^ 3 + 4 * b) = 3 * x * (x + c) * (x + β * c) * (x + β ^ 2 * c)) ∧
    (s ^ 2 = 0 ^ 3 + b ∧ j0Dbl (0, s) = (0, -s)) ∧
    (∀ w : F, w ^ 3 = 1 →
      ((t * s) ^ 2 = (-(w * c)) ^ 3 + b ∧
       j0Dbl (-(w * c), t * s) = (-(w * c), -(t * s)))) := by
  have hβ3 : β ^ 3 = 1 := by
    calc β ^ 3 = (β - 1) * (β ^ 2 + β + 1) + 1 := by ring
      _ = (β - 1) * 0 + 1 := by rw [hβ]
      _ = 1 := by ring
  have htne : t ≠ 0 := by
    intro h0; rw [h0] at ht
    apply h3; calc (3 : F) = -(-3) := by ring
      _ = -(0 ^ 2) := by rw [← ht]
      _ = 0 := by ring
  refine ⟨?_, ⟨by rw [hs]; ring, ?_⟩, ?_⟩
  · have h1 : (x + c) * (x + β * c) * (x + β ^ 2 * c) = x ^ 3 + c ^ 3 := by
      calc (x + c) * (x + β * c) * (x + β ^ 2 * c)
          = x ^ 3 + (β ^ 2 + β + 1) * c * x ^ 2 + (β ^ 2 + β + 1) * β * c ^ 2 * x + β ^ 3 * c ^ 3 := by ring
        _ = x ^ 3 + 0 * c * x ^ 2 + 0 * β * c ^ 2 * x + 1 * c ^ 3 := by rw [hβ, hβ3]
        _ = x ^ 3 + c ^ 3 := by ring
    calc 3 * x * (x ^ 3 + 4 * b) = 3 * x * (x ^ 3 + c ^ 3) := by rw [hc]
      _ = 3 * x * ((x + c) * (x + β * c) * (x + β ^ 2 * c)) := by rw [← h1]
      _ = 3 * x * (x + c) * (x + β * c) * (x + β ^ 2 * c) := by ring
  · unfold j0Dbl; dsimp only
    apply Prod.ext <;> (field_simp [h2, hsne]; ring)
  · intro w hw
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2 h2
    constructor
    · calc (t * s) ^ 2 = t ^ 2 * s ^ 2 := by ring
        _ = (-3) * b := by rw [ht, hs]
        _ = -1 * (4 * b) + b := by ring
        _ = -(w ^ 3 * c ^ 3) + b := by rw [hw, hc]; ring
        _ = (-(w * c)) ^ 3 + b := by ring
    · unfold j0Dbl; dsimp only
      have hlam_sq : (3 * (-(w * c)) ^ 2 / (2 * (t * s))) ^ 2 = -3 * (w * c) := by
        field_simp [h2, h4, htne, hsne]
        calc 3 * w ^ 4 * c ^ 4 = 3 * (w ^ 3) * (c ^ 3) * (w * c) := by ring
          _ = 3 * 1 * (4 * b) * (w * c) := by rw [hw, hc]
          _ = -(w * c * 2 ^ 2 * (-3) * b) := by ring
          _ = -(w * c * 2 ^ 2 * t ^ 2 * s ^ 2) := by rw [← ht, ← hs]
      have hx2 : (3 * (-(w * c)) ^ 2 / (2 * (t * s))) ^ 2 - 2 * -(w * c) = -(w * c) := by
        rw [hlam_sq]; ring
      apply Prod.ext
      · exact hx2
      · rw [hx2]; ring

end B29D_2

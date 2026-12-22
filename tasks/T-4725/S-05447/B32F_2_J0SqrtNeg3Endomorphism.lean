import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B32F_2

/-- Explicit degree-3 CM endomorphism `[√(-3)]` on `y^2 = x^3 + b` (`s^2 = -3`). -/
def phiSqrtNeg3 {F : Type*} [Field F] (b s : F) (P : F × F) : F × F :=
  (-(P.1 ^ 3 + 4 * b) / (3 * P.1 ^ 2), P.2 * (P.1 ^ 3 - 8 * b) / (3 * s * P.1 ^ 3))

/-- Exact rational affine tripling `[3](x, y)` on `y^2 = x^3 + b`. -/
def j0Triple {F : Type*} [Field F] (b : F) (P : F × F) : F × F :=
  let (x, y) := P
  let psi3 := 3 * x * (x ^ 3 + 4 * b)
  let x3 := (x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) / psi3 ^ 2
  let y3 := y * (x ^ 12 + 220 * b * x ^ 9 - 1776 * b ^ 2 * x ^ 6 - 320 * b ^ 3 * x ^ 3 - 512 * b ^ 4) /
    (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3)
  (x3, y3)

/-- Explicit `j = 0` Degree-3 CM Endomorphism `[√(-3)]` Closure & Affine Characteristic Equation
    `φ(φ(P)) = [-3]P` Theorem over ANY `Field F` (`3 ≠ 0, s^2 = -3`). -/
theorem j0_sqrt_neg3_endomorphism_sq_eq_neg3 {F : Type*} [Field F] (b s x y : F)
    (h3 : (3 : F) ≠ 0) (hs : s ^ 2 = -3) (hx : x ≠ 0) (hd : x ^ 3 + 4 * b ≠ 0)
    (hon : y ^ 2 = x ^ 3 + b) :
    let P1 := phiSqrtNeg3 b s (x, y)
    let P2 := phiSqrtNeg3 b s P1
    let T3 := j0Triple b (x, y)
    (P1.2 ^ 2 = P1.1 ^ 3 + b) ∧
    (phiSqrtNeg3 b s (x, -y) = (P1.1, -P1.2)) ∧
    (P2.1 = T3.1 ∧ P2.2 = -T3.2) := by
  dsimp only
  have hsne : s ≠ 0 := by
    intro h0; rw [h0] at hs
    apply h3
    calc (3 : F) = -(-3) := by ring
      _ = -(0 ^ 2) := by rw [← hs]
      _ = 0 := by ring
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 * 3 * 3 := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero h3 h3) h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold phiSqrtNeg3; dsimp only
    field_simp [h3, h27, hsne, hx]
    rw [hon, hs]; ring
  · unfold phiSqrtNeg3; dsimp only
    exact Prod.ext rfl (by ring)
  · unfold phiSqrtNeg3 j0Triple; dsimp only
    set q := x ^ 3 + 4 * b
    have hq : q ≠ 0 := hd
    field_simp [h3, h27, hx, hq]
    dsimp only [q]; ring
  · unfold phiSqrtNeg3 j0Triple; dsimp only
    set q := x ^ 3 + 4 * b
    have hq : q ≠ 0 := hd
    field_simp [h3, h27, hsne, hx, hq]
    rw [hs]; dsimp only [q]; ring

end B32F_2

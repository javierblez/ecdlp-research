import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B64H_2

/-- Universal `j = 0` Sextic-Twist (`D`-Type & `M`-Type, ALL `k = 6*m`: `BLS12/BN/KSS18/BLS24/KSS36/BLS48`)
    Miller-Loop Sparse Doubling-Tangent & Addition-Chord Line Evaluation and Cubic Divisor Theorem. -/
theorem universal_j0_sextic_twist_miller_loop_lines {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (b w : K) (hw : w ≠ 0) :
    -- (1) D-type twist Doubling Tangent: sparse (0, 1, 3) line & cubic divisor factorization
    (∀ X Y xP yP x : K, Y ^ 2 = X ^ 3 + b / w ^ 6 → Y ≠ 0 →
      let xE := X * w ^ 2
      let yE := Y * w ^ 3
      let lam' := 3 * X ^ 2 / (2 * Y)
      let lamE := 3 * xE ^ 2 / (2 * yE)
      let X2 := lam' ^ 2 - 2 * X
      let Y2 := lam' * (X - X2) - Y
      let lineD := fun xp yp => yp - lam' * xp * w + (lam' * X - Y) * w ^ 3
      yE ^ 2 = xE ^ 3 + b ∧
      lamE = lam' * w ∧
      lineD xP yP = yP - yE - lamE * (xP - xE) ∧
      lineD xE yE = 0 ∧
      lineD (X2 * w ^ 2) (-Y2 * w ^ 3) = 0 ∧
      (yE + lamE * (x - xE)) ^ 2 - (x ^ 3 + b) = -(x - xE) ^ 2 * (x - X2 * w ^ 2)) ∧
    -- (2) D-type twist Addition Chord: sparse (0, 1, 3) line & cubic divisor factorization
    (∀ X1 Y1 X2 Y2 xP yP x : K,
      Y1 ^ 2 = X1 ^ 3 + b / w ^ 6 → Y2 ^ 2 = X2 ^ 3 + b / w ^ 6 → X2 - X1 ≠ 0 →
      let x1 := X1 * w ^ 2
      let y1 := Y1 * w ^ 3
      let x2 := X2 * w ^ 2
      let y2 := Y2 * w ^ 3
      let lam' := (Y2 - Y1) / (X2 - X1)
      let lamE := (y2 - y1) / (x2 - x1)
      let X3 := lam' ^ 2 - X1 - X2
      let Y3 := lam' * (X1 - X3) - Y1
      let lineA := fun xp yp => yp - lam' * xp * w + (lam' * X1 - Y1) * w ^ 3
      lamE = lam' * w ∧
      lineA xP yP = yP - y1 - lamE * (xP - x1) ∧
      lineA x1 y1 = 0 ∧
      lineA x2 y2 = 0 ∧
      lineA (X3 * w ^ 2) (-Y3 * w ^ 3) = 0 ∧
      (y1 + lamE * (x - x1)) ^ 2 - (x ^ 3 + b) = -(x - x1) * (x - x2) * (x - X3 * w ^ 2)) ∧
    -- (3) M-type twist Addition Chord: sparse (0, 2, 3) line w^3 * ℓ_M & divisor vanishing
    (∀ X1 Y1 X2 Y2 xP yP : K,
      Y1 ^ 2 = X1 ^ 3 + b * w ^ 6 → Y2 ^ 2 = X2 ^ 3 + b * w ^ 6 → X2 - X1 ≠ 0 →
      let x1 := X1 / w ^ 2
      let y1 := Y1 / w ^ 3
      let x2 := X2 / w ^ 2
      let y2 := Y2 / w ^ 3
      let lam' := (Y2 - Y1) / (X2 - X1)
      let lamE := (y2 - y1) / (x2 - x1)
      let X3 := lam' ^ 2 - X1 - X2
      let Y3 := lam' * (X1 - X3) - Y1
      let lineM := fun xp yp => (lam' * X1 - Y1) - lam' * xp * w ^ 2 + yp * w ^ 3
      y1 ^ 2 = x1 ^ 3 + b ∧
      lamE = lam' / w ∧
      lineM xP yP = w ^ 3 * (yP - y1 - lamE * (xP - x1)) ∧
      lineM x1 y1 = 0 ∧
      lineM x2 y2 = 0 ∧
      lineM (X3 / w ^ 2) (-Y3 / w ^ 3) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y xP yP x hY hY0
    dsimp only
    have hcurv : (Y * w ^ 3) ^ 2 = (X * w ^ 2) ^ 3 + b := by
      calc (Y * w ^ 3) ^ 2 = Y ^ 2 * w ^ 6 := by ring
        _ = (X ^ 3 + b / w ^ 6) * w ^ 6 := by rw [hY]
        _ = (X * w ^ 2) ^ 3 + b := by field_simp [hw]
    have hlam : 3 * (X * w ^ 2) ^ 2 / (2 * (Y * w ^ 3)) = 3 * X ^ 2 / (2 * Y) * w := by
      field_simp [h2, hY0, hw]
    have hline : yP - 3 * X ^ 2 / (2 * Y) * xP * w + (3 * X ^ 2 / (2 * Y) * X - Y) * w ^ 3 =
        yP - Y * w ^ 3 - 3 * (X * w ^ 2) ^ 2 / (2 * (Y * w ^ 3)) * (xP - X * w ^ 2) := by
      rw [hlam]; ring
    have hv1 : Y * w ^ 3 - 3 * X ^ 2 / (2 * Y) * (X * w ^ 2) * w + (3 * X ^ 2 / (2 * Y) * X - Y) * w ^ 3 = 0 := by
      ring
    have hv2 : -((3 * X ^ 2 / (2 * Y)) * (X - ((3 * X ^ 2 / (2 * Y)) ^ 2 - 2 * X)) - Y) * w ^ 3 -
        3 * X ^ 2 / (2 * Y) * (((3 * X ^ 2 / (2 * Y)) ^ 2 - 2 * X) * w ^ 2) * w +
        (3 * X ^ 2 / (2 * Y) * X - Y) * w ^ 3 = 0 := by ring
    refine ⟨hcurv, hlam, hline, hv1, hv2, ?_⟩
    rw [hlam]
    have hb_eq : b = (Y * w ^ 3) ^ 2 - (X * w ^ 2) ^ 3 := by rw [hcurv]; ring
    rw [hb_eq]
    field_simp [h2, hY0, hw]
    ring
  · intro X1 Y1 X2 Y2 xP yP x hY1 hY2 hX
    dsimp only
    have hcurv1 : (Y1 * w ^ 3) ^ 2 = (X1 * w ^ 2) ^ 3 + b := by
      calc (Y1 * w ^ 3) ^ 2 = Y1 ^ 2 * w ^ 6 := by ring
        _ = (X1 ^ 3 + b / w ^ 6) * w ^ 6 := by rw [hY1]
        _ = (X1 * w ^ 2) ^ 3 + b := by field_simp [hw]
    have hcurv2 : (Y2 * w ^ 3) ^ 2 = (X2 * w ^ 2) ^ 3 + b := by
      calc (Y2 * w ^ 3) ^ 2 = Y2 ^ 2 * w ^ 6 := by ring
        _ = (X2 ^ 3 + b / w ^ 6) * w ^ 6 := by rw [hY2]
        _ = (X2 * w ^ 2) ^ 3 + b := by field_simp [hw]
    have hX_E : X2 * w ^ 2 - X1 * w ^ 2 ≠ 0 := by
      rw [show X2 * w ^ 2 - X1 * w ^ 2 = (X2 - X1) * w ^ 2 by ring]
      exact mul_ne_zero hX (pow_ne_zero 2 hw)
    have hlam : (Y2 * w ^ 3 - Y1 * w ^ 3) / (X2 * w ^ 2 - X1 * w ^ 2) = (Y2 - Y1) / (X2 - X1) * w := by
      field_simp [hX, hX_E, hw]
    have hline : yP - (Y2 - Y1) / (X2 - X1) * xP * w + ((Y2 - Y1) / (X2 - X1) * X1 - Y1) * w ^ 3 =
        yP - Y1 * w ^ 3 - (Y2 * w ^ 3 - Y1 * w ^ 3) / (X2 * w ^ 2 - X1 * w ^ 2) * (xP - X1 * w ^ 2) := by
      rw [hlam]; ring
    have hv1 : Y1 * w ^ 3 - (Y2 - Y1) / (X2 - X1) * (X1 * w ^ 2) * w + ((Y2 - Y1) / (X2 - X1) * X1 - Y1) * w ^ 3 = 0 := by
      ring
    have hv2 : Y2 * w ^ 3 - (Y2 - Y1) / (X2 - X1) * (X2 * w ^ 2) * w + ((Y2 - Y1) / (X2 - X1) * X1 - Y1) * w ^ 3 = 0 := by
      field_simp [hX]; ring
    have hv3 : -((Y2 - Y1) / (X2 - X1) * (X1 - (((Y2 - Y1) / (X2 - X1)) ^ 2 - X1 - X2)) - Y1) * w ^ 3 -
        (Y2 - Y1) / (X2 - X1) * ((((Y2 - Y1) / (X2 - X1)) ^ 2 - X1 - X2) * w ^ 2) * w +
        ((Y2 - Y1) / (X2 - X1) * X1 - Y1) * w ^ 3 = 0 := by ring
    refine ⟨hlam, hline, hv1, hv2, hv3, ?_⟩
    rw [hlam]
    have hYdiff : Y2 ^ 2 - Y1 ^ 2 = X2 ^ 3 - X1 ^ 3 := by
      rw [hY1, hY2]; ring
    have hb_eq : b = (Y1 * w ^ 3) ^ 2 - (X1 * w ^ 2) ^ 3 := by rw [hcurv1]; ring
    rw [hb_eq]
    field_simp [hX]
    have hY2sq : Y2 ^ 2 = Y1 ^ 2 + X2 ^ 3 - X1 ^ 3 := by
      calc Y2 ^ 2 = Y1 ^ 2 + (Y2 ^ 2 - Y1 ^ 2) := by ring
        _ = Y1 ^ 2 + X2 ^ 3 - X1 ^ 3 := by rw [hYdiff]; ring
    apply sub_eq_zero.mp
    have hkill :
        (Y1 * w ^ 3 * (X2 - X1) + (Y2 - Y1) * w * (x - X1 * w ^ 2)) ^ 2 -
          (x ^ 3 + ((Y1 * w ^ 3) ^ 2 - (X1 * w ^ 2) ^ 3)) * (X2 - X1) ^ 2 -
        -(x - X1 * w ^ 2) * (x - X2 * w ^ 2) *
          (x * (X2 - X1) ^ 2 - ((Y2 - Y1) ^ 2 - (X1 + X2) * (X2 - X1) ^ 2) * w ^ 2) =
        (x - X1 * w ^ 2) * w ^ 4 * (X2 - X1) * (Y2 ^ 2 - Y1 ^ 2 - (X2 ^ 3 - X1 ^ 3)) := by ring
    rw [hYdiff, sub_self, mul_zero] at hkill
    calc _ = (Y1 * w ^ 3 * (X2 - X1) + (Y2 - Y1) * w * (x - X1 * w ^ 2)) ^ 2 -
             (x ^ 3 + ((Y1 * w ^ 3) ^ 2 - (X1 * w ^ 2) ^ 3)) * (X2 - X1) ^ 2 -
             -(x - X1 * w ^ 2) * (x - X2 * w ^ 2) *
               (x * (X2 - X1) ^ 2 - ((Y2 - Y1) ^ 2 - (X1 + X2) * (X2 - X1) ^ 2) * w ^ 2) := by ring
      _ = 0 := hkill
  · intro X1 Y1 X2 Y2 xP yP hY1 hY2 hX
    dsimp only
    have hcurv1 : (Y1 / w ^ 3) ^ 2 = (X1 / w ^ 2) ^ 3 + b := by
      field_simp [hw]; rw [hY1]; ring
    have hX_E : X2 / w ^ 2 - X1 / w ^ 2 ≠ 0 := by
      have : X2 / w ^ 2 - X1 / w ^ 2 = (X2 - X1) / w ^ 2 := by ring
      rw [this]; exact div_ne_zero hX (pow_ne_zero 2 hw)
    have hlam : (Y2 / w ^ 3 - Y1 / w ^ 3) / (X2 / w ^ 2 - X1 / w ^ 2) = (Y2 - Y1) / (X2 - X1) / w := by
      field_simp [hX, hX_E, hw]
    have hline : (Y2 - Y1) / (X2 - X1) * X1 - Y1 - (Y2 - Y1) / (X2 - X1) * xP * w ^ 2 + yP * w ^ 3 =
        w ^ 3 * (yP - Y1 / w ^ 3 - (Y2 / w ^ 3 - Y1 / w ^ 3) / (X2 / w ^ 2 - X1 / w ^ 2) * (xP - X1 / w ^ 2)) := by
      rw [hlam]; field_simp [hX, hw]; ring
    have hv1 : (Y2 - Y1) / (X2 - X1) * X1 - Y1 - (Y2 - Y1) / (X2 - X1) * (X1 / w ^ 2) * w ^ 2 + Y1 / w ^ 3 * w ^ 3 = 0 := by
      field_simp [hX, hw]; ring
    have hv2 : (Y2 - Y1) / (X2 - X1) * X1 - Y1 - (Y2 - Y1) / (X2 - X1) * (X2 / w ^ 2) * w ^ 2 + Y2 / w ^ 3 * w ^ 3 = 0 := by
      field_simp [hX, hw]; ring
    have hv3 : (Y2 - Y1) / (X2 - X1) * X1 - Y1 -
        (Y2 - Y1) / (X2 - X1) * ((((Y2 - Y1) / (X2 - X1)) ^ 2 - X1 - X2) / w ^ 2) * w ^ 2 +
        (-((Y2 - Y1) / (X2 - X1) * (X1 - (((Y2 - Y1) / (X2 - X1)) ^ 2 - X1 - X2)) - Y1) / w ^ 3) * w ^ 3 = 0 := by
      field_simp [hX, hw]; ring
    exact ⟨hcurv1, hlam, hline, hv1, hv2, hv3⟩

end B64H_2

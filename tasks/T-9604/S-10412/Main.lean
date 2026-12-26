import Mathlib

namespace ECDLP.R979

/-- Affine j = 0 curve predicate `Y^2 = X^3 + b`. -/
def OnJ0 {K : Type*} [Field K] (b X Y : K) : Prop :=
  Y ^ 2 = X ^ 3 + b

/-- Dual Vélu 3-isogeny x-coordinate on `E_{-27b} : y^2 = x^3 - 27b`. -/
def dual3X {K : Type*} [Field K] (b X : K) : K :=
  (X ^ 3 - 108 * b) / (9 * X ^ 2)

/-- Dual Vélu 3-isogeny y-coordinate on `E_{-27b} : y^2 = x^3 - 27b`. -/
def dual3Y {K : Type*} [Field K] (b X Y : K) : K :=
  Y * (X ^ 3 + 216 * b) / (27 * X ^ 3)

/-- R979.H3: the dual 3-isogeny sends `E_{-27b}` to `E_b`. -/
def H3 (K : Type*) [Field K] : Prop :=
  ∀ b X Y : K, OnJ0 (-27 * b) X Y → X ≠ 0 → (3 : K) ≠ 0 →
    OnJ0 b (dual3X b X) (dual3Y b X Y)

theorem h3_proof {K : Type*} [Field K] : H3 K := by
  intro b X Y hY hx h3
  unfold OnJ0 dual3X dual3Y at *
  have h9 : (9 : K) ≠ 0 := by
    have h : (9 : K) = (3 : K) ^ 2 := by norm_num
    rw [h]
    exact pow_ne_zero 2 h3
  have h27 : (27 : K) ≠ 0 := by
    have h : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [h]
    exact pow_ne_zero 3 h3
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hX3 : X ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hden1 : (9 * X ^ 2 : K) ≠ 0 := mul_ne_zero h9 hX2
  have hden2 : (27 * X ^ 3 : K) ≠ 0 := mul_ne_zero h27 hX3
  field_simp [hden1, hden2]
  rw [hY]
  ring

end ECDLP.R979
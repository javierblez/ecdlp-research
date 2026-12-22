import Mathlib.Tactic

/-!
# PID Control, LQR, Controllability, Observability, and Bilinear Transform

Five classical control-theory theorems:
1. PID control law linearity and zero fixed point.
2. Scalar LQR optimal feedback gain minimizes stage cost.
3. 2x2 controllability determinant criterion.
4. 2x2 observability determinant criterion.
5. Bilinear Tustin transform real-part numerator identity.
-/

namespace PIDLQRControllabilityObservabilityBilinear

theorem pid_linear {K : Type*} [CommRing K]
    (kp ki kd a e1 e2 i1 i2 d1 d2 : K) :
    let pid (e i d : K) := kp * e + ki * i + kd * d
    pid 0 0 0 = 0 ∧
      pid (e1 + a * e2) (i1 + a * i2) (d1 + a * d2) = pid e1 i1 d1 + a * pid e2 i2 d2 := by
  dsimp only; exact ⟨by ring, by ring⟩

theorem lqr_gain_min {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b p r x u : K) (hd : 0 < r + b ^ 2 * p) :
    let ustar := -(a * b * p * x) / (r + b ^ 2 * p)
    r * ustar ^ 2 + p * (a * x + b * ustar) ^ 2 ≤ r * u ^ 2 + p * (a * x + b * u) ^ 2 := by
  dsimp only
  set q := -(a * b * p * x) / (r + b ^ 2 * p)
  have hq : (r + b ^ 2 * p) * q = -(a * b * p * x) := mul_div_cancel₀ _ hd.ne'
  have hdiff : (r * u ^ 2 + p * (a * x + b * u) ^ 2) -
      (r * q ^ 2 + p * (a * x + b * q) ^ 2) = (r + b ^ 2 * p) * (u - q) ^ 2 := by
    linear_combination 2 * (u - q) * hq
  linarith [mul_nonneg hd.le (sq_nonneg (u - q))]

theorem ctrl_det_two {K : Type*} [CommRing K] (a00 a01 a10 a11 : K) :
    let C : Matrix (Fin 2) (Fin 2) K := !![0, a01; 1, a11]
    C.det = -a01 ∧ (C.det ≠ 0 ↔ a01 ≠ 0) := by
  dsimp only
  exact ⟨by rw [Matrix.det_fin_two]; simp, by rw [Matrix.det_fin_two]; simp⟩

theorem obs_det_two {K : Type*} [CommRing K] (a00 a01 a10 a11 : K) :
    let O : Matrix (Fin 2) (Fin 2) K := !![1, 0; a00, a01]
    O.det = a01 ∧ (O.det ≠ 0 ↔ a01 ≠ 0) := by
  dsimp only
  exact ⟨by rw [Matrix.det_fin_two]; simp, by rw [Matrix.det_fin_two]; simp⟩

theorem tustin_real_part {K : Type*} [Field K]
    (re im : K) (hden : (re + 1) ^ 2 + im ^ 2 ≠ 0) :
    ((re - 1) * (re + 1) + im * im) / ((re + 1) ^ 2 + im ^ 2) =
      (re ^ 2 + im ^ 2 - 1) / ((re + 1) ^ 2 + im ^ 2) := by
  congr 1; ring

end PIDLQRControllabilityObservabilityBilinear

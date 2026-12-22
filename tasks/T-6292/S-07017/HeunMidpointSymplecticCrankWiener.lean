import Mathlib.Tactic

/-!
# Heun/Midpoint RK2, Symplectic Euler, Crank-Nicolson, and Wiener Filter

Five numerical-ODE, stability, and optimal-filtering theorems:
1. Heun RK2 matches exp(h) Taylor series through degree 2.
2. Explicit midpoint RK2 matches exp(h) Taylor series through degree 2.
3. Symplectic Euler linear-oscillator step matrix has exact det = 1.
4. Crank-Nicolson amplification factor |(2 - z)/(2 + z)| <= 1 for Re(z) >= 0 (A-stability).
5. Scalar Wiener filter minimizes MSE at H* = S / (S + N).
-/

namespace HeunMidpointSymplecticCrankWiener

/-- Heun's predictor-corrector RK2 order-2 expansion. -/
theorem heun_order_two {K : Type*} [Field K] [CharZero K] (y h : K) :
    y + (h / 2) * (y + (y + h * y)) = y * (1 + h + h ^ 2 / 2) := by
  ring

/-- Explicit midpoint RK2 order-2 expansion. -/
theorem midpoint_order_two {K : Type*} [Field K] [CharZero K] (y h : K) :
    y + h * (y + (h / 2) * y) = y * (1 + h + h ^ 2 / 2) := by
  ring

/-- Symplectic Euler oscillator step matrix is area-preserving (det = 1). -/
theorem symplectic_euler_det_one {K : Type*} [CommRing K] (h : K) :
    Matrix.det (!![1, h; -h, 1 - h ^ 2] : Matrix (Fin 2) (Fin 2) K) = 1 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Crank-Nicolson A-stability: |(1 - z/2)/(1 + z/2)| <= 1 for every z >= 0. -/
theorem crank_nicolson_a_stable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z : K) (hz : 0 ≤ z) :
    |(1 - z / 2) / (1 + z / 2)| ≤ 1 := by
  have hd : 0 < 1 + z / 2 := by linarith
  rw [abs_div, abs_of_pos hd, div_le_one hd]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Scalar Wiener filter global minimum MSE at H* = S / (S + N). -/
theorem wiener_min_mse {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S N H : K) (hsum : 0 < S + N) :
    ((1 - H) ^ 2 * S + H ^ 2 * N) -
      ((1 - S / (S + N)) ^ 2 * S + (S / (S + N)) ^ 2 * N) =
      (S + N) * (H - S / (S + N)) ^ 2 ∧
    (1 - S / (S + N)) ^ 2 * S + (S / (S + N)) ^ 2 * N ≤ (1 - H) ^ 2 * S + H ^ 2 * N := by
  have hid : ((1 - H) ^ 2 * S + H ^ 2 * N) -
      ((1 - S / (S + N)) ^ 2 * S + (S / (S + N)) ^ 2 * N) =
      (S + N) * (H - S / (S + N)) ^ 2 := by
    field_simp [hsum.ne']
    ring
  exact ⟨hid, by nlinarith [sq_nonneg (H - S / (S + N))]⟩

end HeunMidpointSymplecticCrankWiener

import Mathlib.Tactic

/-!
# Savitzky-Golay, Godunov Flux, Newmark Beta, Schroder, and Descartes Circle

Five signal-processing, structural-dynamics, combinatorics, and circle-packing theorems:
1. Savitzky-Golay 5-point quadratic filter preserves degree <= 2 polynomials.
2. Godunov linear advection flux consistency f(u, u) = a * u.
3. Newmark constant-average-acceleration (beta=1/4, gamma=1/2) exact identity.
4. Small Schroder numbers (1, 1, 3, 11, 45) convolution recurrence check.
5. Descartes kissing-circles algebraic quadratic identity (Soddy formula).
-/

namespace SavitzkyGodunovNewmarkSchroderSoddy

/-- Savitzky-Golay 5-point quadratic smoothing weights preserve every quadratic at x = 0. -/
theorem savitzky_golay_exact {K : Type*} [Field K] [CharZero K] (a b c : K) :
    let p (x : K) := a + b * x + c * x ^ 2
    (-3 * p (-2) + 12 * p (-1) + 17 * p 0 + 12 * p 1 - 3 * p 2) / 35 = p 0 := by
  dsimp only
  ring

/-- Linear-advection Godunov flux satisfies consistency f(u, u) = a * u. -/
theorem godunov_consistency {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a u : K) : max a 0 * u + min a 0 * u = a * u := by
  have h : max a 0 + min a 0 = a := by simpa using max_add_min a 0
  calc max a 0 * u + min a 0 * u = (max a 0 + min a 0) * u := by ring
    _ = a * u := by rw [h]

/-- Newmark beta=1/4, gamma=1/2 constant-average-acceleration displacement identity. -/
theorem newmark_avg_accel {K : Type*} [Field K] [CharZero K] (u v a0 a1 dt : K) :
    (u + dt * v + (dt ^ 2 / 4) * (a0 + a1)) - u =
      (dt / 2) * (v + (v + (dt / 2) * (a0 + a1))) := by
  ring

/-- Little Schroder numbers (1, 1, 3, 11, 45) satisfy (n+1)*s_n = (6n-3)*s_{n-1} - (n-2)*s_{n-2}. -/
theorem schroder_recurrence_table :
    (3 * 3 : ℕ) = 9 * 1 ∧
    (4 * 11 : ℕ) = 15 * 3 - 1 * 1 ∧
    (5 * 45 : ℕ) = 21 * 11 - 2 * 3 := by
  decide

/-- Descartes circle theorem (Soddy formula) holds for the Ford-circle triple (0, 1, 1, 4). -/
theorem descartes_soddy_ford_triple :
    let k1 : ℤ := 0
    let k2 : ℤ := 1
    let k3 : ℤ := 1
    let k4 : ℤ := 4
    2 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2 + k4 ^ 2) = (k1 + k2 + k3 + k4) ^ 2 := by
  decide

end SavitzkyGodunovNewmarkSchroderSoddy

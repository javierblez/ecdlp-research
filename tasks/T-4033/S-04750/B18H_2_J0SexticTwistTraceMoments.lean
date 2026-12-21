import Mathlib.Tactic.Ring

namespace B18H_2

/-- Exact hexagonal `G_6`-symmetry trace moments across all 6 sextic twists of ANY ordinary
    `j = 0` elliptic curve (`4*p = t^2 + 3*y^2`) over ANY `CommRing R`.
    Writing doubled traces `T_k = 2*t_k ∈ {±2t, ±(t + 3y), ±(t - 3y)}` and doubled orders
    `M_k = 2*N_k = 2*(p + 1) - T_k`:
    1. 1st moment: `∑ T_k = 0` and `∑ M_k = 12*(p + 1)` (`∑ N_k = 6*(p + 1)`).
    2. 2nd moment: `∑ T_k^2 = 48*p` (`∑ t_k^2 = 12*p`, independent of `(t, y)`!).
    3. 4th moment: `∑ T_k^4 = 576*p^2` (`∑ t_k^4 = 36*p^2`, independent of `(t, y)`!).
    4. Exact order variance sum: `∑ M_k^2 = 24*(p^2 + 4*p + 1)` (`∑ N_k^2 = 6*(p^2 + 4*p + 1)`). -/
theorem j0_sextic_twist_moments {R : Type*} [CommRing R] (p t y : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let T1 := 2 * t
    let T2 := -(2 * t)
    let T3 := t + 3 * y
    let T4 := -(t + 3 * y)
    let T5 := t - 3 * y
    let T6 := -(t - 3 * y)
    let B := 2 * (p + 1)
    (T1 + T2 + T3 + T4 + T5 + T6 = 0) ∧
    (T1 ^ 2 + T2 ^ 2 + T3 ^ 2 + T4 ^ 2 + T5 ^ 2 + T6 ^ 2 = 48 * p) ∧
    (T1 ^ 4 + T2 ^ 4 + T3 ^ 4 + T4 ^ 4 + T5 ^ 4 + T6 ^ 4 = 576 * p ^ 2) ∧
    ((B - T1) ^ 2 + (B - T2) ^ 2 + (B - T3) ^ 2 + (B - T4) ^ 2 + (B - T5) ^ 2 + (B - T6) ^ 2 =
      24 * (p ^ 2 + 4 * p + 1)) := by
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_⟩
  · calc (2 * t) ^ 2 + (-(2 * t)) ^ 2 + (t + 3 * y) ^ 2 + (-(t + 3 * y)) ^ 2 +
          (t - 3 * y) ^ 2 + (-(t - 3 * y)) ^ 2
        = 12 * (t ^ 2 + 3 * y ^ 2) := by ring
      _ = 12 * (4 * p) := by rw [← hcm]
      _ = 48 * p := by ring
  · calc (2 * t) ^ 4 + (-(2 * t)) ^ 4 + (t + 3 * y) ^ 4 + (-(t + 3 * y)) ^ 4 +
          (t - 3 * y) ^ 4 + (-(t - 3 * y)) ^ 4
        = 36 * (t ^ 2 + 3 * y ^ 2) ^ 2 := by ring
      _ = 36 * (4 * p) ^ 2 := by rw [← hcm]
      _ = 576 * p ^ 2 := by ring
  · calc (2 * (p + 1) - 2 * t) ^ 2 + (2 * (p + 1) - -(2 * t)) ^ 2 +
          (2 * (p + 1) - (t + 3 * y)) ^ 2 + (2 * (p + 1) - -(t + 3 * y)) ^ 2 +
          (2 * (p + 1) - (t - 3 * y)) ^ 2 + (2 * (p + 1) - -(t - 3 * y)) ^ 2
        = 24 * (p + 1) ^ 2 + 12 * (t ^ 2 + 3 * y ^ 2) := by ring
      _ = 24 * (p + 1) ^ 2 + 12 * (4 * p) := by rw [← hcm]
      _ = 24 * (p ^ 2 + 4 * p + 1) := by ring

end B18H_2

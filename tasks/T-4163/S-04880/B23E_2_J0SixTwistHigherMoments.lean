import Mathlib.Tactic.Ring

namespace B23E_2

/-- `j = 0` Six-Sextic-Twist Higher Trace Moments (Degrees 3, 5, 6) & Trace-Square Characteristic
    Cubic over ANY `CommRing R` with Cornacchia norm `4*p = t^2 + 3*y^2`:
    1. Odd moments vanish: `∑ (2*t_k)^3 = 0` and `∑ (2*t_k)^5 = 0`.
    2. Exact trace-square characteristic cubic:
       `(4*Z - 4*t^2)*(4*Z - (t+3y)^2)*(4*Z - (t-3y)^2) = 64*(Z^3 - 6*p*Z^2 + 9*p^2*Z - (t^3 - 3*p*t)^2)`.
    3. Exact 6th moment: `∑_{k=0}^5 (2*t_k)^6 = 64 * (108*p^3 + 6*(t^3 - 3*p*t)^2)`! -/
theorem j0_six_twist_higher_moments {R : Type*} [CommRing R] (p t y Z : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let a0 := 2 * t; let a1 := -2 * t
    let a2 := t + 3 * y; let a3 := -(t + 3 * y)
    let a4 := t - 3 * y; let a5 := -(t - 3 * y)
    (a0 ^ 3 + a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 + a5 ^ 3 = 0) ∧
    (a0 ^ 5 + a1 ^ 5 + a2 ^ 5 + a3 ^ 5 + a4 ^ 5 + a5 ^ 5 = 0) ∧
    ((4 * Z - a0 ^ 2) * (4 * Z - a2 ^ 2) * (4 * Z - a4 ^ 2) =
      64 * (Z ^ 3 - 6 * p * Z ^ 2 + 9 * p ^ 2 * Z - (t ^ 3 - 3 * p * t) ^ 2)) ∧
    (a0 ^ 6 + a1 ^ 6 + a2 ^ 6 + a3 ^ 6 + a4 ^ 6 + a5 ^ 6 =
      64 * (108 * p ^ 3 + 6 * (t ^ 3 - 3 * p * t) ^ 2)) := by
  dsimp only
  have hy2 : 3 * y ^ 2 = 4 * p - t ^ 2 := by
    calc 3 * y ^ 2 = (t ^ 2 + 3 * y ^ 2) - t ^ 2 := by ring
      _ = 4 * p - t ^ 2 := by rw [← hcm]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · calc (4 * Z - (2 * t) ^ 2) * (4 * Z - (t + 3 * y) ^ 2) * (4 * Z - (t - 3 * y) ^ 2)
        = 64 * Z ^ 3 - 96 * (t ^ 2 + 3 * y ^ 2) * Z ^ 2 +
          36 * (t ^ 2 + 3 * y ^ 2) ^ 2 * Z - 4 * t ^ 2 * (t ^ 2 - 3 * (3 * y ^ 2)) ^ 2 := by ring
      _ = 64 * Z ^ 3 - 96 * (4 * p) * Z ^ 2 +
          36 * (4 * p) ^ 2 * Z - 4 * t ^ 2 * (t ^ 2 - 3 * (4 * p - t ^ 2)) ^ 2 := by rw [← hcm, hy2]
      _ = 64 * (Z ^ 3 - 6 * p * Z ^ 2 + 9 * p ^ 2 * Z - (t ^ 3 - 3 * p * t) ^ 2) := by ring
  · calc (2 * t) ^ 6 + (-2 * t) ^ 6 + (t + 3 * y) ^ 6 + (-(t + 3 * y)) ^ 6 +
          (t - 3 * y) ^ 6 + (-(t - 3 * y)) ^ 6
        = 132 * t ^ 6 + 180 * t ^ 4 * (3 * y ^ 2) + 540 * t ^ 2 * (3 * y ^ 2) ^ 2 +
          108 * (3 * y ^ 2) ^ 3 := by ring
      _ = 132 * t ^ 6 + 180 * t ^ 4 * (4 * p - t ^ 2) + 540 * t ^ 2 * (4 * p - t ^ 2) ^ 2 +
          108 * (4 * p - t ^ 2) ^ 3 := by rw [hy2]
      _ = 64 * (108 * p ^ 3 + 6 * (t ^ 3 - 3 * p * t) ^ 2) := by ring

end B23E_2

import Mathlib.Tactic.Ring

namespace B25G_2

/-- `j = 0` Subtower Order Factorization Theorem over ANY `CommRing R` (`4*p = t^2 + 3*y^2`):
    1. `#E(F_{p^2}) = #E(F_p) * #E'(F_p)` (`(p+1-t)*(p+1+t) = p^2 + 1 - (t^2 - 2*p)`).
    2. `#E(F_{p^6}) = #E(F_{p^3}) * #E'(F_{p^3})` (`(p^3+1-t_3)*(p^3+1+t_3) = p^6 + 1 - (t_3^2 - 2*p^3)`).
    3. Both cubic-twist triple products match `#E(F_{p^3})` and its quadratic twist `#E'(F_{p^3})`! -/
theorem j0_subtower_fp6_fp3_factorization {R : Type*} [CommRing R] (p t y : R)
    (hcm : 4 * p = t ^ 2 + 3 * y ^ 2) :
    let t2 := t ^ 2 - 2 * p
    let t3 := t ^ 3 - 3 * p * t
    let t6 := t3 ^ 2 - 2 * p ^ 3
    ((p + 1 - t) * (p + 1 + t) = p ^ 2 + 1 - t2) ∧
    ((p ^ 3 + 1 - t3) * (p ^ 3 + 1 + t3) = p ^ 6 + 1 - t6) ∧
    (4 * (p + 1 - t) * (2 * (p + 1) + (t + 3 * y)) * (2 * (p + 1) + (t - 3 * y)) = 16 * (p ^ 3 + 1 - t3)) ∧
    (4 * (p + 1 + t) * (2 * (p + 1) - (t + 3 * y)) * (2 * (p + 1) - (t - 3 * y)) = 16 * (p ^ 3 + 1 + t3)) := by
  dsimp only
  have hy2 : 3 * y ^ 2 = 4 * p - t ^ 2 := by
    calc 3 * y ^ 2 = (t ^ 2 + 3 * y ^ 2) - t ^ 2 := by ring
      _ = 4 * p - t ^ 2 := by rw [← hcm]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · calc 4 * (p + 1 - t) * (2 * (p + 1) + (t + 3 * y)) * (2 * (p + 1) + (t - 3 * y))
        = 4 * (p + 1 - t) * (4 * (p + 1) ^ 2 + 4 * (p + 1) * t + t ^ 2 - 3 * (3 * y ^ 2)) := by ring
      _ = 4 * (p + 1 - t) * (4 * (p + 1) ^ 2 + 4 * (p + 1) * t + t ^ 2 - 3 * (4 * p - t ^ 2)) := by rw [hy2]
      _ = 16 * (p ^ 3 + 1 - (t ^ 3 - 3 * p * t)) := by ring
  · calc 4 * (p + 1 + t) * (2 * (p + 1) - (t + 3 * y)) * (2 * (p + 1) - (t - 3 * y))
        = 4 * (p + 1 + t) * (4 * (p + 1) ^ 2 - 4 * (p + 1) * t + t ^ 2 - 3 * (3 * y ^ 2)) := by ring
      _ = 4 * (p + 1 + t) * (4 * (p + 1) ^ 2 - 4 * (p + 1) * t + t ^ 2 - 3 * (4 * p - t ^ 2)) := by rw [hy2]
      _ = 16 * (p ^ 3 + 1 + (t ^ 3 - 3 * p * t)) := by ring

end B25G_2

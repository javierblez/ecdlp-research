import Mathlib

/-!
# T-7351: J0-Velu-3Isogeny.2

Mod-p isomorphism `iota : E_b -> E_{-27b}`, `(x, y) -> (s^2 x, s^3 y)`,
defined when `s^2 + 3 = q * p` (so `s^2 = -3 mod p`).  The theorem
`ECDLP.R351J0.H2` proves that points of `y^2 = x^3 + b` map to points of
`Y^2 = X^3 - 27 b` under this substitution.
-/

namespace ECDLP
namespace R351J0

/-- `ECDLP.R351J0.H2`: if `y^2 = x^3 + b` and `s^2 + 3 = q*p`, then
`(s^3 y)^2 - ((s^2 x)^3 - 27 b)` is divisible by `p`. -/
theorem H2 (p q s x y b : Int)
    (hs : s ^ 2 + 3 = q * p) (hy : y ^ 2 = x ^ 3 + b) :
    p ∣ (s ^ 3 * y) ^ 2 - ((s ^ 2 * x) ^ 3 - 27 * b) := by
  -- p divides s^2 + 3 = s^2 - (-3).
  have hp : p ∣ s ^ 2 + 3 := ⟨q, by rw [hs, mul_comm]⟩
  -- Hence p divides s^6 + 27 = (s^2)^3 + 27.
  have hs6 : p ∣ s ^ 6 + 27 := by
    have hfac : s ^ 6 + 27 = (s ^ 2 + 3) * (s ^ 4 - 3 * s ^ 2 + 9) := by
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_left hp (s ^ 4 - 3 * s ^ 2 + 9)
  -- Multiply by b and rewrite the target expression using y^2 = x^3 + b.
  have hb : p ∣ b * (s ^ 6 + 27) := by
    rw [mul_comm]
    exact dvd_mul_of_dvd_left hs6 b
  have heq :
      (s ^ 3 * y) ^ 2 - ((s ^ 2 * x) ^ 3 - 27 * b) = b * (s ^ 6 + 27) := by
    calc
      (s ^ 3 * y) ^ 2 - ((s ^ 2 * x) ^ 3 - 27 * b)
          = s ^ 6 * y ^ 2 - s ^ 6 * x ^ 3 + 27 * b := by ring
      _ = s ^ 6 * (x ^ 3 + b) - s ^ 6 * x ^ 3 + 27 * b := by rw [hy]
      _ = b * (s ^ 6 + 27) := by ring
  rw [heq]
  exact hb

end R351J0
end ECDLP

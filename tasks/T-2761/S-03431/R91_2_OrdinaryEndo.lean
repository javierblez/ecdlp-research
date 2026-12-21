import Mathlib

namespace R91_2_OrdinaryEndo

/-- Primitive cube root of unity in `ZMod p` (prime `p`) satisfies `beta^2 + beta + 1 = 0`. -/
theorem cube_root_minimal_poly (p : ℕ) [Fact p.Prime] (beta : ZMod p)
    (h3 : beta ^ 3 = 1) (hne : beta ≠ 1) :
    beta ^ 2 + beta + 1 = 0 := by
  have hfac : (beta - 1) * (beta ^ 2 + beta + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp hfac with hm | hq
  · exact absurd (sub_eq_zero.mp hm) hne
  · exact hq

/-- Endomorphism characteristic relation: if `phi^2 + phi + 1 = 0` on `ZMod r`, then
`phi^3 = 1` and `(phi + 1)^2 = phi`. -/
theorem endo_char_poly_consequences (r : ℕ) (lam : ZMod r)
    (h : lam ^ 2 + lam + 1 = 0) :
    lam ^ 3 = 1 ∧ (lam + 1) ^ 2 = lam := by
  constructor
  · linear_combination (lam - 1) * h
  · linear_combination h

end R91_2_OrdinaryEndo

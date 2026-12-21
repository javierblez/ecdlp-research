import Mathlib

/-- If `t * R = T + m * N`, then `t * R - T = m * N`, so `t * R ≡ T (mod N)`. -/
theorem mont_redc_congruence (T m R N t : ℤ) (h : t * R = T + m * N) :
    t * R - T = m * N := by
  rw [h]
  ring

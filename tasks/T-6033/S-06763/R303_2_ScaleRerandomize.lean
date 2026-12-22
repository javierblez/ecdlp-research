import Mathlib.Tactic

namespace ECDLP.R303

/-- Multiplicative affine random self-reducibility of ECDLP modulo group order `n`. -/
theorem ecdlp_scale_rerandomize {G : Type*} [AddCommGroup G]
    (G0 Q : G) (d s sinv r m n : ℤ)
    (hQ : Q = d • G0) (hn : n • G0 = 0) (hinv : s * sinv = 1 + m * n) :
    (sinv * (s * d + r) - sinv * r) • G0 = Q := by
  have h1 : sinv * (s * d + r) - sinv * r = d + (m * d) * n := by
    linear_combination d * hinv
  rw [h1, add_zsmul, mul_zsmul, hn, smul_zero, add_zero, hQ]

end ECDLP.R303

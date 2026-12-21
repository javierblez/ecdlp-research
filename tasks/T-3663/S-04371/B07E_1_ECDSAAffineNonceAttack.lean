import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B07E_1

/-- Exact ECDSA private-key recovery under affine nonce correlation `k2 = α * k1 + β`
    (e.g., LCG PRNG nonces): eliminating `k1, k2` from `s1*k1 = h1 + r1*d` and `s2*k2 = h2 + r2*d`
    yields `(s1*r2 - α*s2*r1)*d = α*s2*h1 - s1*h2 + β*s1*s2`. -/
theorem ecdsa_affine_nonce_key_recovery (k1 k2 d r1 r2 h1 h2 s1 s2 alpha beta : ℤ)
    (hsig1 : s1 * k1 = h1 + r1 * d)
    (hsig2 : s2 * k2 = h2 + r2 * d)
    (haff : k2 = alpha * k1 + beta) :
    (s1 * r2 - alpha * s2 * r1) * d = alpha * s2 * h1 - s1 * h2 + beta * s1 * s2 := by
  have e1 : alpha * s2 * (s1 * k1) = alpha * s2 * (h1 + r1 * d) := congrArg (alpha * s2 * ·) hsig1
  have e2 : s1 * (s2 * k2) = s1 * (h2 + r2 * d) := congrArg (s1 * ·) hsig2
  rw [haff] at e2
  nlinarith

/-- Specialization to counter-incremented nonces `k2 = k1 + δ` (`α = 1, β = δ`). -/
theorem ecdsa_counter_nonce_key_recovery (k1 k2 d r1 r2 h1 h2 s1 s2 delta : ℤ)
    (hsig1 : s1 * k1 = h1 + r1 * d)
    (hsig2 : s2 * k2 = h2 + r2 * d)
    (hcnt : k2 = k1 + delta) :
    (s1 * r2 - s2 * r1) * d = s2 * h1 - s1 * h2 + delta * s1 * s2 := by
  have h := ecdsa_affine_nonce_key_recovery k1 k2 d r1 r2 h1 h2 s1 s2 1 delta hsig1 hsig2 (by linarith)
  linarith

end B07E_1

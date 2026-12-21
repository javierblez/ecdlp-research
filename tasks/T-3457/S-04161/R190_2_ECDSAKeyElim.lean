import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace R190_2

/-- ECDSA nonce-reuse private-key elimination: eliminating the shared nonce k from
    s1 * k = h1 + r * d and s2 * k = h2 + r * d yields r * (s2 - s1) * d = s1 * h2 - s2 * h1. -/
theorem ecdsa_nonce_reuse_key_elim (k d r h1 h2 s1 s2 : ℤ)
    (hsig1 : s1 * k = h1 + r * d) (hsig2 : s2 * k = h2 + r * d) :
    r * (s2 - s1) * d = s1 * h2 - s2 * h1 := by
  have h1 : s2 * (s1 * k) = s2 * (h1 + r * d) := congrArg (s2 * ·) hsig1
  have h2 : s1 * (s2 * k) = s1 * (h2 + r * d) := congrArg (s1 * ·) hsig2
  nlinarith

end R190_2

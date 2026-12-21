import Mathlib.Tactic.Linarith

namespace R190_1

/-- Two ECDSA signatures sharing the same nonce k (hence identical r = x(k*G) mod n)
    satisfy (s1 - s2) * k = h1 - h2, eliminating the private key d. -/
theorem ecdsa_nonce_reuse_diff (k d r h1 h2 s1 s2 : ℤ)
    (hsig1 : s1 * k = h1 + r * d) (hsig2 : s2 * k = h2 + r * d) :
    (s1 - s2) * k = h1 - h2 := by
  linarith

end R190_1

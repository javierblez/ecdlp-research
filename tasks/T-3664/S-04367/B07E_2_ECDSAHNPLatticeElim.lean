import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B07E_2

/-- Partial-nonce-leakage Hidden Number Problem (HNP) form: when MSB part `hi` of nonce
    `k = M * hi + lo` is known, ECDSA verification `s * k = h + r * d` rearranges to
    `s * lo - r * d = h - s * M * hi`. -/
theorem ecdsa_msb_leak_hnp_form (M hi lo d r h s : ℤ)
    (hsig : s * (M * hi + lo) = h + r * d) :
    s * lo - r * d = h - s * M * hi := by
  nlinarith

/-- Two-signature HNP private-key elimination: eliminating `d` from two partial-leakage ECDSA
    signatures produces a direct linear equation in the two small unknown nonce tails `lo1, lo2`. -/
theorem ecdsa_hnp_two_sig_elim (M hi1 lo1 hi2 lo2 d r1 r2 h1 h2 s1 s2 : ℤ)
    (hsig1 : s1 * (M * hi1 + lo1) = h1 + r1 * d)
    (hsig2 : s2 * (M * hi2 + lo2) = h2 + r2 * d) :
    r2 * s1 * lo1 - r1 * s2 * lo2 =
      r2 * (h1 - s1 * M * hi1) - r1 * (h2 - s2 * M * hi2) := by
  have e1 := ecdsa_msb_leak_hnp_form M hi1 lo1 d r1 h1 s1 hsig1
  have e2 := ecdsa_msb_leak_hnp_form M hi2 lo2 d r2 h2 s2 hsig2
  have m1 : r2 * (s1 * lo1 - r1 * d) = r2 * (h1 - s1 * M * hi1) := congrArg (r2 * ·) e1
  have m2 : r1 * (s2 * lo2 - r2 * d) = r1 * (h2 - s2 * M * hi2) := congrArg (r1 * ·) e2
  nlinarith

end B07E_2

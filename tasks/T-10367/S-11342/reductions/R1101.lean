import Mathlib

namespace ECDLP.R1101

/-- ECDLP.R1101.H3: Safe-Prime Collapse Lemma.

For any safe prime r = 2*q + 1 with q >= 2, any divisor
d in {1, 2, q, 2*q} of r - 1 = 2*q, and T1, T2 : Nat satisfying
T1^2 >= d and d * T2^2 >= 2*q, the Cheon two-stage work satisfies
T1^2 + T2^2 >= q + 1. -/
theorem H3 (q d T1 T2 : Nat)
    (hq : 2 <= q)
    (hd : d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q)
    (hT1 : T1 ^ 2 >= d)
    (hT2 : d * T2 ^ 2 >= 2 * q) :
    T1 ^ 2 + T2 ^ 2 >= q + 1 := by
  have hqpos : 0 < q := by omega
  rcases hd with hd | hd | hd | hd
  · -- Case d = 1.
    have h1 : T1 ^ 2 >= 1 := by simpa [hd] using hT1
    have h2 : T2 ^ 2 >= 2 * q := by simpa [hd] using hT2
    nlinarith
  · -- Case d = 2.
    have h2 : 2 * T2 ^ 2 >= 2 * q := by simpa [hd] using hT2
    have h3 : T2 ^ 2 >= q := by nlinarith
    have h1 : T1 ^ 2 >= 2 := by simpa [hd] using hT1
    nlinarith
  · -- Case d = q.
    have h1 : T1 ^ 2 >= q := by simpa [hd] using hT1
    have h2 : q * T2 ^ 2 >= 2 * q := by simpa [hd] using hT2
    have h3 : T2 ^ 2 >= 2 := by
      by_contra hlt
      have hle : T2 ^ 2 <= 1 := by omega
      have hmul : q * T2 ^ 2 <= q := by nlinarith
      nlinarith [hmul, h2, hqpos]
    nlinarith
  · -- Case d = 2*q.
    have h1 : T1 ^ 2 >= 2 * q := by simpa [hd] using hT1
    have h2 : T2 ^ 2 >= 0 := Nat.zero_le (T2 ^ 2)
    nlinarith

end ECDLP.R1101

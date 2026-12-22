import Mathlib

/-- From two ECDSA equations with the same nonce, the nonce and private scalar satisfy the reuse identities. -/
theorem ecdsa_nonce_reuse_extract {R : Type*} [CommRing R]
    (s1 s2 k z1 z2 r d : R)
    (h1 : s1 * k = z1 + r * d)
    (h2 : s2 * k = z2 + r * d) :
    (s1 - s2) * k = z1 - z2 ∧ r * (s1 - s2) * d = s2 * z1 - s1 * z2 := by
  constructor
  · calc
      (s1 - s2) * k = s1 * k - s2 * k := by ring
      _ = (z1 + r * d) - (z2 + r * d) := by rw [h1, h2]
      _ = z1 - z2 := by ring
  · have hz : s2 * (z1 + r * d) - s1 * (z2 + r * d) = 0 := by
      rw [← h1, ← h2]
      ring
    have hexpand : s2 * (z1 + r * d) - s1 * (z2 + r * d) =
        (s2 * z1 - s1 * z2) - r * (s1 - s2) * d := by
      ring
    rw [hexpand] at hz
    exact sub_eq_zero.mp hz |>.symm

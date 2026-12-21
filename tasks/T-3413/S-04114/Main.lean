import Mathlib

theorem schnorr_completeness {G : Type*} [AddCommGroup G] (P R Q : G) (ks kc c s : ℤ)
    (hR : R = ks • P) (hQ : Q = kc • P) (hs : s = ks + c * kc) : s • P = R + c • Q := by
  rw [hs, hR, hQ, add_smul, mul_smul]

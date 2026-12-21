import Mathlib

namespace T0104_R112_1

/-- Schnorr Adaptor Signature pre-signature completeness & completion soundness in any `AddCommGroup`:
`s_hat • P + T = (R + T) + e • Q`, and adding the adaptor witness `s = s_hat + t` yields a valid
standard Schnorr signature `s • P = (R + T) + e • Q`. -/
theorem adaptor_presig_and_complete {G : Type*} [AddCommGroup G]
    (P Q R T : G) (d k t e s_hat : ℤ)
    (hQ : Q = d • P) (hR : R = k • P) (hT : T = t • P) (hs : s_hat = k + e * d) :
    s_hat • P + T = (R + T) + e • Q ∧ (s_hat + t) • P = (R + T) + e • Q := by
  have h1 : s_hat • P + T = (R + T) + e • Q := by
    rw [hs, hR, hQ, add_zsmul, mul_zsmul]
    abel
  refine ⟨h1, ?_⟩
  rw [add_zsmul, ← hT]
  exact h1

end T0104_R112_1

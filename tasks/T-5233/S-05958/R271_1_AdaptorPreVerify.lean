import Mathlib.Tactic

namespace ECDLP.R271

/-- Schnorr adaptor pre-signature and completed-signature verification:
    adding secret adaptor `t` to `s_hat` yields a valid Schnorr signature for nonce `R + T`. -/
theorem adaptor_pre_and_complete {G : Type*} [AddCommGroup G]
    (P Q R T : G) (d k t e s_hat : ℤ)
    (hQ : Q = d • P) (hR : R = k • P) (hT : T = t • P)
    (hs : s_hat = k + e * d) :
    (s_hat • P = R + e • Q) ∧ ((s_hat + t) • P = (R + T) + e • Q) := by
  have h1 : s_hat • P = R + e • Q := by
    rw [hs, hR, hQ, add_zsmul, mul_zsmul]
  refine ⟨h1, ?_⟩
  rw [add_zsmul, h1, ← hT]
  abel

end ECDLP.R271

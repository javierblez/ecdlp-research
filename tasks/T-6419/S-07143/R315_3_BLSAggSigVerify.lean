import Mathlib.Tactic

namespace ECDLP.R315

/-- BLS same-message aggregate-signature verification completeness `e(sig1 + sig2, G2) = e(Hm, pk1 + pk2)`. -/
theorem bls_agg_sig_verify {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (e : G1 → G2 → GT) (Hm : G1) (G2_0 pk1 pk2 : G2) (sig1 sig2 : G1) (sk1 sk2 : ℤ)
    (hbil : ∀ u v : ℤ, e (u • Hm) (v • G2_0) = (u * v) • e Hm G2_0)
    (hpk1 : pk1 = sk1 • G2_0) (hpk2 : pk2 = sk2 • G2_0)
    (hsig1 : sig1 = sk1 • Hm) (hsig2 : sig2 = sk2 • Hm) :
    e (sig1 + sig2) G2_0 = e Hm (pk1 + pk2) := by
  subst hpk1 hpk2 hsig1 hsig2
  rw [← add_zsmul, ← add_zsmul]
  have h1 : e ((sk1 + sk2) • Hm) ((1 : ℤ) • G2_0) = ((sk1 + sk2) * 1) • e Hm G2_0 := hbil (sk1 + sk2) 1
  have h2 : e ((1 : ℤ) • Hm) ((sk1 + sk2) • G2_0) = (1 * (sk1 + sk2)) • e Hm G2_0 := hbil 1 (sk1 + sk2)
  rw [one_zsmul] at h1 h2
  rw [h1, h2]; congr 1; ring

end ECDLP.R315

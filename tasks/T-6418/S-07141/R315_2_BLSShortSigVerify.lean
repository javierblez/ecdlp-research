import Mathlib.Tactic

namespace ECDLP.R315

/-- BLS short-signature verification completeness `e(sk • Hm, G2) = e(Hm, sk • G2)`. -/
theorem bls_short_sig_verify {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (e : G1 → G2 → GT) (Hm : G1) (G2_0 pk : G2) (sig : G1) (sk : ℤ)
    (hbil : ∀ u v : ℤ, e (u • Hm) (v • G2_0) = (u * v) • e Hm G2_0)
    (hpk : pk = sk • G2_0) (hsig : sig = sk • Hm) :
    e sig G2_0 = e Hm pk := by
  subst hpk hsig
  have h1 : e (sk • Hm) ((1 : ℤ) • G2_0) = (sk * 1) • e Hm G2_0 := hbil sk 1
  have h2 : e ((1 : ℤ) • Hm) (sk • G2_0) = (1 * sk) • e Hm G2_0 := hbil 1 sk
  rw [one_zsmul] at h1 h2
  rw [h1, h2]; congr 1; ring

end ECDLP.R315

import Mathlib.Tactic

namespace ECDLP.R316

/-- MOV pairing reduction discrete-log transfer: `R = k • P` implies `e(R, Q) = k • e(P, Q)`. -/
theorem mov_hom_transfer {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (e : G1 → G2 → GT) (P R : G1) (Q : G2) (k : ℤ)
    (hbil : ∀ u v : ℤ, e (u • P) (v • Q) = (u * v) • e P Q)
    (hR : R = k • P) :
    e R Q = k • e P Q := by
  subst hR
  have h1 : e (k • P) ((1 : ℤ) • Q) = (k * 1) • e P Q := hbil k 1
  rw [one_zsmul, mul_one] at h1
  exact h1

end ECDLP.R316

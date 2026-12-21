import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

namespace B28H_2

/-- `j = 0` Bilinear Pairing `G_3`/`G_6`-Orbit Unit-Product Annihilation & GLV Verification Theorem
    over ANY `AddCommGroup G1, G2` and `CommGroup M`. -/
theorem j0_pairing_g6_orbit_and_glv {G1 G2 M : Type*}
    [AddCommGroup G1] [AddCommGroup G2] [CommGroup M]
    (e : G1 → G2 → M)
    (h0l : ∀ Q, e 0 Q = 1)
    (haddl : ∀ P1 P2 Q, e (P1 + P2) Q = e P1 Q * e P2 Q)
    (haddr : ∀ P Q1 Q2, e P (Q1 + Q2) = e P Q1 * e P Q2)
    (hsmull : ∀ (a : ℤ) P Q, e (a • P) Q = (e P Q) ^ a)
    (hsmulr : ∀ (b : ℤ) P Q, e P (b • Q) = (e P Q) ^ b)
    (φ1 : G1 →+ G1) (φ2 : G2 →+ G2) (lam k1 k2 : ℤ)
    (P : G1) (Q : G2)
    (hcyc : φ1 (φ1 P) + φ1 P + P = 0)
    (hφ1 : φ1 P = lam • P) (hφ2 : φ2 Q = lam • Q) :
    (e P Q * e (φ1 P) Q * e (φ1 (φ1 P)) Q = 1) ∧
    (∀ X : G1, e (-X) Q = (e X Q)⁻¹) ∧
    (e P Q * e (-P) Q * e (φ1 P) Q * e (-(φ1 P)) Q * e (φ1 (φ1 P)) Q * e (-(φ1 (φ1 P))) Q = 1) ∧
    (e (k1 • P + k2 • φ1 P) Q = (e P Q) ^ (k1 + lam * k2)) ∧
    (e P (k1 • Q + k2 • φ2 Q) = (e P Q) ^ (k1 + lam * k2)) := by
  have hg3 : e P Q * e (φ1 P) Q * e (φ1 (φ1 P)) Q = 1 := by
    calc e P Q * e (φ1 P) Q * e (φ1 (φ1 P)) Q
        = e (φ1 (φ1 P)) Q * e (φ1 P) Q * e P Q := by
            rw [mul_comm (e P Q * e (φ1 P) Q), mul_comm (e P Q), mul_assoc]
      _ = e (φ1 (φ1 P) + φ1 P + P) Q := by rw [haddl, haddl]
      _ = e 0 Q := by rw [hcyc]
      _ = 1 := h0l Q
  have hneg : ∀ X : G1, e (-X) Q = (e X Q)⁻¹ := by
    intro X
    apply eq_inv_of_mul_eq_one_left
    rw [← haddl, neg_add_cancel, h0l Q]
  refine ⟨hg3, hneg, ?_, ?_, ?_⟩
  · rw [hneg P, hneg (φ1 P), hneg (φ1 (φ1 P))]
    simp only [mul_inv_cancel, one_mul]
  · rw [hφ1, ← mul_zsmul, mul_comm k2 lam, ← add_zsmul, hsmull]
  · rw [hφ2, ← mul_zsmul, mul_comm k2 lam, ← add_zsmul, hsmulr]

end B28H_2

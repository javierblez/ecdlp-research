import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B56A_1

private theorem zmod3_sq_sum_zero :
    ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide

/-- `j = 1728` Inert-Prime `l = 3` (`3 ≡ 3 mod 4`) Symplectic Weil Pairing Theorem:
    Gaussian Isometry `e(φ P, φ Q) = e(P, Q)`, Quadratic-Norm Self-Pairing `e(P, φ P) = ζ^(a^2 + b^2)`
    & Verheul Distortion Non-Degeneracy `e(P, φ P) = 1 ↔ 3 ∣ a ∧ 3 ∣ b`. -/
theorem j1728_e3_weil_pairing_verheul_distortion
    {G M : Type*} [AddCommGroup G] [CommGroup M]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P)
    (e : G → G → M)
    (halt : ∀ P : G, e P P = 1)
    (haddL : ∀ P Q R : G, e (P + Q) R = e P R * e Q R)
    (haddR : ∀ P Q R : G, e P (Q + R) = e P Q * e P R)
    (hsmulL : ∀ (k : ℤ) (P Q : G), e (k • P) Q = (e P Q) ^ k)
    (hsmulR : ∀ (k : ℤ) (P Q : G), e P (k • Q) = (e P Q) ^ k)
    (hadj : ∀ P Q : G, e (φ P) Q = e P (-φ Q)) :
    (∀ P Q : G, e (φ P) (φ Q) = e P Q) ∧
    (∀ (P0 : G) (a b : ℤ),
      e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = (e P0 (φ P0)) ^ (a ^ 2 + b ^ 2)) ∧
    (∀ (P0 : G), (∀ k : ℤ, (e P0 (φ P0)) ^ k = 1 ↔ (3 : ℤ) ∣ k) →
      ∀ a b : ℤ,
        e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = 1 ↔ (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b) := by
  have hskew : ∀ P Q : G, e Q P = (e P Q)⁻¹ := fun P Q => by
    have h1 : e (P + Q) (P + Q) = 1 := halt (P + Q)
    rw [haddL, haddR, haddR, halt P, halt Q, one_mul, mul_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hnegR : ∀ P Q : G, e P (-Q) = (e P Q)⁻¹ := fun P Q => by
    have h1 := hsmulR (-1 : ℤ) P Q
    simpa using h1
  have hisom : ∀ P Q : G, e (φ P) (φ Q) = e P Q := fun P Q => by
    rw [hadj P (φ Q), hcm Q, neg_neg]
  have hself : ∀ (P0 : G) (a b : ℤ),
      e (a • P0 + b • φ P0) (φ (a • P0 + b • φ P0)) = (e P0 (φ P0)) ^ (a ^ 2 + b ^ 2) := by
    intro P0 a b
    have hphi : φ (a • P0 + b • φ P0) = a • φ P0 + (-b) • P0 := by
      rw [map_add, map_zsmul, map_zsmul, hcm P0, neg_zsmul, zsmul_neg]
    rw [hphi, haddL, haddR, haddR]
    simp only [hsmulL, hsmulR, halt P0, halt (φ P0), one_zpow, mul_one, one_mul]
    rw [hskew P0 (φ P0), inv_zpow, ← zpow_neg, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1; ring
  refine ⟨hisom, hself, ?_⟩
  intro P0 hord a b
  rw [hself P0 a b, hord]
  constructor
  · intro hdiv
    have hz : ((a : ZMod 3)) ^ 2 + ((b : ZMod 3)) ^ 2 = 0 := by
      have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hdiv
      push_cast at hcast; exact hcast
    obtain ⟨ha0, hb0⟩ := zmod3_sq_sum_zero (a : ZMod 3) (b : ZMod 3) hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha0, (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb0⟩
  · rintro ⟨⟨ka, rfl⟩, ⟨kb, rfl⟩⟩
    exact ⟨3 * (ka ^ 2 + kb ^ 2), by ring⟩

end B56A_1

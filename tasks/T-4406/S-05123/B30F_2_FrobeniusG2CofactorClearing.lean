import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B30F_2

/-- Frobenius-Accelerated `BLS12` & `BN` `G_2` Cofactor-Clearing Theorem over ANY `AddCommGroup G`. -/
theorem frobenius_accelerated_g2_cofactor_clearing {G : Type*} [AddCommGroup G]
    (ψ : G →+ G) (u p t r h2_bls h2_bn : ℤ) (Q1 Q2 : G)
    (hψ1 : ψ Q1 = p • Q1) (hψ2 : ψ Q2 = p • Q2)
    (hbls_eq : 3 * h2_bls = (u - 1) ^ 2 * (p + t) + 3)
    (hbls_ord : (h2_bls * r) • Q1 = 0)
    (hbn_eq : h2_bn = p + 6 * u ^ 2)
    (hbn_ord : (h2_bn * r) • Q2 = 0) :
    let Q_bls := ((u - 1) ^ 2) • (ψ Q1 + t • Q1) + (3 : ℤ) • Q1
    let Q_bn := ψ Q2 + (6 * u ^ 2) • Q2
    (Q_bls = (3 * h2_bls) • Q1 ∧ r • Q_bls = 0) ∧
    (Q_bn = h2_bn • Q2 ∧ r • Q_bn = 0) := by
  dsimp only
  have h1 : ((u - 1) ^ 2) • (ψ Q1 + t • Q1) + (3 : ℤ) • Q1 = (3 * h2_bls) • Q1 := by
    rw [hψ1, ← add_zsmul, ← mul_zsmul, ← add_zsmul, ← hbls_eq]
  have h2 : ψ Q2 + (6 * u ^ 2) • Q2 = h2_bn • Q2 := by
    rw [hψ2, ← add_zsmul, ← hbn_eq]
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
  · rw [h1, ← mul_zsmul]
    have hc : r * (3 * h2_bls) = 3 * (h2_bls * r) := by ring
    rw [hc, mul_zsmul, hbls_ord, zsmul_zero]
  · rw [h2, ← mul_zsmul, mul_comm r h2_bn, hbn_ord]

end B30F_2

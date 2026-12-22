import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B40H_1

/-- Universal `j = 0` Dual-Group `G_1`-GLV `×` `G_2`-GLS Simultaneous Bilinear Pairing Evaluation
    & Frobenius-Eigenvalue Consistency Theorem over ANY Bilinear Pairing `e : G1 → G2 → GT`. -/
theorem j0_glv_gls_dual_pairing_eval
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (he_add1 : ∀ A B C, e (A + B) C = e A C * e B C)
    (he_add2 : ∀ A B C, e A (B + C) = e A B * e A C)
    (he_z1 : ∀ (k : ℤ) A B, e (k • A) B = (e A B) ^ k)
    (he_z2 : ∀ (k : ℤ) A B, e A (k • B) = (e A B) ^ k)
    (φ1 : G1 →+ G1) (ψ2 : G2 →+ G2) (frobT : GT →* GT)
    (P : G1) (Q : G2) (lam u : ℤ)
    (hφP : φ1 P = lam • P) (hcyc : φ1 (φ1 P) + φ1 P + P = 0)
    (hψQ : ψ2 Q = u • Q) (hfrob : e P (ψ2 Q) = frobT (e P Q)) :
    (∀ k1 k2 l1 l2 : ℤ,
      e (k1 • P + k2 • φ1 P) (l1 • Q + l2 • ψ2 Q) =
      (e P Q) ^ ((k1 + k2 * lam) * l1) * (frobT (e P Q)) ^ ((k1 + k2 * lam) * l2)) ∧
    (∀ k1 k2 l1 l2 : ℤ,
      e (k1 • P + k2 • φ1 P) (l1 • Q + l2 • ψ2 Q) =
      (e P Q) ^ ((k1 + k2 * lam) * (l1 + l2 * u))) ∧
    (frobT (e P Q) = (e P Q) ^ u ∧ e (φ1 (φ1 P)) Q * e (φ1 P) Q * e P Q = 1) := by
  have hf_eq : frobT (e P Q) = (e P Q) ^ u := by rw [← hfrob, hψQ, he_z2]
  have h1 : ∀ k1 k2 l1 l2 : ℤ,
      e (k1 • P + k2 • φ1 P) (l1 • Q + l2 • ψ2 Q) =
      (e P Q) ^ ((k1 + k2 * lam) * l1) * (frobT (e P Q)) ^ ((k1 + k2 * lam) * l2) := by
    intro k1 k2 l1 l2
    have hL : k1 • P + k2 • φ1 P = (k1 + k2 * lam) • P := by
      rw [hφP, ← mul_zsmul, ← add_zsmul]
    rw [hL, he_add2, he_z1, he_z2, he_z1, he_z2, hfrob, ← zpow_mul, ← zpow_mul,
        mul_comm l1 (k1 + k2 * lam), mul_comm l2 (k1 + k2 * lam)]
  refine ⟨h1, ?_, hf_eq, ?_⟩
  · intro k1 k2 l1 l2
    rw [h1 k1 k2 l1 l2, hf_eq, ← zpow_mul, ← zpow_add]
    congr 1; ring
  · have hzero : e (0 : G1) Q = 1 := by
      have h := he_z1 0 P Q
      rw [zero_zsmul, zpow_zero] at h
      exact h
    rw [← he_add1, ← he_add1, hcyc, hzero]

end B40H_1

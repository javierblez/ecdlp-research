import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Abel

namespace B102G_2

def IPP {G1 G2 GT : Type*} [AddCommGroup GT] (e : G1 → G2 → GT)
    (m : ℕ) (v1 : ℕ → G1) (v2 : ℕ → G2) : GT :=
  ∑ i ∈ Finset.range m, e (v1 i) (v2 i)

/-- `Dory` (Lee, TCC 2021) Transparent `O(log N)` Bilinear Inner-Pairing-Product Argument:
    2-to-1 IPP Folding, Auxiliary SRS Folding & 4-in-1 Combined Pairing Compression Theorem. -/
theorem dory_transparent_pairing_inner_product
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (hT_one : ∀ (Z : GT), smulT 1 Z = Z)
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 + e P Q2)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (m : ℕ) (v1 : ℕ → G1) (v2 : ℕ → G2) (β β_inv : F),
      β * β_inv = 1 →
      let v1' := fun i => smul1 β (v1 i) + v1 (m + i)
      let v2' := fun i => smul2 β_inv (v2 i) + v2 (m + i)
      IPP e m v1' v2' =
        IPP e (2 * m) v1 v2 +
        smulT β (IPP e m v1 (fun i => v2 (m + i))) +
        smulT β_inv (IPP e m (fun i => v1 (m + i)) v2)) ∧
    (∀ (m : ℕ) (v1 Γ1 : ℕ → G1) (v2 Γ2 : ℕ → G2) (β β_inv α α_inv : F),
      β * β_inv = 1 → α * α_inv = 1 →
      let v1' := fun i => smul1 β (v1 i) + v1 (m + i)
      let v2' := fun i => smul2 β_inv (v2 i) + v2 (m + i)
      let Γ1' := fun i => smul1 α (Γ1 i) + Γ1 (m + i)
      let Γ2' := fun i => smul2 α_inv (Γ2 i) + Γ2 (m + i)
      IPP e m Γ1' Γ2' =
        IPP e (2 * m) Γ1 Γ2 +
        smulT α (IPP e m Γ1 (fun i => Γ2 (m + i))) +
        smulT α_inv (IPP e m (fun i => Γ1 (m + i)) Γ2) ∧
      IPP e m (fun i => v1' i + Γ1' i) (fun i => v2' i + Γ2' i) =
        IPP e m v1' v2' + IPP e m v1' Γ2' + IPP e m Γ1' v2' + IPP e m Γ1' Γ2') := by
  have hT_zeroR : ∀ a : F, smulT a 0 = 0 := fun a => by
    have h := hT_addR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smulT a 0) (by rw [add_zero]; exact h.symm)
  have hT_sumR : ∀ (a : F) (M : ℕ) (g : ℕ → GT),
      smulT a (∑ i ∈ Finset.range M, g i) = ∑ i ∈ Finset.range M, smulT a (g i) := by
    intro a M g
    induction M with
    | zero => simp [hT_zeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hT_addR, ih]
  have hfold : ∀ (m : ℕ) (u1 : ℕ → G1) (u2 : ℕ → G2) (c c_inv : F),
      c * c_inv = 1 →
      IPP e m (fun i => smul1 c (u1 i) + u1 (m + i)) (fun i => smul2 c_inv (u2 i) + u2 (m + i)) =
        IPP e (2 * m) u1 u2 +
        smulT c (IPP e m u1 (fun i => u2 (m + i))) +
        smulT c_inv (IPP e m (fun i => u1 (m + i)) u2) := by
    intro m u1 u2 c c_inv hc
    dsimp only [IPP]
    have h2m : 2 * m = m + m := by omega
    rw [h2m, Finset.sum_range_add, hT_sumR, hT_sumR,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he_addL, he_addR, he_addR, he_smulL, he_smulR, he_smulL, he_smulR, ← hT_mul, hc, hT_one]
    abel
  refine ⟨hfold, ?_⟩
  intro m v1 Γ1 v2 Γ2 β β_inv α α_inv _ hα v1' v2' Γ1' Γ2'
  refine ⟨hfold m Γ1 Γ2 α α_inv hα, ?_⟩
  dsimp only [IPP]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he_addL (v1' i) (Γ1' i), he_addR (v1' i) (v2' i) (Γ2' i), he_addR (Γ1' i) (v2' i) (Γ2' i)]
  abel

end B102G_2

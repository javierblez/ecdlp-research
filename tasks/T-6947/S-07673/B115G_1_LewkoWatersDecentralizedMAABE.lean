import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B115G_1

/-- `Lewko-Waters` (EUROCRYPT 2011) Decentralized Multi-Authority `ABE` (`MA-ABE`):
    Per-Authority Secret Cancellation, LSSS Decryption Completeness & Cross-GID Collusion Residual Theorem. -/
theorem lewko_waters_decentralized_ma_abe
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (α y lam w r : F) (G1_g H_gid : G1) (G2_g : G2),
      let K := smul1 α G1_g + smul1 y H_gid
      let C1 := smulT (lam + r * α) (e G1_g G2_g)
      let C2 := smul2 r G2_g
      let C3 := smul2 (r * y + w) G2_g
      C1 - e K C2 + e H_gid C3 = smulT lam (e G1_g G2_g) + smulT w (e H_gid G2_g)) ∧
    (∀ (S : Finset ℕ) (s : F) (α y lam w r c : ℕ → F) (G1_g H_gid : G1) (G2_g : G2) (M : GT),
      (∑ i ∈ S, c i * lam i) = s →
      (∑ i ∈ S, c i * w i) = 0 →
      let C0 := M + smulT s (e G1_g G2_g)
      let row := fun i =>
        smulT (lam i + r i * α i) (e G1_g G2_g) -
        e (smul1 (α i) G1_g + smul1 (y i) H_gid) (smul2 (r i) G2_g) +
        e H_gid (smul2 (r i * y i + w i) G2_g)
      C0 - (∑ i ∈ S, smulT (c i) (row i)) = M) ∧
    (∀ (S1 S2 : Finset ℕ) (s : F) (α y lam w r c : ℕ → F) (G1_g H1 H2 : G1) (G2_g : G2) (M : GT),
      (∑ i ∈ S1, c i * lam i) + (∑ j ∈ S2, c j * lam j) = s →
      let C0 := M + smulT s (e G1_g G2_g)
      let row := fun (H_u : G1) (i : ℕ) =>
        smulT (lam i + r i * α i) (e G1_g G2_g) -
        e (smul1 (α i) G1_g + smul1 (y i) H_u) (smul2 (r i) G2_g) +
        e H_u (smul2 (r i * y i + w i) G2_g)
      C0 - ((∑ i ∈ S1, smulT (c i) (row H1 i)) + (∑ j ∈ S2, smulT (c j) (row H2 j))) =
        M - (smulT (∑ i ∈ S1, c i * w i) (e H1 G2_g) + smulT (∑ j ∈ S2, c j * w j) (e H2 G2_g))) := by
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (S : Finset ℕ) (f : ℕ → F) (Z : GT),
      (∑ i ∈ S, smulT (f i) Z) = smulT (∑ i ∈ S, f i) Z := by
    intro S f Z
    induction S using Finset.induction_on with
    | empty => simp [hT_zeroL]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← hT_addL]
  have hrow : ∀ (α y lam w r : F) (G1_g H_gid : G1) (G2_g : G2),
      smulT (lam + r * α) (e G1_g G2_g) -
        e (smul1 α G1_g + smul1 y H_gid) (smul2 r G2_g) +
        e H_gid (smul2 (r * y + w) G2_g) =
        smulT lam (e G1_g G2_g) + smulT w (e H_gid G2_g) := by
    intro α y lam w r G1_g H_gid G2_g
    rw [he_addL, he_smulL, he_smulR, he_smulL, he_smulR, he_smulR,
      hT_addL lam (r * α), hT_addL (r * y) w,
      ← hT_mul α r, ← hT_mul y r, mul_comm α r, mul_comm y r]
    abel
  have hagg : ∀ (S : Finset ℕ) (α y lam w r c : ℕ → F) (G1_g H_u : G1) (G2_g : G2),
      (∑ i ∈ S, smulT (c i) (
        smulT (lam i + r i * α i) (e G1_g G2_g) -
        e (smul1 (α i) G1_g + smul1 (y i) H_u) (smul2 (r i) G2_g) +
        e H_u (smul2 (r i * y i + w i) G2_g))) =
        smulT (∑ i ∈ S, c i * lam i) (e G1_g G2_g) + smulT (∑ i ∈ S, c i * w i) (e H_u G2_g) := by
    intro S α y lam w r c G1_g H_u G2_g
    rw [← hT_sumL, ← hT_sumL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrow, hT_addR, ← hT_mul, ← hT_mul]
  refine ⟨hrow, ?_, ?_⟩
  · intro S s α y lam w r c G1_g H_gid G2_g M hlam hw C0 row
    dsimp only [C0, row]
    rw [hagg, hlam, hw, hT_zeroL, add_zero]
    abel
  · intro S1 S2 s α y lam w r c G1_g H1 H2 G2_g M hlam C0 row
    dsimp only [C0, row]
    rw [hagg S1, hagg S2, ← hlam, hT_addL]
    abel

end B115G_1

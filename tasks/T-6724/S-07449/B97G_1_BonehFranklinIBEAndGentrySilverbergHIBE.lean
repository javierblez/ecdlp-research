import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B97G_1

/-- `Boneh-Franklin` IBE (CRYPTO 2001) & `Gentry-Silverberg` Depth-`d` Hierarchical IBE (ASIACRYPT 2002):
    Pairing Decryption Completeness, Arbitrary-Depth Delegation Cancellation & Multi-Recipient Batching. -/
theorem boneh_franklin_ibe_and_gentry_silverberg_hibe
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (s r : F) (Q_ID : G1) (G2_g : G2),
      let P_pub := smul2 s G2_g
      let d_ID := smul1 s Q_ID
      let U := smul2 r G2_g
      e d_ID U = smulT r (e Q_ID P_pub)) ∧
    (∀ (d : ℕ) (r : F) (s : ℕ → F) (P : ℕ → G1) (G2_g : G2),
      let S_d := smul1 (s 0) (P 0) + ∑ j ∈ Finset.range d, smul1 (s (j + 1)) (P (j + 1))
      let Q := fun j => smul2 (s j) G2_g
      let U0 := smul2 r G2_g
      let U := fun j => smul1 r (P j)
      e S_d U0 - (∑ j ∈ Finset.range d, e (U (j + 1)) (Q (j + 1))) = smulT r (e (P 0) (Q 0))) ∧
    (∀ (m : ℕ) (s r : F) (w : ℕ → F) (Q_id : ℕ → G1) (G2_g : G2),
      e (∑ i ∈ Finset.range m, smul1 (w i) (smul1 s (Q_id i))) (smul2 r G2_g) =
      ∑ i ∈ Finset.range m, smulT (w i * r) (e (Q_id i) (smul2 s G2_g))) := by
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_sumL : ∀ (M : ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range M, f i) Q = ∑ i ∈ Finset.range M, e (f i) Q := by
    intro M f Q
    induction M with
    | zero => simp [he_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addL, ih]
  have hibe_step : ∀ (a b : F) (P : G1) (Q : G2),
      e (smul1 a P) (smul2 b Q) = smulT b (e P (smul2 a Q)) := fun a b P Q => by
    calc e (smul1 a P) (smul2 b Q)
        = smulT a (e P (smul2 b Q)) := he_smulL a P (smul2 b Q)
      _ = smulT a (smulT b (e P Q)) := by rw [he_smulR]
      _ = smulT (a * b) (e P Q) := (hT_mul a b (e P Q)).symm
      _ = smulT (b * a) (e P Q) := by rw [mul_comm]
      _ = smulT b (smulT a (e P Q)) := hT_mul b a (e P Q)
      _ = smulT b (e P (smul2 a Q)) := by rw [← he_smulR]
  refine ⟨?_, ?_, ?_⟩
  · intro s r Q_ID G2_g P_pub d_ID U
    exact hibe_step s r Q_ID G2_g
  · intro d r s P G2_g S_d Q U0 U
    dsimp only [S_d, Q, U0, U]
    rw [he_addL, he_sumL, hibe_step (s 0) r (P 0) G2_g]
    have hmatch : (∑ j ∈ Finset.range d, e (smul1 (s (j + 1)) (P (j + 1))) (smul2 r G2_g)) =
        ∑ j ∈ Finset.range d, e (smul1 r (P (j + 1))) (smul2 (s (j + 1)) G2_g) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he_smulL, he_smulR, ← hT_mul, he_smulL, he_smulR, ← hT_mul, mul_comm]
    rw [hmatch]
    abel
  · intro m s r w Q_id G2_g
    rw [he_sumL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he_smulL, hibe_step s r (Q_id i) G2_g, ← hT_mul]

end B97G_1

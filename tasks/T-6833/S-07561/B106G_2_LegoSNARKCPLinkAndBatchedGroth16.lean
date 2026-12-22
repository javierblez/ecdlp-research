import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B106G_2

/-- `LegoSNARK` (`CP-SNARK`, CCS 2019) Commit-and-Prove Pedersen-Groth16 Link Gadget &
    Randomized `m`-Proof `Groth16` Batch Verification Theorem. -/
theorem legosnark_cplink_and_batched_groth16
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addR : ∀ (a : F) (P1 P2 : G1), smul1 a (P1 + P2) = smul1 a P1 + smul1 a P2)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (m : ℕ) (A IC C : ℕ → G1) (B : ℕ → G2) (r : ℕ → F) (α β γ δ : F) (G1_g : G1) (G2_g : G2),
      (∀ i < m, e (A i) (B i) =
        e (smul1 α G1_g) (smul2 β G2_g) + e (IC i) (smul2 γ G2_g) + e (C i) (smul2 δ G2_g)) →
      (∑ i ∈ Finset.range m, e (smul1 (r i) (A i)) (B i)) =
        smulT (∑ i ∈ Finset.range m, r i) (e (smul1 α G1_g) (smul2 β G2_g)) +
        e (∑ i ∈ Finset.range m, smul1 (r i) (IC i)) (smul2 γ G2_g) +
        e (∑ i ∈ Finset.range m, smul1 (r i) (C i)) (smul2 δ G2_g)) ∧
    (∀ (k : ℕ) (w : ℕ → F) (ρ η a b : F) (U V : ℕ → G1) (H D : G1) (G2_g : G2),
      let C_ped := (∑ j ∈ Finset.range k, smul1 (w j) (U j)) + smul1 ρ H
      let C_snark := (∑ j ∈ Finset.range k, smul1 (w j) (V j)) + smul1 η D
      let K := fun j => smul1 a (U j) + smul1 b (V j)
      let KH := smul1 a H
      let KD := smul1 b D
      let π_link := (∑ j ∈ Finset.range k, smul1 (w j) (K j)) + smul1 ρ KH + smul1 η KD
      e π_link G2_g = e C_ped (smul2 a G2_g) + e C_snark (smul2 b G2_g)) := by
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (M : ℕ) (f : ℕ → F) (Z : GT),
      (∑ i ∈ Finset.range M, smulT (f i) Z) = smulT (∑ i ∈ Finset.range M, f i) Z := by
    intro M f Z
    induction M with
    | zero => simp [hT_zeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hT_addL]
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_sumL : ∀ (M : ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range M, f i) Q = ∑ i ∈ Finset.range M, e (f i) Q := by
    intro M f Q
    induction M with
    | zero => simp [he_zeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addL, ih]
  constructor
  · intro m A IC C B r α β γ δ G1_g G2_g hgroth
    rw [← hT_sumL, he_sumL, he_sumL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [he_smulL (r i) (A i), hgroth i (Finset.mem_range.mp hi), hT_addR, hT_addR,
      he_smulL (r i) (IC i), he_smulL (r i) (C i)]
  · intro k w ρ η a b U V H D G2_g C_ped C_snark K KH KD π_link
    dsimp only [π_link, C_ped, C_snark, K, KH, KD]
    rw [he_addL, he_addL, he_addL, he_addL, he_sumL, he_sumL, he_sumL,
      he_smulR, he_smulR, he_smulL, he_smulL, he_smulL, he_smulL, he_smulL, he_smulL,
      ← hT_mul, ← hT_mul, ← hT_mul, ← hT_mul, mul_comm a ρ, mul_comm b η]
    have hsum_split : (∑ j ∈ Finset.range k, e (smul1 (w j) (smul1 a (U j) + smul1 b (V j))) G2_g) =
        (∑ j ∈ Finset.range k, smulT a (e (smul1 (w j) (U j)) G2_g)) +
        (∑ j ∈ Finset.range k, smulT b (e (smul1 (w j) (V j)) G2_g)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1_addR, he_addL, he_smulL, he_smulL, he_smulL, he_smulL, he_smulL, he_smulL,
        ← hT_mul, ← hT_mul, ← hT_mul, ← hT_mul, mul_comm a (w j), mul_comm b (w j)]
    have hU_rhs : (∑ i ∈ Finset.range k, e (smul1 (w i) (U i)) (smul2 a G2_g)) =
        ∑ i ∈ Finset.range k, smulT a (e (smul1 (w i) (U i)) G2_g) :=
      Finset.sum_congr rfl fun i _ => he_smulR a (smul1 (w i) (U i)) G2_g
    have hV_rhs : (∑ i ∈ Finset.range k, e (smul1 (w i) (V i)) (smul2 b G2_g)) =
        ∑ i ∈ Finset.range k, smulT b (e (smul1 (w i) (V i)) G2_g) :=
      Finset.sum_congr rfl fun i _ => he_smulR b (smul1 (w i) (V i)) G2_g
    rw [hsum_split, hU_rhs, hV_rhs]
    abel

end B106G_2

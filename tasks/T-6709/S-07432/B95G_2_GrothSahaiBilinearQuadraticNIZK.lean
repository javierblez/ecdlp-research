import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B95G_2

/-- `Groth-Sahai` Bilinear Quadratic-Equation NIZK: Randomized Blinding Completeness &
    Binding-Mode Extraction Projection Theorem (Groth-Sahai, EUROCRYPT 2008). -/
theorem groth_sahai_bilinear_quadratic_nizk
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (h2_mul : ∀ (a b : F) (Q : G2), smul2 (a * b) Q = smul2 a (smul2 b Q))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 + e P Q2)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (m : ℕ) (a x y r s : ℕ → F) (t z : F) (G1_g U1 : G1) (G2_g U2 : G2),
      (∑ i ∈ Finset.range m, a i * x i * y i) = t →
      let C := fun i => smul1 (x i) G1_g + smul1 (r i) U1
      let D := fun i => smul2 (y i) G2_g + smul2 (s i) U2
      let π2 := (∑ i ∈ Finset.range m, smul2 (a i * r i) (D i)) + smul2 z U2
      let θ1 := (∑ i ∈ Finset.range m, smul1 (a i * x i * s i) G1_g) - smul1 z U1
      (∑ i ∈ Finset.range m, smulT (a i) (e (C i) (D i))) =
        smulT t (e G1_g G2_g) + e U1 π2 + e θ1 U2) ∧
    (∀ (m : ℕ) (a x y r s : ℕ → F) (α β : F) (G1_g : G1) (G2_g : G2),
      let U1 := smul1 α G1_g
      let U2 := smul2 β G2_g
      let C := fun i => smul1 (x i) G1_g + smul1 (r i) U1
      let D := fun i => smul2 (y i) G2_g + smul2 (s i) U2
      (∑ i ∈ Finset.range m, smulT (a i) (e (C i) (D i))) =
        smulT (∑ i ∈ Finset.range m, a i * (x i + α * r i) * (y i + β * s i)) (e G1_g G2_g)) := by
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (M : ℕ) (f : ℕ → F) (Z : GT),
      (∑ i ∈ Finset.range M, smulT (f i) Z) = smulT (∑ i ∈ Finset.range M, f i) Z := by
    intro M f Z
    induction M with
    | zero => simp [hT_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hT_addL]
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_zeroR : ∀ P : G1, e P 0 = 0 := fun P => by
    have h := he_addR P 0 0; rw [add_zero] at h
    exact add_left_cancel (a := e P 0) (by rw [add_zero]; exact h.symm)
  have he_negL : ∀ (P : G1) (Q : G2), e (-P) Q = -e P Q := fun P Q => by
    apply eq_neg_of_add_eq_zero_left
    rw [← he_addL, neg_add_cancel, he_zeroL]
  have he_subL : ∀ (P1 P2 : G1) (Q : G2), e (P1 - P2) Q = e P1 Q - e P2 Q := fun P1 P2 Q => by
    rw [sub_eq_add_neg, he_addL, he_negL, ← sub_eq_add_neg]
  have he_sumL : ∀ (M : ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range M, f i) Q = ∑ i ∈ Finset.range M, e (f i) Q := by
    intro M f Q
    induction M with
    | zero => simp [he_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addL, ih]
  have he_sumR : ∀ (M : ℕ) (P : G1) (g : ℕ → G2),
      e P (∑ i ∈ Finset.range M, g i) = ∑ i ∈ Finset.range M, e P (g i) := by
    intro M P g
    induction M with
    | zero => simp [he_zeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addR, ih]
  constructor
  · intro m a x y r s t z G1_g U1 G2_g U2 hquad C D π2 θ1
    have hpi : e U1 π2 =
        (∑ i ∈ Finset.range m, smulT (a i * r i) (e U1 (D i))) + smulT z (e U1 U2) := by
      dsimp only [π2]
      rw [he_addR, he_sumR, he_smulR]
      congr 1
      refine Finset.sum_congr rfl fun i _ => he_smulR (a i * r i) U1 (D i)
    have hth : e θ1 U2 =
        (∑ i ∈ Finset.range m, smulT (a i * x i * s i) (e G1_g U2)) - smulT z (e U1 U2) := by
      dsimp only [θ1]
      rw [he_subL, he_sumL, he_smulL]
      congr 1
      refine Finset.sum_congr rfl fun i _ => he_smulL (a i * x i * s i) G1_g U2
    have ht_exp : smulT t (e G1_g G2_g) =
        ∑ i ∈ Finset.range m, smulT (a i * x i * y i) (e G1_g G2_g) := by
      rw [← hquad, ← hT_sumL]
    rw [hpi, hth, ht_exp]
    have hcancel :
        (∑ i ∈ Finset.range m, smulT (a i * x i * y i) (e G1_g G2_g)) +
        ((∑ i ∈ Finset.range m, smulT (a i * r i) (e U1 (D i))) + smulT z (e U1 U2)) +
        ((∑ i ∈ Finset.range m, smulT (a i * x i * s i) (e G1_g U2)) - smulT z (e U1 U2)) =
        (∑ i ∈ Finset.range m, smulT (a i * x i * y i) (e G1_g G2_g)) +
        (∑ i ∈ Finset.range m, smulT (a i * r i) (e U1 (D i))) +
        (∑ i ∈ Finset.range m, smulT (a i * x i * s i) (e G1_g U2)) := by abel
    rw [hcancel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [C, D]
    rw [he_addL, he_addR, he_smulL, he_smulL, he_smulR, he_smulR, he_smulL,
      hT_addR, hT_addR, ← hT_mul, ← hT_mul, ← hT_mul, ← hT_mul, ← hT_mul]
    abel
  · intro m a x y r s α β G1_g G2_g U1 U2 C D
    rw [← hT_sumL]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hCi : C i = smul1 (x i + α * r i) G1_g := by
      dsimp only [C, U1]; rw [← h1_mul, ← h1_addL]; congr 1; ring
    have hDi : D i = smul2 (y i + β * s i) G2_g := by
      dsimp only [D, U2]; rw [← h2_mul, ← h2_addL]; congr 1; ring
    rw [hCi, hDi, he_smulL, he_smulR, ← hT_mul, ← hT_mul]

end B95G_2

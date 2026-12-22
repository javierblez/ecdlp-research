import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace B120G_2

/-- `Fuchsbauer-Hanser-Slamanig` (`FHS14`, ASIACRYPT 2014) Structure-Preserving Signatures on
    Equivalence Classes (`SPS-EQ`): Signing Completeness, `ChgRep` Adaptation & Composition Theorem. -/
theorem fhs14_spseq_equivalence_class_sigs
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (h2_mul : ∀ (a b : F) (Q : G2), smul2 (a * b) Q = smul2 a (smul2 b Q))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (hT_one : ∀ (Z : GT), smulT 1 Z = Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (S : Finset ℕ) (x m : ℕ → F) (y y_inv : F) (G1_g : G1) (G2_g : G2),
      y * y_inv = 1 →
      let M := fun i => smul1 (m i) G1_g
      let X := fun i => smul2 (x i) G2_g
      let Z := smul1 (y * ∑ i ∈ S, x i * m i) G1_g
      let Y := smul1 y_inv G1_g
      let Yhat := smul2 y_inv G2_g
      (∑ i ∈ S, e (M i) (X i)) = e Z Yhat ∧ e Y G2_g = e G1_g Yhat) ∧
    (∀ (S : Finset ℕ) (M : ℕ → G1) (X : ℕ → G2) (Z Y G1_g : G1) (Yhat G2_g : G2) (μ ψ ψ_inv : F),
      (∑ i ∈ S, e (M i) (X i)) = e Z Yhat →
      e Y G2_g = e G1_g Yhat →
      ψ * ψ_inv = 1 →
      (∑ i ∈ S, e (smul1 μ (M i)) (X i)) = e (smul1 (μ * ψ) Z) (smul2 ψ_inv Yhat) ∧
      e (smul1 ψ_inv Y) G2_g = e G1_g (smul2 ψ_inv Yhat)) ∧
    (∀ (Z Y : G1) (Yhat : G2) (μ1 ψ1 ψ1_inv μ2 ψ2 ψ2_inv : F),
      smul1 (μ2 * ψ2) (smul1 (μ1 * ψ1) Z) = smul1 ((μ2 * μ1) * (ψ2 * ψ1)) Z ∧
      smul1 ψ2_inv (smul1 ψ1_inv Y) = smul1 (ψ2_inv * ψ1_inv) Y ∧
      smul2 ψ2_inv (smul2 ψ1_inv Yhat) = smul2 (ψ2_inv * ψ1_inv) Yhat) := by
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_zeroR : ∀ a : F, smulT a 0 = 0 := fun a => by
    have h := hT_addR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smulT a 0) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (S : Finset ℕ) (f : ℕ → F) (Z : GT),
      (∑ i ∈ S, smulT (f i) Z) = smulT (∑ i ∈ S, f i) Z := by
    intro S f Z
    induction S using Finset.induction_on with
    | empty => simp [hT_zeroL]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← hT_addL]
  have hT_sumR : ∀ (S : Finset ℕ) (a : F) (f : ℕ → GT),
      (∑ i ∈ S, smulT a (f i)) = smulT a (∑ i ∈ S, f i) := by
    intro S a f
    induction S using Finset.induction_on with
    | empty => simp [hT_zeroR]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, ← hT_addR]
  refine ⟨?_, ?_, ?_⟩
  · intro S x m y y_inv G1_g G2_g hy M X Z Y Yhat
    dsimp only [M, X, Z, Y, Yhat]
    constructor
    · have hlhs : (∑ i ∈ S, e (smul1 (m i) G1_g) (smul2 (x i) G2_g)) =
          smulT (∑ i ∈ S, x i * m i) (e G1_g G2_g) := by
        rw [← hT_sumL]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [he_smulL, he_smulR, ← hT_mul, mul_comm (m i) (x i)]
      rw [hlhs, he_smulL, he_smulR, ← hT_mul]
      have hsc : y * (∑ i ∈ S, x i * m i) * y_inv = ∑ i ∈ S, x i * m i := by
        calc y * (∑ i ∈ S, x i * m i) * y_inv
            = (y * y_inv) * (∑ i ∈ S, x i * m i) := by ring
          _ = 1 * (∑ i ∈ S, x i * m i) := by rw [hy]
          _ = ∑ i ∈ S, x i * m i := by ring
      rw [hsc]
    · rw [he_smulL, he_smulR]
  · intro S M X Z Y G1_g Yhat G2_g μ ψ ψ_inv hsig hcons hψ
    constructor
    · have hlhs : (∑ i ∈ S, e (smul1 μ (M i)) (X i)) = smulT μ (∑ i ∈ S, e (M i) (X i)) := by
        rw [← hT_sumR]
        refine Finset.sum_congr rfl fun i _ => he_smulL μ (M i) (X i)
      rw [hlhs, hsig, he_smulL, he_smulR, ← hT_mul]
      have hsc : μ * ψ * ψ_inv = μ := by
        calc μ * ψ * ψ_inv = μ * (ψ * ψ_inv) := by ring
          _ = μ * 1 := by rw [hψ]
          _ = μ := by ring
      rw [hsc]
    · rw [he_smulL, he_smulR, hcons]
  · intro Z Y Yhat μ1 ψ1 ψ1_inv μ2 ψ2 ψ2_inv
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1_mul]; congr 1; ring
    · rw [← h1_mul]
    · rw [← h2_mul]

end B120G_2

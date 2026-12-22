import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B116G_1

/-- `Groth` (`Groth15`, CRYPTO 2015) Optimal 3-Element Structure-Preserving Signatures (`SPS`):
    `k`-Vector Verification, Key-Free Public Re-Randomization & `N`-Signature Batching Theorem. -/
theorem groth15_structure_preserving_signatures
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (hT_one : ∀ (Z : GT), smulT 1 Z = Z)
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (k : ℕ) (v r r_inv : F) (y : ℕ → F) (G1_g Y0 : G1) (M : ℕ → G1) (G2_g : G2),
      r * r_inv = 1 →
      let V := smul2 v G2_g
      let Y := fun i => smul2 (y i) G2_g
      let R := smul2 r G2_g
      let S := smul1 r_inv (Y0 + smul1 v G1_g)
      let T := smul1 r_inv (smul1 v Y0 + ∑ i ∈ Finset.range k, smul1 (y i) (M i))
      e S R = e Y0 G2_g + e G1_g V ∧
      e T R = e Y0 V + ∑ i ∈ Finset.range k, e (M i) (Y i)) ∧
    (∀ (k : ℕ) (ρ ρ_inv : F) (S T Y0 G1_g : G1) (M : ℕ → G1) (R V G2_g : G2) (Y : ℕ → G2),
      ρ * ρ_inv = 1 →
      e S R = e Y0 G2_g + e G1_g V →
      e T R = e Y0 V + ∑ i ∈ Finset.range k, e (M i) (Y i) →
      let R' := smul2 ρ R
      let S' := smul1 ρ_inv S
      let T' := smul1 ρ_inv T
      e S' R' = e Y0 G2_g + e G1_g V ∧
      e T' R' = e Y0 V + ∑ i ∈ Finset.range k, e (M i) (Y i)) ∧
    (∀ (N : ℕ) (w : ℕ → F) (S : ℕ → G1) (R : ℕ → G2) (Y0 G1_g : G1) (V G2_g : G2),
      (∀ j < N, e (S j) (R j) = e Y0 G2_g + e G1_g V) →
      (∑ j ∈ Finset.range N, e (smul1 (w j) (S j)) (R j)) =
        smulT (∑ j ∈ Finset.range N, w j) (e Y0 G2_g + e G1_g V)) := by
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (K : ℕ) (f : ℕ → F) (Z : GT),
      (∑ i ∈ Finset.range K, smulT (f i) Z) = smulT (∑ i ∈ Finset.range K, f i) Z := by
    intro K f Z
    induction K with
    | zero => simp [hT_zeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hT_addL]
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_sumL : ∀ (K : ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range K, f i) Q = ∑ i ∈ Finset.range K, e (f i) Q := by
    intro K f Q
    induction K with
    | zero => simp [he_zeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addL, ih]
  refine ⟨?_, ?_, ?_⟩
  · intro k v r r_inv y G1_g Y0 M G2_g hr V Y R S T
    have hinv : r_inv * r = 1 := by rw [mul_comm]; exact hr
    constructor
    · dsimp only [S, R, V]
      rw [he_smulL, he_smulR, ← hT_mul, hinv, hT_one, he_addL, he_smulL, he_smulR]
    · dsimp only [T, R, V, Y]
      rw [he_smulL, he_smulR, ← hT_mul, hinv, hT_one, he_addL, he_smulL, he_smulR, he_sumL]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [he_smulL, he_smulR]
  · intro k ρ ρ_inv S T Y0 G1_g M R V G2_g Y hρ hS hT R' S' T'
    have hinv : ρ_inv * ρ = 1 := by rw [mul_comm]; exact hρ
    constructor
    · dsimp only [S', R']
      rw [he_smulL, he_smulR, ← hT_mul, hinv, hT_one, hS]
    · dsimp only [T', R']
      rw [he_smulL, he_smulR, ← hT_mul, hinv, hT_one, hT]
  · intro N w S R Y0 G1_g V G2_g hvalid
    rw [← hT_sumL]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he_smulL, hvalid j (Finset.mem_range.mp hj)]

end B116G_1

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B105G_1

/-- `Boneh-Goh-Nissim` (`BGN`, TCC 2005) Somewhat-Homomorphic `2-DNF` Pairing Encryption:
    Additive Homomorphism, Subgroup Trapdoor Decryption & Complete Blinding Annihilation Theorem. -/
theorem bgn_homomorphic_pairing_encryption
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_addR : ∀ (a : F) (P1 P2 : G1), smul1 a (P1 + P2) = smul1 a P1 + smul1 a P2)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_addR : ∀ (P : G1) (Q1 Q2 : G2), e P (Q1 + Q2) = e P Q1 + e P Q2)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q))
    (q2 : F) (G1_g H1 : G1) (G2_g H2 : G2)
    (hqH1 : smul1 q2 H1 = 0) (hqH2 : smul2 q2 H2 = 0) :
    (∀ (m1 r1 m2 r2 : F),
      (smul1 m1 G1_g + smul1 r1 H1) + (smul1 m2 G1_g + smul1 r2 H1) =
        smul1 (m1 + m2) G1_g + smul1 (r1 + r2) H1 ∧
      smul1 q2 (smul1 m1 G1_g + smul1 r1 H1) = smul1 (q2 * m1) G1_g) ∧
    (∀ (k : ℕ) (a b r s : ℕ → F) (t : F),
      let C := fun i => smul1 (a i) G1_g + smul1 (r i) H1
      let D := fun i => smul2 (b i) G2_g + smul2 (s i) H2
      smulT q2 ((∑ i ∈ Finset.range k, e (C i) (D i)) + smulT t (e H1 H2)) =
        smulT (q2 * ∑ i ∈ Finset.range k, a i * b i) (e G1_g G2_g)) := by
  have h1_zeroR : ∀ a : F, smul1 a 0 = 0 := fun a => by
    have h := h1_addR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul1 a 0) (by rw [add_zero]; exact h.symm)
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_zeroR : ∀ a : F, smulT a 0 = 0 := fun a => by
    have h := hT_addR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smulT a 0) (by rw [add_zero]; exact h.symm)
  have hT_sumL : ∀ (M : ℕ) (f : ℕ → F) (Z : GT),
      (∑ i ∈ Finset.range M, smulT (f i) Z) = smulT (∑ i ∈ Finset.range M, f i) Z := by
    intro M f Z
    induction M with
    | zero => simp [hT_zeroL]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hT_addL]
  have hT_sumR : ∀ (a : F) (M : ℕ) (g : ℕ → GT),
      smulT a (∑ i ∈ Finset.range M, g i) = ∑ i ∈ Finset.range M, smulT a (g i) := by
    intro a M g
    induction M with
    | zero => simp [hT_zeroR]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hT_addR, ih]
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_zeroR : ∀ P : G1, e P 0 = 0 := fun P => by
    have h := he_addR P 0 0; rw [add_zero] at h
    exact add_left_cancel (a := e P 0) (by rw [add_zero]; exact h.symm)
  have hkillL : ∀ (Q : G2), smulT q2 (e H1 Q) = 0 := fun Q => by
    rw [← he_smulL, hqH1, he_zeroL]
  have hkillR : ∀ (P : G1), smulT q2 (e P H2) = 0 := fun P => by
    rw [← he_smulR, hqH2, he_zeroR]
  constructor
  · intro m1 r1 m2 r2
    constructor
    · rw [h1_addL, h1_addL]; abel
    · rw [h1_addR, ← h1_mul q2 m1 G1_g, ← h1_mul q2 r1 H1, mul_comm q2 r1, h1_mul r1 q2 H1,
        hqH1, h1_zeroR, add_zero]
  · intro k a b r s t C D
    rw [hT_addR, hT_sumR, ← hT_mul q2 t (e H1 H2), mul_comm q2 t, hT_mul t q2 (e H1 H2),
      hkillL H2, hT_zeroR, add_zero, Finset.mul_sum, ← hT_sumL]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [C, D]
    rw [he_addL, he_addR, he_addR, hT_addR, hT_addR, hT_addR]
    have ht1 : smulT q2 (e (smul1 (a i) G1_g) (smul2 (b i) G2_g)) =
        smulT (q2 * (a i * b i)) (e G1_g G2_g) := by
      rw [he_smulL, he_smulR, ← hT_mul, ← hT_mul]; congr 1; ring
    have ht2 : smulT q2 (e (smul1 (a i) G1_g) (smul2 (s i) H2)) = 0 := by
      rw [he_smulL, he_smulR, ← hT_mul (a i) (s i), ← hT_mul q2 (a i * s i),
        mul_comm q2 (a i * s i), hT_mul (a i * s i) q2, hkillR, hT_zeroR]
    have ht3 : smulT q2 (e (smul1 (r i) H1) (smul2 (b i) G2_g)) = 0 := by
      rw [he_smulL, he_smulR, ← hT_mul (r i) (b i), ← hT_mul q2 (r i * b i),
        mul_comm q2 (r i * b i), hT_mul (r i * b i) q2, hkillL, hT_zeroR]
    have ht4 : smulT q2 (e (smul1 (r i) H1) (smul2 (s i) H2)) = 0 := by
      rw [he_smulL, he_smulR, ← hT_mul (r i) (s i), ← hT_mul q2 (r i * s i),
        mul_comm q2 (r i * s i), hT_mul (r i * s i) q2, hkillL, hT_zeroR]
    rw [ht1, ht2, ht3, ht4, add_zero, add_zero, add_zero]

end B105G_1

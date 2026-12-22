import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B107G_1

/-- `GPSW06` `KP-ABE` (CCS 2006) & `BSW07` `CP-ABE` (IEEE S&P 2007):
    Threshold Lagrange Pairing Decryption & Per-Attribute Blinding Cancellation Theorem. -/
theorem gpsw06_and_bsw07_pairing_abe
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (S : Finset ℕ) (y s : F) (t t_inv q lam : ℕ → F) (G1_g : G1) (G2_g : G2) (M : GT),
      (∀ i ∈ S, t i * t_inv i = 1) →
      (∑ i ∈ S, lam i * q i) = y →
      let E' := M + smulT (y * s) (e G1_g G2_g)
      let Ei := fun i => smul1 (s * t i) G1_g
      let Di := fun i => smul2 (q i * t_inv i) G2_g
      E' - (∑ i ∈ S, smulT (lam i) (e (Ei i) (Di i))) = M) ∧
    (∀ (S : Finset ℕ) (α β β_inv r s : F) (rj hj q lam : ℕ → F) (G1_g : G1) (G2_g : G2) (M : GT),
      β * β_inv = 1 →
      (∑ j ∈ S, lam j * q j) = s →
      let D := smul2 ((α + r) * β_inv) G2_g
      let Dj := fun j => smul2 (r + rj j * hj j) G2_g
      let Dj' := fun j => smul2 (rj j) G2_g
      let Ct := M + smulT (α * s) (e G1_g G2_g)
      let C := smul1 (s * β) G1_g
      let Cj := fun j => smul1 (q j) G1_g
      let Cj' := fun j => smul1 (q j * hj j) G1_g
      (∀ j, e (Cj j) (Dj j) - e (Cj' j) (Dj' j) = smulT (r * q j) (e G1_g G2_g)) ∧
      (∑ j ∈ S, smulT (lam j) (e (Cj j) (Dj j) - e (Cj' j) (Dj' j))) =
        smulT (r * s) (e G1_g G2_g) ∧
      Ct - (e C D - ∑ j ∈ S, smulT (lam j) (e (Cj j) (Dj j) - e (Cj' j) (Dj' j))) = M) := by
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_negL : ∀ (a : F) (Z : GT), smulT (-a) Z = -smulT a Z := fun a Z => by
    apply eq_neg_of_add_eq_zero_left; rw [← hT_addL, neg_add_cancel, hT_zeroL]
  have hT_subL : ∀ (a b : F) (Z : GT), smulT (a - b) Z = smulT a Z - smulT b Z := fun a b Z => by
    rw [sub_eq_add_neg, hT_addL, hT_negL, ← sub_eq_add_neg]
  have hT_sumL : ∀ (S : Finset ℕ) (f : ℕ → F) (Z : GT),
      (∑ i ∈ S, smulT (f i) Z) = smulT (∑ i ∈ S, f i) Z := by
    intro S f Z
    induction S using Finset.induction_on with
    | empty => simp [hT_zeroL]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← hT_addL]
  constructor
  · intro S y s t t_inv q lam G1_g G2_g M ht hlag E' Ei Di
    have hsum : (∑ i ∈ S, smulT (lam i) (e (Ei i) (Di i))) = smulT (y * s) (e G1_g G2_g) := by
      have hterm : (∑ i ∈ S, smulT (lam i) (e (Ei i) (Di i))) =
          ∑ i ∈ S, smulT ((lam i * q i) * s) (e G1_g G2_g) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only [Ei, Di]
        rw [he_smulL, he_smulR, ← hT_mul, ← hT_mul]
        congr 1
        calc lam i * (s * t i) * (q i * t_inv i)
            = (lam i * q i) * s * (t i * t_inv i) := by ring
          _ = (lam i * q i) * s * 1 := by rw [ht i hi]
          _ = (lam i * q i) * s := mul_one _
      rw [hterm, hT_sumL, ← Finset.sum_mul, hlag]
    rw [hsum]; dsimp only [E']; abel
  · intro S α β β_inv r s rj hj q lam G1_g G2_g M hβ hlag D Dj Dj' Ct C Cj Cj'
    have hnode : ∀ j, e (Cj j) (Dj j) - e (Cj' j) (Dj' j) = smulT (r * q j) (e G1_g G2_g) := fun j => by
      dsimp only [Cj, Cj', Dj, Dj']
      rw [he_smulL, he_smulR, he_smulL, he_smulR, ← hT_mul, ← hT_mul, ← hT_subL]
      congr 1; ring
    have hagg : (∑ j ∈ S, smulT (lam j) (e (Cj j) (Dj j) - e (Cj' j) (Dj' j))) =
        smulT (r * s) (e G1_g G2_g) := by
      have h1 : (∑ j ∈ S, smulT (lam j) (e (Cj j) (Dj j) - e (Cj' j) (Dj' j))) =
          ∑ j ∈ S, smulT (r * (lam j * q j)) (e G1_g G2_g) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hnode j, ← hT_mul]; congr 1; ring
      rw [h1, hT_sumL, ← Finset.mul_sum, hlag]
    refine ⟨hnode, hagg, ?_⟩
    rw [hagg]
    have hCD : e C D = smulT (α * s + r * s) (e G1_g G2_g) := by
      dsimp only [C, D]
      rw [he_smulL, he_smulR, ← hT_mul]
      congr 1
      calc s * β * ((α + r) * β_inv)
          = (α * s + r * s) * (β * β_inv) := by ring
        _ = (α * s + r * s) * 1 := by rw [hβ]
        _ = α * s + r * s := mul_one _
    rw [hCD, hT_addL]; dsimp only [Ct]; abel

end B107G_1

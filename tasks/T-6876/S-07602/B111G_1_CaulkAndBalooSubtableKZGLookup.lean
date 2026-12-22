import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B111G_1

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `Caulk` (CCS 2022) & `Baloo` Subtable `KZG` Lookup Algebra:
    Blinded Vanishing-Polynomial Pairing Check & Transposed Expansion-Matrix Bilinear Identity Theorem. -/
theorem caulk_and_baloo_subtable_kzg_lookup
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (hT_one : ∀ (Z : GT), smulT 1 Z = Z)
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (Tτ CIτ ZIτ H1τ r1 r2 r2_inv : F) (G1_g : G1) (G2_g : G2),
      Tτ - CIτ = ZIτ * H1τ →
      r2 * r2_inv = 1 →
      let CT := smul1 Tτ G1_g
      let CI := smul1 CIτ G1_g
      let H1 := smul1 H1τ G1_g
      let ZI := smul2 ZIτ G2_g
      let CI' := CI + smul1 r1 G1_g
      let ZI' := smul2 r2 ZI
      let H1' := smul1 r2_inv H1
      e (CT - CI) G2_g = e H1 ZI ∧
      e (CT - CI') G2_g + smulT r1 (e G1_g G2_g) = e H1' ZI') ∧
    (∀ (m d : ℕ) (M : ℕ → ℕ → F) (a t : ℕ → F) (α : F) (G1_g : G1) (G2_g : G2),
      (∀ j < m, a j = ∑ k ∈ Finset.range d, M j k * t k) →
      let v := fun k => ∑ j ∈ Finset.range m, α ^ j * M j k
      (∑ j ∈ Finset.range m, α ^ j * a j) = (∑ k ∈ Finset.range d, v k * t k) ∧
      e (smul1 (∑ j ∈ Finset.range m, α ^ j * a j) G1_g) G2_g =
        ∑ k ∈ Finset.range d, e (smul1 (v k) G1_g) (smul2 (t k) G2_g)) := by
  have h1_zeroL : ∀ P : G1, smul1 0 P = 0 := fun P => by
    have h := h1_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul1 0 P) (by rw [add_zero]; exact h.symm)
  have h1_negL : ∀ (a : F) (P : G1), smul1 (-a) P = -smul1 a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← h1_addL, neg_add_cancel, h1_zeroL]
  have h1_subL : ∀ (a b : F) (P : G1), smul1 (a - b) P = smul1 a P - smul1 b P := fun a b P => by
    rw [sub_eq_add_neg, h1_addL, h1_negL, ← sub_eq_add_neg]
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
  have he_negL : ∀ (P : G1) (Q : G2), e (-P) Q = -e P Q := fun P Q => by
    apply eq_neg_of_add_eq_zero_left; rw [← he_addL, neg_add_cancel, he_zeroL]
  have he_subL : ∀ (P1 P2 : G1) (Q : G2), e (P1 - P2) Q = e P1 Q - e P2 Q := fun P1 P2 Q => by
    rw [sub_eq_add_neg, he_addL, he_negL, ← sub_eq_add_neg]
  constructor
  · intro Tτ CIτ ZIτ H1τ r1 r2 r2_inv G1_g G2_g hquot hr2 CT CI H1 ZI CI' ZI' H1'
    have hbase : e (CT - CI) G2_g = e H1 ZI := by
      dsimp only [CT, CI, H1, ZI]
      rw [← h1_subL, hquot, he_smulL, he_smulL, he_smulR, ← hT_mul, mul_comm H1τ ZIτ]
    refine ⟨hbase, ?_⟩
    have hblind : CT - CI' = (CT - CI) - smul1 r1 G1_g := by
      dsimp only [CI']; abel
    rw [hblind, he_subL, he_smulL]
    have hrhs : e H1' ZI' = e H1 ZI := by
      dsimp only [H1', ZI']
      rw [he_smulL, he_smulR, ← hT_mul, mul_comm r2_inv r2, hr2, hT_one]
    rw [hrhs, hbase]; abel
  · intro m d M a t α G1_g G2_g ha v
    have hscal : (∑ j ∈ Finset.range m, α ^ j * a j) = ∑ k ∈ Finset.range d, v k * t k := by
      have h1 : (∑ j ∈ Finset.range m, α ^ j * a j) =
          ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range d, α ^ j * M j k * t k := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ha j (Finset.mem_range.mp hj), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h1, sum_range_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v]; rw [Finset.sum_mul]
    refine ⟨hscal, ?_⟩
    rw [hscal, he_smulL, ← hT_sumL]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he_smulL, he_smulR, ← hT_mul]

end B111G_1

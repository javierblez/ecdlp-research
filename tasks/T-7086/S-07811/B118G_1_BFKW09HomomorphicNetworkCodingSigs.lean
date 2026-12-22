import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B118G_1

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `Boneh-Freeman-Katz-Waters` (`BFKW09`, PKC 2009) Linearly Homomorphic Network-Coding Signatures:
    Single-Hop Key-Free Router Combination & Multi-Hop Recursive Re-Combination Theorem. -/
theorem bfkw09_homomorphic_network_coding_sigs
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_addR : ∀ (a : F) (P1 P2 : G1), smul1 a (P1 + P2) = smul1 a P1 + smul1 a P2)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (m n : ℕ) (x : F) (v : ℕ → ℕ → F) (c : ℕ → F) (H U : ℕ → G1) (G2_g : G2),
      let PK := smul2 x G2_g
      let σ := fun i => smul1 x ((∑ j ∈ Finset.range n, smul1 (v i j) (H j)) + U i)
      let v' := fun j => ∑ i ∈ Finset.range m, c i * v i j
      let σ' := ∑ i ∈ Finset.range m, smul1 (c i) (σ i)
      (∀ i < m, e (σ i) G2_g = e ((∑ j ∈ Finset.range n, smul1 (v i j) (H j)) + U i) PK) ∧
      e σ' G2_g = e ((∑ j ∈ Finset.range n, smul1 (v' j) (H j)) + ∑ i ∈ Finset.range m, smul1 (c i) (U i)) PK) ∧
    (∀ (K m n : ℕ) (v' c : ℕ → ℕ → F) (d : ℕ → F) (σ' H U : ℕ → G1) (PK G2_g : G2),
      (∀ r < K, e (σ' r) G2_g =
        e ((∑ j ∈ Finset.range n, smul1 (v' r j) (H j)) + ∑ i ∈ Finset.range m, smul1 (c r i) (U i)) PK) →
      let v'' := fun j => ∑ r ∈ Finset.range K, d r * v' r j
      let c'' := fun i => ∑ r ∈ Finset.range K, d r * c r i
      let σ'' := ∑ r ∈ Finset.range K, smul1 (d r) (σ' r)
      e σ'' G2_g =
        e ((∑ j ∈ Finset.range n, smul1 (v'' j) (H j)) + ∑ i ∈ Finset.range m, smul1 (c'' i) (U i)) PK) := by
  have h1_zeroL : ∀ P : G1, smul1 0 P = 0 := fun P => by
    have h := h1_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul1 0 P) (by rw [add_zero]; exact h.symm)
  have h1_zeroR : ∀ a : F, smul1 a 0 = 0 := fun a => by
    have h := h1_addR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul1 a 0) (by rw [add_zero]; exact h.symm)
  have h1_sumL : ∀ (L : ℕ) (f : ℕ → F) (P : G1),
      (∑ i ∈ Finset.range L, smul1 (f i) P) = smul1 (∑ i ∈ Finset.range L, f i) P := by
    intro L f P
    induction L with
    | zero => simp [h1_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← h1_addL]
  have h1_sumR : ∀ (a : F) (L : ℕ) (g : ℕ → G1),
      smul1 a (∑ i ∈ Finset.range L, g i) = ∑ i ∈ Finset.range L, smul1 a (g i) := by
    intro a L g
    induction L with
    | zero => simp [h1_zeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, h1_addR, ih]
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_sumL : ∀ (L : ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range L, f i) Q = ∑ i ∈ Finset.range L, e (f i) Q := by
    intro L f Q
    induction L with
    | zero => simp [he_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addL, ih]
  have hlin : ∀ (R C : ℕ) (w : ℕ → F) (M : ℕ → ℕ → F) (G : ℕ → G1),
      (∑ r ∈ Finset.range R, smul1 (w r) (∑ j ∈ Finset.range C, smul1 (M r j) (G j))) =
        ∑ j ∈ Finset.range C, smul1 (∑ r ∈ Finset.range R, w r * M r j) (G j) := by
    intro R C w M G
    have h1 : (∑ r ∈ Finset.range R, smul1 (w r) (∑ j ∈ Finset.range C, smul1 (M r j) (G j))) =
        ∑ r ∈ Finset.range R, ∑ j ∈ Finset.range C, smul1 (w r * M r j) (G j) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [h1_sumR]
      exact Finset.sum_congr rfl fun j _ => (h1_mul _ _ _).symm
    rw [h1, sum_range_comm]
    exact Finset.sum_congr rfl fun j _ => h1_sumL R (fun r => w r * M r j) (G j)
  constructor
  · intro m n x v c H U G2_g PK σ v' σ'
    have hbasis : ∀ i < m, e (σ i) G2_g = e ((∑ j ∈ Finset.range n, smul1 (v i j) (H j)) + U i) PK := by
      intro i _; dsimp only [σ, PK]; rw [he_smulL, he_smulR]
    refine ⟨hbasis, ?_⟩
    dsimp only [σ']
    rw [he_sumL]
    have hstep : (∑ i ∈ Finset.range m, e (smul1 (c i) (σ i)) G2_g) =
        ∑ i ∈ Finset.range m, e (smul1 (c i) ((∑ j ∈ Finset.range n, smul1 (v i j) (H j)) + U i)) PK := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he_smulL, hbasis i (Finset.mem_range.mp hi), ← he_smulL]
    rw [hstep, ← he_sumL]
    congr 1
    have hsplit : (∑ i ∈ Finset.range m, smul1 (c i) ((∑ j ∈ Finset.range n, smul1 (v i j) (H j)) + U i)) =
        (∑ i ∈ Finset.range m, smul1 (c i) (∑ j ∈ Finset.range n, smul1 (v i j) (H j))) +
        (∑ i ∈ Finset.range m, smul1 (c i) (U i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => h1_addR (c i) _ (U i)
    rw [hsplit, hlin m n c v H]
  · intro K m n v' c d σ' H U PK G2_g hvalid v'' c'' σ''
    dsimp only [σ'']
    rw [he_sumL]
    have hstep : (∑ r ∈ Finset.range K, e (smul1 (d r) (σ' r)) G2_g) =
        ∑ r ∈ Finset.range K, e (smul1 (d r)
          ((∑ j ∈ Finset.range n, smul1 (v' r j) (H j)) + ∑ i ∈ Finset.range m, smul1 (c r i) (U i))) PK := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [he_smulL, hvalid r (Finset.mem_range.mp hr), ← he_smulL]
    rw [hstep, ← he_sumL]
    congr 1
    have hsplit : (∑ r ∈ Finset.range K, smul1 (d r)
          ((∑ j ∈ Finset.range n, smul1 (v' r j) (H j)) + ∑ i ∈ Finset.range m, smul1 (c r i) (U i))) =
        (∑ r ∈ Finset.range K, smul1 (d r) (∑ j ∈ Finset.range n, smul1 (v' r j) (H j))) +
        (∑ r ∈ Finset.range K, smul1 (d r) (∑ i ∈ Finset.range m, smul1 (c r i) (U i))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => h1_addR (d r) _ _
    rw [hsplit, hlin K n d v' H, hlin K m d c U]

end B118G_1

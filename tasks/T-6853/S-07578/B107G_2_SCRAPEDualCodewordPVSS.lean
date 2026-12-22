import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B107G_2

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `SCRAPE` (Cascudo-David, ACNS 2017) Dual-Codeword `O(n)` Low-Degree `PVSS`:
    Reed-Solomon Dual Orthogonality, `k`-Codeword Batching & Threshold Share Reconstruction Theorem. -/
theorem scrape_dual_codeword_pvss
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P))
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (n t : ℕ) (x a m : ℕ → F) (G : Gp),
      (∀ d < t, (∑ i ∈ Finset.range n, m i * x i ^ d) = 0) →
      let s := fun i => ∑ d ∈ Finset.range t, a d * x i ^ d
      let S := fun i => smul (s i) G
      (∑ i ∈ Finset.range n, m i * s i) = 0 ∧
      (∑ i ∈ Finset.range n, smul (m i) (S i)) = 0) ∧
    (∀ (n t k : ℕ) (x a r : ℕ → F) (ms : ℕ → ℕ → F) (G : Gp),
      (∀ j < k, ∀ d < t, (∑ i ∈ Finset.range n, ms j i * x i ^ d) = 0) →
      let M := fun i => ∑ j ∈ Finset.range k, r j * ms j i
      let S := fun i => smul (∑ d ∈ Finset.range t, a d * x i ^ d) G
      (∑ i ∈ Finset.range n, smul (M i) (S i)) = 0) ∧
    (∀ (Q : Finset ℕ) (a0 : F) (s sk sk_inv lam : ℕ → F) (G : Gp),
      (∀ i ∈ Q, sk_inv i * sk i = 1) →
      (∑ i ∈ Q, lam i * s i) = a0 →
      let C := fun i => smul (s i) (smul (sk i) G)
      let D := fun i => smul (sk_inv i) (C i)
      (∀ i ∈ Q, D i = smul (s i) G) ∧
      (∑ i ∈ Q, smul (lam i) (D i)) = smul a0 G) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hsumL_fin : ∀ (S : Finset ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ S, smul (f i) P) = smul (∑ i ∈ S, f i) P := by
    intro S f P
    induction S using Finset.induction_on with
    | empty => simp [hzeroL]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, ← haddL]
  have hortho : ∀ (n t : ℕ) (x a m : ℕ → F),
      (∀ d < t, (∑ i ∈ Finset.range n, m i * x i ^ d) = 0) →
      (∑ i ∈ Finset.range n, m i * ∑ d ∈ Finset.range t, a d * x i ^ d) = 0 := by
    intro n t x a m hm
    have h1 : (∑ i ∈ Finset.range n, m i * ∑ d ∈ Finset.range t, a d * x i ^ d) =
        ∑ i ∈ Finset.range n, ∑ d ∈ Finset.range t, a d * (m i * x i ^ d) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [h1, sum_range_comm]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [← Finset.mul_sum, hm d (Finset.mem_range.mp hd), mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro n t x a m G hm s S
    have hsc : (∑ i ∈ Finset.range n, m i * s i) = 0 := hortho n t x a m hm
    refine ⟨hsc, ?_⟩
    have hgp : (∑ i ∈ Finset.range n, smul (m i) (S i)) =
        ∑ i ∈ Finset.range n, smul (m i * s i) G :=
      Finset.sum_congr rfl fun i _ => (hmul (m i) (s i) G).symm
    rw [hgp, hsumL_fin, hsc, hzeroL]
  · intro n t k x a r ms G hms M S
    have hM_ortho : ∀ d < t, (∑ i ∈ Finset.range n, M i * x i ^ d) = 0 := fun d hd => by
      have h1 : (∑ i ∈ Finset.range n, M i * x i ^ d) =
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range k, r j * (ms j i * x i ^ d) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [M]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, sum_range_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [← Finset.mul_sum, hms j (Finset.mem_range.mp hj) d hd, mul_zero]
    have hsc := hortho n t x a M hM_ortho
    have hgp : (∑ i ∈ Finset.range n, smul (M i) (S i)) =
        ∑ i ∈ Finset.range n, smul (M i * ∑ d ∈ Finset.range t, a d * x i ^ d) G :=
      Finset.sum_congr rfl fun i _ => (hmul _ _ G).symm
    rw [hgp, hsumL_fin, hsc, hzeroL]
  · intro Q a0 s sk sk_inv lam G hsk hlag C D
    have hdec : ∀ i ∈ Q, D i = smul (s i) G := fun i hi => by
      dsimp only [D, C]
      rw [← hmul, ← hmul]
      have h1 : sk_inv i * s i * sk i = s i := by
        calc sk_inv i * s i * sk i = s i * (sk_inv i * sk i) := by ring
          _ = s i * 1 := by rw [hsk i hi]
          _ = s i := mul_one _
      rw [h1]
    refine ⟨hdec, ?_⟩
    have hagg : (∑ i ∈ Q, smul (lam i) (D i)) = ∑ i ∈ Q, smul (lam i * s i) G :=
      Finset.sum_congr rfl fun i hi => by rw [hdec i hi, ← hmul]
    rw [hagg, hsumL_fin, hlag]

end B107G_2

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B97G_2

def polyEval {F : Type*} [CommRing F] (t : ℕ) (a : ℕ → F) (x : F) : F :=
  ∑ k ∈ Finset.range t, a k * x ^ k

/-- `Schoenmakers` Publicly Verifiable Secret Sharing (`PVSS`, CRYPTO 1999) &
    Silent-Setup Subset-Filtered Threshold Encryption Aggregation Theorem (CRYPTO 2024). -/
theorem schoenmakers_pvss_and_silent_threshold
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (t : ℕ) (a x_ev lam sk_s : ℕ → F) (G H : Gp),
      0 < t →
      (∀ k, k < t → (∑ p ∈ Finset.range t, lam p * x_ev p ^ k) = if k = 0 then 1 else 0) →
      let C := fun k => smul (a k) G
      let PK := fun i => smul (sk_s i) H
      let E := fun i => smul (polyEval t a (x_ev i)) (PK i)
      let D := fun i => smul (polyEval t a (x_ev i)) H
      (∀ i, smul (polyEval t a (x_ev i)) G = ∑ k ∈ Finset.range t, smul (x_ev i ^ k) (C k)) ∧
      (∀ i, E i = smul (sk_s i) (D i)) ∧
      (∑ p ∈ Finset.range t, smul (lam p) (D p)) = smul (a 0) H) ∧
    (∀ (n : ℕ) (B : ℕ → Bool) (w sk : ℕ → F) (G C1 : Gp),
      let sk_B := ∑ i ∈ Finset.range n, if B i then w i * sk i else 0
      (∑ i ∈ Finset.range n, if B i then smul (w i) (smul (sk i) G) else 0) = smul sk_B G ∧
      (∑ i ∈ Finset.range n, if B i then smul (w i) (smul (sk i) C1) else 0) = smul sk_B C1) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (M : ℕ) (f : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range M, smul (f i) P) = smul (∑ i ∈ Finset.range M, f i) P := by
    intro M f P
    induction M with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hsum_commF : ∀ (P Q : ℕ) (g : ℕ → ℕ → F),
      (∑ i ∈ Finset.range P, ∑ j ∈ Finset.range Q, g i j) =
      ∑ j ∈ Finset.range Q, ∑ i ∈ Finset.range P, g i j := by
    intro P Q g
    induction P with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  constructor
  · intro t a x_ev lam sk_s G H ht hlag C PK E D
    refine ⟨?_, ?_, ?_⟩
    · intro i
      unfold polyEval
      dsimp only [C]
      rw [← hsumL]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hmul, mul_comm]
    · intro i
      dsimp only [E, PK, D]
      rw [← hmul, ← hmul, mul_comm]
    · dsimp only [D]
      have h1 : (∑ p ∈ Finset.range t, smul (lam p) (smul (polyEval t a (x_ev p)) H)) =
          smul (∑ p ∈ Finset.range t, lam p * polyEval t a (x_ev p)) H := by
        rw [← hsumL]
        refine Finset.sum_congr rfl fun p _ => (hmul (lam p) (polyEval t a (x_ev p)) H).symm
      rw [h1]
      congr 1
      have h2 : (∑ p ∈ Finset.range t, lam p * polyEval t a (x_ev p)) =
          ∑ p ∈ Finset.range t, ∑ k ∈ Finset.range t, a k * (lam p * x_ev p ^ k) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold polyEval
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h2, hsum_commF]
      have h3 : (∑ k ∈ Finset.range t, ∑ p ∈ Finset.range t, a k * (lam p * x_ev p ^ k)) =
          ∑ k ∈ Finset.range t, if k = 0 then a 0 else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.mul_sum, hlag k (Finset.mem_range.mp hk)]
        by_cases h0 : k = 0 <;> simp [h0]
      rw [h3]
      simp [Finset.sum_ite_eq', Finset.mem_range.mpr ht]
  · intro n B w sk G C1 sk_B
    have hsub : ∀ Base : Gp,
        (∑ i ∈ Finset.range n, if B i then smul (w i) (smul (sk i) Base) else 0) = smul sk_B Base := by
      intro Base
      dsimp only [sk_B]
      rw [← hsumL]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases B i <;> simp [hzeroL, hmul]
    exact ⟨hsub G, hsub C1⟩

end B97G_2

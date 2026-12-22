import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B84G_2

def polyEval {F : Type*} [CommRing F] (t : ℕ) (a : ℕ → F) (x : F) : F :=
  ∑ k ∈ Finset.range t, a k * x ^ k

/-- Proactive Secret Sharing & Dynamic `(t, n) → (t', n')` Elliptic-Curve Threshold Key Resharing Theorem
    (Herzberg-Jarecki-Krawczyk-Yung, CRYPTO 1995): Zero-Secret Refresh & Committee Handoff Verification. -/
theorem proactive_ec_threshold_key_resharing
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (t m : ℕ) (f_c : ℕ → F) (a : ℕ → ℕ → F) (x : F) (G : Gp),
      0 < t → (∀ j, j < m → a j 0 = 0) →
      let f' := fun z => polyEval t f_c z + ∑ j ∈ Finset.range m, polyEval t (a j) z
      let C := fun j k => smul (a j k) G
      f' 0 = f_c 0 ∧
      smul (f' 0) G = smul (f_c 0) G ∧
      smul (f' x) G = smul (polyEval t f_c x) G +
        ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range t, smul (x ^ k) (C j k)) ∧
    (∀ (t t' : ℕ) (sk z : F) (lam s : ℕ → F) (b : ℕ → ℕ → F) (G : Gp),
      0 < t' →
      (∑ p ∈ Finset.range t, lam p * s p) = sk →
      (∀ p, p < t → b p 0 = s p) →
      let f_new := fun w => ∑ p ∈ Finset.range t, lam p * polyEval t' (b p) w
      let D := fun p k => smul (b p k) G
      f_new 0 = sk ∧
      (∑ p ∈ Finset.range t, smul (lam p) (D p 0)) = smul sk G ∧
      smul (f_new z) G = ∑ p ∈ Finset.range t, ∑ k ∈ Finset.range t', smul (lam p * z ^ k) (D p k)) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hsumL : ∀ (N : ℕ) (c : ℕ → F) (P : Gp),
      (∑ i ∈ Finset.range N, smul (c i) P) = smul (∑ i ∈ Finset.range N, c i) P := by
    intro N c P
    induction N with
    | zero => simp [hzeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← haddL]
  have hpoly0 : ∀ (t : ℕ) (c : ℕ → F), 0 < t → polyEval t c 0 = c 0 := by
    intro t c ht
    unfold polyEval
    have ht' : t = (t - 1) + 1 := by omega
    rw [ht', Finset.sum_range_succ']
    have hzero : (∑ k ∈ Finset.range (t - 1), c (k + 1) * (0 : F) ^ (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [pow_succ, mul_zero, mul_zero]
    rw [hzero, zero_add, pow_zero, mul_one]
  have hfeld : ∀ (t : ℕ) (c : ℕ → F) (x : F) (G : Gp),
      smul (polyEval t c x) G = ∑ k ∈ Finset.range t, smul (x ^ k) (smul (c k) G) := by
    intro t c x G
    unfold polyEval
    rw [← hsumL]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hmul, mul_comm]
  constructor
  · intro t m f_c a x G ht ha0 f' C
    have hf0 : f' 0 = f_c 0 := by
      dsimp only [f']
      rw [hpoly0 t f_c ht]
      have h0 : (∑ j ∈ Finset.range m, polyEval t (a j) 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hpoly0 t (a j) ht, ha0 j (Finset.mem_range.mp hj)]
      rw [h0, add_zero]
    refine ⟨hf0, by rw [hf0], ?_⟩
    dsimp only [f', C]
    rw [haddL, ← hsumL]
    congr 1
    refine Finset.sum_congr rfl fun j _ => hfeld t (a j) x G
  · intro t t' sk z lam s b G ht' hlag hb0 f_new D
    have hfn0 : f_new 0 = sk := by
      dsimp only [f_new]
      have hrew : (∑ p ∈ Finset.range t, lam p * polyEval t' (b p) 0) =
          ∑ p ∈ Finset.range t, lam p * s p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hpoly0 t' (b p) ht', hb0 p (Finset.mem_range.mp hp)]
      rw [hrew, hlag]
    have hY : (∑ p ∈ Finset.range t, smul (lam p) (D p 0)) = smul sk G := by
      dsimp only [D]
      have hrew : (∑ p ∈ Finset.range t, smul (lam p) (smul (b p 0) G)) =
          ∑ p ∈ Finset.range t, smul (lam p * s p) G := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hb0 p (Finset.mem_range.mp hp), ← hmul]
      rw [hrew, hsumL, hlag]
    refine ⟨hfn0, hY, ?_⟩
    dsimp only [f_new, D]
    rw [← hsumL]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold polyEval
    rw [Finset.mul_sum, ← hsumL]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hmul]
    congr 1; ring

end B84G_2

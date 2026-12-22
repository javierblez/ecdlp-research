import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B108G_1

private lemma sum_range_comm {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
    (∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j) := by
  induction A with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih, Finset.sum_add_distrib]

/-- `Jolt` (Arun-Setty-Thaler, EUROCRYPT 2024) zkVM Instruction-Flag Multiplexing,
    Radix-`B` `c`-Chunk SumCheck Collation & Sparse One-Hot Pedersen Commitment Collapse Theorem. -/
theorem jolt_zkvm_flag_mux_and_collation
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (hone : ∀ (P : Gp), smul 1 P = P) :
    (∀ (K j : ℕ) (out : ℕ → F) (val : F),
      j < K →
      let f := fun k => if k = j then (1 : F) else 0
      (∑ k ∈ Finset.range K, f k * out k) = out j ∧
      (∑ k ∈ Finset.range K, f k * (val - out k)) = val - out j) ∧
    (∀ (T c : ℕ) (B : F) (eq : ℕ → F) (chunk : ℕ → ℕ → F),
      (∑ t ∈ Finset.range T, eq t * (∑ r ∈ Finset.range c, B ^ r * chunk t r)) =
        ∑ r ∈ Finset.range c, B ^ r * (∑ t ∈ Finset.range T, eq t * chunk t r)) ∧
    (∀ (T K : ℕ) (idx : ℕ → ℕ) (G : ℕ → ℕ → Gp),
      (∀ t < T, idx t < K) →
      (∑ t ∈ Finset.range T, ∑ k ∈ Finset.range K,
        smul (if k = idx t then (1 : F) else 0) (G t k)) =
      ∑ t ∈ Finset.range T, G t (idx t)) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  refine ⟨?_, ?_, ?_⟩
  · intro K j out val hj f
    have hsel : ∀ (g : ℕ → F), (∑ k ∈ Finset.range K, f k * g k) = g j := fun g => by
      have hite : (∑ k ∈ Finset.range K, f k * g k) = ∑ k ∈ Finset.range K, if k = j then g k else 0 :=
        Finset.sum_congr rfl fun k _ => by dsimp only [f]; split_ifs <;> simp
      rw [hite, Finset.sum_ite_eq' (Finset.range K) j, if_pos (Finset.mem_range.mpr hj)]
    exact ⟨hsel out, hsel (fun k => val - out k)⟩
  · intro T c B eq chunk
    have h1 : (∑ t ∈ Finset.range T, eq t * ∑ r ∈ Finset.range c, B ^ r * chunk t r) =
        ∑ t ∈ Finset.range T, ∑ r ∈ Finset.range c, B ^ r * (eq t * chunk t r) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [h1, sum_range_comm]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  · intro T K idx G hidx
    refine Finset.sum_congr rfl fun t ht => ?_
    have hite : (∑ k ∈ Finset.range K, smul (if k = idx t then (1 : F) else 0) (G t k)) =
        ∑ k ∈ Finset.range K, if k = idx t then G t k else 0 :=
      Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [hone, hzeroL]
    rw [hite, Finset.sum_ite_eq' (Finset.range K) (idx t),
      if_pos (Finset.mem_range.mpr (hidx t (Finset.mem_range.mp ht)))]

end B108G_1

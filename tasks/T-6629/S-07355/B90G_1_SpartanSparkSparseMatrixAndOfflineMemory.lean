import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B90G_1

def tsAt (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, j => if a k = j then tsAt a k j + 1 else tsAt a k j

def memHash {F : Type*} [CommRing F] (γ β : F) (addr : ℕ) (val : F) (ts : ℕ) : F :=
  γ + (addr : F) + β * val + β ^ 2 * (ts : F)

/-- `Spartan` / `Spark` Sparse-Matrix `O(K)` Nonzero Compression & Offline Read-Only Memory
    Timestamp Grand-Product Invariant Theorem (Setty, CRYPTO 2020). -/
theorem spartan_spark_sparse_matrix_and_offline_memory
    {F : Type*} [CommRing F] :
    (∀ (M K : ℕ) (row col : ℕ → ℕ) (val rx z : ℕ → F),
      (∀ k, k < K → row k < M) →
      (∑ r ∈ Finset.range M, rx r * ∑ k ∈ Finset.range K, if row k = r then val k * z (col k) else 0) =
      ∑ k ∈ Finset.range K, rx (row k) * val k * z (col k)) ∧
    (∀ (M K : ℕ) (a : ℕ → ℕ) (v : ℕ → F) (γ β : F),
      (∀ k, k < K → a k < M) →
      (∏ j ∈ Finset.range M, memHash γ β j (v j) 0) *
        (∏ k ∈ Finset.range K, memHash γ β (a k) (v (a k)) (tsAt a k (a k) + 1)) =
      (∏ k ∈ Finset.range K, memHash γ β (a k) (v (a k)) (tsAt a k (a k))) *
        (∏ j ∈ Finset.range M, memHash γ β j (v j) (tsAt a K j))) := by
  have hsum_comm : ∀ (A B : ℕ) (g : ℕ → ℕ → F),
      (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, g i j) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, g i j := by
    intro A B g
    induction A with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hprod_update : ∀ (M j0 : ℕ) (f g : ℕ → F), j0 < M →
      (∀ j, j < M → j ≠ j0 → g j = f j) →
      f j0 * (∏ j ∈ Finset.range M, g j) = g j0 * (∏ j ∈ Finset.range M, f j) := by
    intro M
    induction M with
    | zero => intro j0 _ _ hj0; omega
    | succ m ih =>
      intro j0 f g hj0 hneq
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      by_cases hjm : j0 = m
      · subst hjm
        have hpeq : (∏ j ∈ Finset.range j0, g j) = ∏ j ∈ Finset.range j0, f j :=
          Finset.prod_congr rfl fun j hj =>
            hneq j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)) (Nat.ne_of_lt (Finset.mem_range.mp hj))
        rw [hpeq]; ring
      · have hjlt : j0 < m := by omega
        have hgm : g m = f m := hneq m (Nat.lt_succ_self m) (Ne.symm hjm)
        have hih := ih j0 f g hjlt (fun j hj hne => hneq j (Nat.lt_succ_of_lt hj) hne)
        rw [hgm]
        calc f j0 * ((∏ j ∈ Finset.range m, g j) * f m)
            = (f j0 * ∏ j ∈ Finset.range m, g j) * f m := by ring
          _ = (g j0 * ∏ j ∈ Finset.range m, f j) * f m := by rw [hih]
          _ = g j0 * ((∏ j ∈ Finset.range m, f j) * f m) := by ring
  constructor
  · intro M K row col val rx z hrow
    have hmul : (∑ r ∈ Finset.range M, rx r * ∑ k ∈ Finset.range K, if row k = r then val k * z (col k) else 0) =
        ∑ r ∈ Finset.range M, ∑ k ∈ Finset.range K, if row k = r then rx r * val k * z (col k) else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : row k = r <;> simp [h, mul_assoc]
    rw [hmul, hsum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Finset.sum_ite_eq, Finset.mem_range.mpr (hrow k (Finset.mem_range.mp hk))]
  · intro M K a v γ β ha
    induction K with
    | zero => simp [tsAt]
    | succ k ih =>
      have hak : a k < M := ha k (Nat.lt_succ_self k)
      have hih := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
      have hupd := hprod_update M (a k)
        (fun j => memHash γ β j (v j) (tsAt a k j))
        (fun j => memHash γ β j (v j) (tsAt a (k + 1) j))
        hak
        (fun j _ hne => by simp [tsAt, Ne.symm hne])
      have hgk : memHash γ β (a k) (v (a k)) (tsAt a (k + 1) (a k)) =
          memHash γ β (a k) (v (a k)) (tsAt a k (a k) + 1) := by simp [tsAt]
      rw [hgk] at hupd
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc (∏ j ∈ Finset.range M, memHash γ β j (v j) 0) *
            ((∏ x ∈ Finset.range k, memHash γ β (a x) (v (a x)) (tsAt a x (a x) + 1)) *
              memHash γ β (a k) (v (a k)) (tsAt a k (a k) + 1))
          = ((∏ j ∈ Finset.range M, memHash γ β j (v j) 0) *
              ∏ x ∈ Finset.range k, memHash γ β (a x) (v (a x)) (tsAt a x (a x) + 1)) *
            memHash γ β (a k) (v (a k)) (tsAt a k (a k) + 1) := by ring
        _ = ((∏ x ∈ Finset.range k, memHash γ β (a x) (v (a x)) (tsAt a x (a x))) *
              ∏ j ∈ Finset.range M, memHash γ β j (v j) (tsAt a k j)) *
            memHash γ β (a k) (v (a k)) (tsAt a k (a k) + 1) := by rw [hih]
        _ = (∏ x ∈ Finset.range k, memHash γ β (a x) (v (a x)) (tsAt a x (a x))) *
            (memHash γ β (a k) (v (a k)) (tsAt a k (a k) + 1) *
              ∏ j ∈ Finset.range M, memHash γ β j (v j) (tsAt a k j)) := by ring
        _ = (∏ x ∈ Finset.range k, memHash γ β (a x) (v (a x)) (tsAt a x (a x))) *
            (memHash γ β (a k) (v (a k)) (tsAt a k (a k)) *
              ∏ j ∈ Finset.range M, memHash γ β j (v j) (tsAt a (k + 1) j)) := by rw [← hupd]
        _ = ((∏ x ∈ Finset.range k, memHash γ β (a x) (v (a x)) (tsAt a x (a x))) *
              memHash γ β (a k) (v (a k)) (tsAt a k (a k))) *
            ∏ j ∈ Finset.range M, memHash γ β j (v j) (tsAt a (k + 1) j) := by ring

end B90G_1

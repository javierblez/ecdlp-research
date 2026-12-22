import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B82G_1

def oneHot {F : Type*} [CommRing F] (a k : ℕ) : F :=
  if k = a then 1 else 0

def twistVal {F : Type*} [CommRing F] (val0 : ℕ → F) (waddr : ℕ → ℕ) (wv : ℕ → F) :
    ℕ → ℕ → F
  | k, 0 => val0 k
  | k, j + 1 => twistVal val0 waddr wv k j + oneHot (waddr j) k * (wv j - twistVal val0 waddr wv k j)

def twistInc {F : Type*} [CommRing F] (val0 : ℕ → F) (waddr : ℕ → ℕ) (wv : ℕ → F) (k j : ℕ) : F :=
  oneHot (waddr j) k * (wv j - twistVal val0 waddr wv k j)

/-- `Twist` & `Shout` (Setty-Thaler, 2025) Read/Write Memory Increment-Checking & One-Hot Lookup Theorem:
    `Shout` One-Hot Normalization/Transpose & `Twist` Prefix-Sum Reconstruction, Write Isolation & Conservation. -/
theorem twist_shout_memory_increment_checking {F : Type*} [CommRing F] :
    (∀ (K M : ℕ) (addr : ℕ → ℕ) (T w : ℕ → F), (∀ j, j < M → addr j < K) →
      (∀ j, j < M → (∑ k ∈ Finset.range K, oneHot (F := F) (addr j) k) = 1) ∧
      (∀ a k, oneHot (F := F) a k * (oneHot a k - 1) = 0) ∧
      (∀ j, j < M → (∑ k ∈ Finset.range K, oneHot (addr j) k * T k) = T (addr j)) ∧
      (∑ j ∈ Finset.range M, w j * T (addr j)) =
        ∑ k ∈ Finset.range K, (∑ j ∈ Finset.range M, w j * oneHot (addr j) k) * T k) ∧
    (∀ (K t : ℕ) (val0 wv : ℕ → F) (waddr : ℕ → ℕ), (∀ j, j < t → waddr j < K) →
      (∀ k, twistVal val0 waddr wv k t = val0 k + ∑ j ∈ Finset.range t, twistInc val0 waddr wv k j) ∧
      (∀ j, twistVal val0 waddr wv (waddr j) (j + 1) = wv j ∧
            ∀ k, k ≠ waddr j → twistVal val0 waddr wv k (j + 1) = twistVal val0 waddr wv k j) ∧
      (∑ k ∈ Finset.range K, twistVal val0 waddr wv k t) =
        (∑ k ∈ Finset.range K, val0 k) +
        ∑ j ∈ Finset.range t, (wv j - twistVal val0 waddr wv (waddr j) j)) := by
  have hsum_comm : ∀ (A B : ℕ) (f : ℕ → ℕ → F),
      (∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, f i j) =
      ∑ j ∈ Finset.range B, ∑ i ∈ Finset.range A, f i j := by
    intro A B f
    induction A with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range_succ]
  have hone_sum : ∀ (K a : ℕ) (g : ℕ → F), a < K →
      (∑ k ∈ Finset.range K, oneHot a k * g k) = g a := by
    intro K a g ha
    have hrew : (∑ k ∈ Finset.range K, oneHot a k * g k) =
        ∑ k ∈ Finset.range K, if k = a then g k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold oneHot
      by_cases hka : k = a <;> simp [hka]
    rw [hrew]
    simp [Finset.sum_ite_eq', Finset.mem_range.mpr ha]
  have hshout : ∀ (K M : ℕ) (addr : ℕ → ℕ) (T w : ℕ → F), (∀ j, j < M → addr j < K) →
      (∀ j, j < M → (∑ k ∈ Finset.range K, oneHot (F := F) (addr j) k) = 1) ∧
      (∀ a k, oneHot (F := F) a k * (oneHot a k - 1) = 0) ∧
      (∀ j, j < M → (∑ k ∈ Finset.range K, oneHot (addr j) k * T k) = T (addr j)) ∧
      (∑ j ∈ Finset.range M, w j * T (addr j)) =
        ∑ k ∈ Finset.range K, (∑ j ∈ Finset.range M, w j * oneHot (addr j) k) * T k := by
    intro K M addr T w hlt
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      have h := hone_sum K (addr j) (fun _ => (1 : F)) (hlt j hj)
      simpa using h
    · intro a k
      unfold oneHot
      by_cases hka : k = a <;> simp [hka]
    · intro j hj
      exact hone_sum K (addr j) T (hlt j hj)
    · have hlhs : (∑ j ∈ Finset.range M, w j * T (addr j)) =
          ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range K, w j * oneHot (addr j) k * T k := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← hone_sum K (addr j) T (hlt j (Finset.mem_range.mp hj)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hlhs, hsum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
  have htwist : ∀ (K t : ℕ) (val0 wv : ℕ → F) (waddr : ℕ → ℕ), (∀ j, j < t → waddr j < K) →
      (∀ k, twistVal val0 waddr wv k t = val0 k + ∑ j ∈ Finset.range t, twistInc val0 waddr wv k j) ∧
      (∀ j, twistVal val0 waddr wv (waddr j) (j + 1) = wv j ∧
            ∀ k, k ≠ waddr j → twistVal val0 waddr wv k (j + 1) = twistVal val0 waddr wv k j) ∧
      (∑ k ∈ Finset.range K, twistVal val0 waddr wv k t) =
        (∑ k ∈ Finset.range K, val0 k) +
        ∑ j ∈ Finset.range t, (wv j - twistVal val0 waddr wv (waddr j) j) := by
    intro K t val0 wv waddr hlt
    have hpref : ∀ (n k : ℕ),
        twistVal val0 waddr wv k n = val0 k + ∑ j ∈ Finset.range n, twistInc val0 waddr wv k j := by
      intro n k
      induction n with
      | zero => simp [twistVal]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        change twistVal val0 waddr wv k m + twistInc val0 waddr wv k m = _
        rw [ih]; ring
    have hiso : ∀ j, twistVal val0 waddr wv (waddr j) (j + 1) = wv j ∧
        ∀ k, k ≠ waddr j → twistVal val0 waddr wv k (j + 1) = twistVal val0 waddr wv k j := by
      intro j
      constructor
      · change twistVal val0 waddr wv (waddr j) j +
          oneHot (waddr j) (waddr j) * (wv j - twistVal val0 waddr wv (waddr j) j) = wv j
        unfold oneHot; simp
      · intro k hne
        change twistVal val0 waddr wv k j +
          oneHot (waddr j) k * (wv j - twistVal val0 waddr wv k j) = twistVal val0 waddr wv k j
        unfold oneHot; simp [hne]
    have hcons : (∑ k ∈ Finset.range K, twistVal val0 waddr wv k t) =
        (∑ k ∈ Finset.range K, val0 k) +
        ∑ j ∈ Finset.range t, (wv j - twistVal val0 waddr wv (waddr j) j) := by
      have hrew : (∑ k ∈ Finset.range K, twistVal val0 waddr wv k t) =
          (∑ k ∈ Finset.range K, val0 k) +
          ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range t, twistInc val0 waddr wv k j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => hpref t k
      rw [hrew, hsum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold twistInc
      exact hone_sum K (waddr j) (fun k => wv j - twistVal val0 waddr wv k j) (hlt j (Finset.mem_range.mp hj))
    exact ⟨hpref t, hiso, hcons⟩
  exact ⟨hshout, htwist⟩

end B82G_1

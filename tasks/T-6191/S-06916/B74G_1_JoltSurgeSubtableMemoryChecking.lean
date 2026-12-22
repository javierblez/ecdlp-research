import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace B74G_1

open Finset

def oneHot {F : Type*} [CommRing F] (j k : ℕ) : F :=
  if k = j then 1 else 0

def subtableEval {F : Type*} [CommRing F] (α c : ℕ)
    (coeff : ℕ → F) (subT : ℕ → ℕ → ℕ → F) (idx : ℕ → ℕ) : F :=
  ∑ a ∈ Finset.range α, coeff a * ∏ r ∈ Finset.range c, subT a r (idx r)

def rsFP {F : Type*} [CommRing F] (γ τ addr val ts : F) : F :=
  addr + γ * val + γ ^ 2 * ts - τ

private theorem oneHot_select {F : Type*} [CommRing F] (M j : ℕ) (hj : j < M) (v : ℕ → F) :
    ∑ k ∈ Finset.range M, oneHot j k * v k = v j := by
  have h : ∑ k ∈ Finset.range M, oneHot j k * v k = ∑ k ∈ Finset.range M, if k = j then v k else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold oneHot; split_ifs <;> ring
  rw [h, Finset.sum_ite_eq' (Finset.range M) j v]
  simp [Finset.mem_range.mpr hj]

private theorem single_cell_conservation {F : Type*} [CommRing F]
    (γ τ addr val : F) (m : ℕ) (ts : ℕ → F) :
    rsFP γ τ addr val (ts 0) * (∏ i ∈ Finset.range m, rsFP γ τ addr val (ts (i + 1))) =
      rsFP γ τ addr val (ts m) * (∏ i ∈ Finset.range m, rsFP γ τ addr val (ts i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc rsFP γ τ addr val (ts 0) *
          ((∏ i ∈ Finset.range m, rsFP γ τ addr val (ts (i + 1))) * rsFP γ τ addr val (ts (m + 1)))
        = (rsFP γ τ addr val (ts 0) * ∏ i ∈ Finset.range m, rsFP γ τ addr val (ts (i + 1))) *
          rsFP γ τ addr val (ts (m + 1)) := by ring
      _ = (rsFP γ τ addr val (ts m) * ∏ i ∈ Finset.range m, rsFP γ τ addr val (ts i)) *
          rsFP γ τ addr val (ts (m + 1)) := by rw [ih]
      _ = rsFP γ τ addr val (ts (m + 1)) *
          ((∏ i ∈ Finset.range m, rsFP γ τ addr val (ts i)) * rsFP γ τ addr val (ts m)) := by ring

/-- `Jolt` / `Surge` (Setty-Thaler-Wahby, EUROCRYPT 2024) One-Hot Subtable Tensor-Decomposed
    Lookup Lifting & Multi-Address Offline Memory-Checking Grand-Product Conservation Theorem. -/
theorem jolt_surge_subtable_memory_checking {F : Type*} [CommRing F] :
    (∀ (M j : ℕ), j < M →
      (∀ v : ℕ → F, ∑ k ∈ Finset.range M, oneHot j k * v k = v j) ∧
      (∑ k ∈ Finset.range M, oneHot (F := F) j k = 1) ∧
      (∀ k : ℕ, oneHot (F := F) j k * (oneHot j k - 1) = 0)) ∧
    (∀ (α c M : ℕ) (coeff : ℕ → F) (subT : ℕ → ℕ → ℕ → F) (idx : ℕ → ℕ),
      (∀ r < c, idx r < M) →
      subtableEval α c coeff subT idx =
        ∑ a ∈ Finset.range α, coeff a *
          ∏ r ∈ Finset.range c, ∑ k ∈ Finset.range M, oneHot (idx r) k * subT a r k) ∧
    (∀ (A : ℕ) (γ τ : F) (addr val : ℕ → F) (reads : ℕ → ℕ) (ts : ℕ → ℕ → F),
      (∏ a ∈ Finset.range A,
          rsFP γ τ (addr a) (val a) (ts a 0) *
            ∏ i ∈ Finset.range (reads a), rsFP γ τ (addr a) (val a) (ts a (i + 1))) =
        ∏ a ∈ Finset.range A,
          rsFP γ τ (addr a) (val a) (ts a (reads a)) *
            ∏ i ∈ Finset.range (reads a), rsFP γ τ (addr a) (val a) (ts a i)) := by
  have hone : ∀ (M j : ℕ), j < M →
      (∀ v : ℕ → F, ∑ k ∈ Finset.range M, oneHot j k * v k = v j) ∧
      (∑ k ∈ Finset.range M, oneHot (F := F) j k = 1) ∧
      (∀ k : ℕ, oneHot (F := F) j k * (oneHot j k - 1) = 0) := by
    intro M j hj
    refine ⟨oneHot_select M j hj, ?_, ?_⟩
    · have h := oneHot_select M j hj (fun _ => (1 : F))
      simpa using h
    · intro k; unfold oneHot; split_ifs <;> ring
  have hsurge : ∀ (α c M : ℕ) (coeff : ℕ → F) (subT : ℕ → ℕ → ℕ → F) (idx : ℕ → ℕ),
      (∀ r < c, idx r < M) →
      subtableEval α c coeff subT idx =
        ∑ a ∈ Finset.range α, coeff a *
          ∏ r ∈ Finset.range c, ∑ k ∈ Finset.range M, oneHot (idx r) k * subT a r k := by
    intro α c M coeff subT idx hidx
    unfold subtableEval
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    exact (oneHot_select M (idx r) (hidx r (Finset.mem_range.mp hr)) (subT a r)).symm
  have hmem : ∀ (A : ℕ) (γ τ : F) (addr val : ℕ → F) (reads : ℕ → ℕ) (ts : ℕ → ℕ → F),
      (∏ a ∈ Finset.range A,
          rsFP γ τ (addr a) (val a) (ts a 0) *
            ∏ i ∈ Finset.range (reads a), rsFP γ τ (addr a) (val a) (ts a (i + 1))) =
        ∏ a ∈ Finset.range A,
          rsFP γ τ (addr a) (val a) (ts a (reads a)) *
            ∏ i ∈ Finset.range (reads a), rsFP γ τ (addr a) (val a) (ts a i) := by
    intro A γ τ addr val reads ts
    refine Finset.prod_congr rfl fun a _ => ?_
    exact single_cell_conservation γ τ (addr a) (val a) (reads a) (ts a)
  exact ⟨hone, hsurge, hmem⟩

end B74G_1

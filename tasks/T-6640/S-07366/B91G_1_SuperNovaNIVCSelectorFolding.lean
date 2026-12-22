import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B91G_1

structure RR1CS (F : Type*) where
  a : ℕ → F
  b : ℕ → F
  c : ℕ → F
  e : ℕ → F
  u : F

def crossTerm {F : Type*} [CommRing F] (I1 I2 : RR1CS F) (i : ℕ) : F :=
  I1.a i * I2.b i + I2.a i * I1.b i - I1.u * I2.c i - I2.u * I1.c i

def foldStep {F : Type*} [CommRing F] (r : F) (I1 I2 : RR1CS F) : RR1CS F :=
  { a := fun i => I1.a i + r * I2.a i
    b := fun i => I1.b i + r * I2.b i
    c := fun i => I1.c i + r * I2.c i
    e := fun i => I1.e i + r * crossTerm I1 I2 i + r ^ 2 * I2.e i
    u := I1.u + r * I2.u }

def updateAcc {F : Type*} [CommRing F] (pc : ℕ) (r : F) (U : ℕ → RR1CS F) (u_in : RR1CS F) (j : ℕ) : RR1CS F :=
  if pc = j then foldStep r (U j) u_in else U j

def nivcRun {F : Type*} [CommRing F] :
    ℕ → (ℕ → ℕ) → (ℕ → F) → (ℕ → RR1CS F) → (ℕ → RR1CS F) → ℕ → RR1CS F
  | 0, _, _, U0, _ => U0
  | k + 1, pc, r, U0, u => updateAcc (pc k) (r k) (nivcRun k pc r U0 u) (u k)

/-- `SuperNova` Non-Uniform IVC (`NIVC`): One-Hot Program-Counter Selector Algebra,
    Multi-Accumulator Relaxed-R1CS Invariance & Scalar Conservation Theorem (Kothapalli-Setty, 2022). -/
theorem supernova_nivc_selector_folding
    {F : Type*} [CommRing F] :
    (∀ (L pc : ℕ) (x : ℕ → F), pc < L →
      let sel : ℕ → F := fun j => if pc = j then 1 else 0
      (∑ j ∈ Finset.range L, sel j) = 1 ∧
      (∀ j, sel j * (sel j - 1) = 0) ∧
      (∑ j ∈ Finset.range L, sel j * x j) = x pc) ∧
    (∀ (N L m : ℕ) (pc : ℕ → ℕ) (r : ℕ → F) (U0 u : ℕ → RR1CS F),
      (∀ k, k < N → pc k < L) →
      (∀ j, j < L → ∀ i, i < m → (U0 j).a i * (U0 j).b i = (U0 j).u * (U0 j).c i + (U0 j).e i) →
      (∀ k, k < N → ∀ i, i < m → (u k).a i * (u k).b i = (u k).u * (u k).c i + (u k).e i) →
      (∀ j, j < L → ∀ i, i < m →
        (nivcRun N pc r U0 u j).a i * (nivcRun N pc r U0 u j).b i =
        (nivcRun N pc r U0 u j).u * (nivcRun N pc r U0 u j).c i + (nivcRun N pc r U0 u j).e i) ∧
      (∑ j ∈ Finset.range L, (nivcRun N pc r U0 u j).u) =
        (∑ j ∈ Finset.range L, (U0 j).u) + ∑ k ∈ Finset.range N, r k * (u k).u) := by
  have hfold : ∀ (I1 I2 : RR1CS F) (r : F) (i : ℕ),
      I1.a i * I1.b i = I1.u * I1.c i + I1.e i →
      I2.a i * I2.b i = I2.u * I2.c i + I2.e i →
      (foldStep r I1 I2).a i * (foldStep r I1 I2).b i =
      (foldStep r I1 I2).u * (foldStep r I1 I2).c i + (foldStep r I1 I2).e i := by
    intro I1 I2 r i h1 h2
    dsimp only [foldStep, crossTerm]
    calc (I1.a i + r * I2.a i) * (I1.b i + r * I2.b i)
        = I1.a i * I1.b i + r * (I1.a i * I2.b i + I2.a i * I1.b i) + r ^ 2 * (I2.a i * I2.b i) := by ring
      _ = (I1.u * I1.c i + I1.e i) + r * (I1.a i * I2.b i + I2.a i * I1.b i) +
            r ^ 2 * (I2.u * I2.c i + I2.e i) := by rw [h1, h2]
      _ = (I1.u + r * I2.u) * (I1.c i + r * I2.c i) +
            (I1.e i + r * (I1.a i * I2.b i + I2.a i * I1.b i - I1.u * I2.c i - I2.u * I1.c i) +
              r ^ 2 * I2.e i) := by ring
  have hsum_add_one : ∀ (L pc : ℕ) (f : ℕ → F) (δ : F), pc < L →
      (∑ j ∈ Finset.range L, if pc = j then f j + δ else f j) =
      (∑ j ∈ Finset.range L, f j) + δ := by
    intro L pc f δ hpc
    have hsplit : (∑ j ∈ Finset.range L, if pc = j then f j + δ else f j) =
        (∑ j ∈ Finset.range L, f j) + (∑ j ∈ Finset.range L, if pc = j then δ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by by_cases h : pc = j <;> simp [h]
    rw [hsplit]
    congr 1
    simp [Finset.sum_ite_eq, Finset.mem_range.mpr hpc]
  constructor
  · intro L pc x hpc sel
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [sel]
      simp [Finset.sum_ite_eq, Finset.mem_range.mpr hpc]
    · intro j
      dsimp only [sel]
      by_cases h : pc = j <;> simp [h]
    · have hrew : (∑ j ∈ Finset.range L, sel j * x j) =
          ∑ j ∈ Finset.range L, if pc = j then x j else 0 := by
        refine Finset.sum_congr rfl fun j _ => by dsimp only [sel]; by_cases h : pc = j <;> simp [h]
      rw [hrew]
      simp [Finset.sum_ite_eq, Finset.mem_range.mpr hpc]
  · intro N L m pc r U0 u hpc hU0 hu
    induction N with
    | zero =>
      refine ⟨hU0, by simp [nivcRun]⟩
    | succ k ih =>
      obtain ⟨ih_sat, ih_u⟩ := ih
        (fun t ht => hpc t (Nat.lt_succ_of_lt ht))
        (fun t ht => hu t (Nat.lt_succ_of_lt ht))
      constructor
      · intro j hj i hi
        dsimp only [nivcRun, updateAcc]
        by_cases h : pc k = j
        · rw [if_pos h]
          exact hfold (nivcRun k pc r U0 u j) (u k) (r k) i
            (ih_sat j hj i hi) (hu k (Nat.lt_succ_self k) i hi)
        · rw [if_neg h]
          exact ih_sat j hj i hi
      · have hstep_u : (∑ j ∈ Finset.range L, (nivcRun (k + 1) pc r U0 u j).u) =
            (∑ j ∈ Finset.range L, (nivcRun k pc r U0 u j).u) + r k * (u k).u := by
          have hrew : (∑ j ∈ Finset.range L, (nivcRun (k + 1) pc r U0 u j).u) =
              ∑ j ∈ Finset.range L, if pc k = j then (nivcRun k pc r U0 u j).u + r k * (u k).u
                else (nivcRun k pc r U0 u j).u := by
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [nivcRun, updateAcc]
            by_cases h : pc k = j <;> simp [h, foldStep]
          rw [hrew]
          exact hsum_add_one L (pc k) (fun j => (nivcRun k pc r U0 u j).u) (r k * (u k).u)
            (hpc k (Nat.lt_succ_self k))
        rw [hstep_u, ih_u, Finset.sum_range_succ]
        ring

end B91G_1

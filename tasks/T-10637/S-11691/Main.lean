import Mathlib

open scoped BigOperators

namespace ECDLP.T10637

/-- Total baseline (capped) cost over the shared launch stream. -/
def totalCap {ι : Type*} [Fintype ι] (b : ι → ℚ) : ℚ :=
  ∑ i : ι, b i

/-- Total cycle-escape cost over the shared launch stream. -/
def totalCyc {ι : Type*} [Fintype ι] (c : ι → ℚ) : ℚ :=
  ∑ i : ι, c i

/-- Number of launched trails as a rational. -/
def Ncount (ι : Type*) [Fintype ι] : ℚ :=
  (Fintype.card ι : ℚ)

/-- Mean abort length over the cycle-aborted trails. -/
def muAbort {ι : Type*} [DecidableEq ι] (A : Finset ι) (a : ι → ℚ) : ℚ :=
  (∑ i ∈ A, a i) / (A.card : ℚ)

/-- Mean baseline trail length `Lbar = T_cap / N`. -/
def meanBaseline {ι : Type*} [Fintype ι] (b : ι → ℚ) : ℚ :=
  totalCap b / Ncount ι

/-- Fraction `p_c = C / N` of cycle-aborted trails. -/
def abortFraction {ι : Type*} [Fintype ι] (A : Finset ι) : ℚ :=
  (A.card : ℚ) / Ncount ι

/-- Coupling hypotheses for the cap-versus-cycle law.

The same index type `ι` indexes the launched trails of both protocols (shared
launch stream).  `A` is the set of cycle-aborted trails (those that repeat
before reaching a terminal point).

* `cap_aborted`: every cycle-aborted trail has no terminal point on its
  periodic orbit, so baseline runs to the cap `20 * D` and `b i = 20 * D`.
* `cycle_aborted`: immediate cycle escape stops such a trail at its first
  repeat time `a i`, so `c i = a i`.
* `ordinary_same`: every non-aborted trail reaches the same terminal before
  the cap and before any repeat, so `c i = b i` (no post-cap terminals or
  cap rescues).
-/
def CapCycleHyp {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (a b c : ι → ℚ) (D : ℚ) : Prop :=
  (∀ i ∈ A, b i = 20 * D) ∧
  (∀ i ∈ A, c i = a i) ∧
  (∀ i ∉ A, c i = b i)

/-- `C * mu` equals the sum of abort lengths over `A`, also when `C = 0`. -/
theorem card_mul_muAbort {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (a : ι → ℚ) :
    (A.card : ℚ) * muAbort A a = ∑ i ∈ A, a i := by
  unfold muAbort
  by_cases hA : A.card = 0
  · have hempty : A = ∅ := Finset.card_eq_zero.mp hA
    simp [hempty]
  · have hq : (A.card : ℚ) ≠ 0 := by exact_mod_cast hA
    exact mul_div_cancel₀ _ hq

/-- Summed form of the exact cap-versus-cycle saving identity:
`T_cap - T_cyc = sum_{i in A} (20D - a_i)`. -/
theorem cap_cycle_identity_aborted_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (a b c : ι → ℚ) (D : ℚ)
    (h : CapCycleHyp A a b c D) :
    totalCap b - totalCyc c = ∑ i ∈ A, (20 * D - a i) := by
  classical
  have hsum : totalCap b - totalCyc c = ∑ i : ι, (b i - c i) := by
    simp [totalCap, totalCyc, Finset.sum_sub_distrib]
  rw [hsum]
  have hsub : ∑ i : ι, (b i - c i) = ∑ i ∈ A, (b i - c i) := by
    exact (Finset.sum_subset (Finset.subset_univ A) (by
      intro i _ hi
      rw [h.2.2 i hi, sub_self])).symm
  rw [hsub]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h.1 i hi, h.2.1 i hi]

/-- Exact cap-versus-cycle saving identity:
`T_cap - T_cyc = C * (20D - mu)` with `C = |A|` and `mu` the mean abort
length over `A`. -/
theorem cap_cycle_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (a b c : ι → ℚ) (D : ℚ)
    (h : CapCycleHyp A a b c D) :
    totalCap b - totalCyc c =
      (A.card : ℚ) * (20 * D - muAbort A a) := by
  rw [cap_cycle_identity_aborted_sum A a b c D h]
  have hmul : (A.card : ℚ) * muAbort A a = ∑ i ∈ A, a i :=
    card_mul_muAbort A a
  have hsum_sub : ∑ i ∈ A, (20 * D - a i) =
      (A.card : ℚ) * (20 * D) - ∑ i ∈ A, a i := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_sub, ← hmul]
  ring

/-- Divided identity:
`(T_cap - T_cyc)/(N * Lbar) = (C/N) * (20D - mu) / Lbar`
whenever `N > 0` and `T_cap > 0`. -/
theorem cap_cycle_divided_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (a b c : ι → ℚ) (D : ℚ)
    (h : CapCycleHyp A a b c D)
    (hN : 0 < Ncount ι) (hT : 0 < totalCap b) :
    (totalCap b - totalCyc c) / (Ncount ι * meanBaseline b) =
      abortFraction A * (20 * D - muAbort A a) / meanBaseline b := by
  have hid := cap_cycle_identity A a b c D h
  have hNne : Ncount ι ≠ 0 := ne_of_gt hN
  have hTne : totalCap b ≠ 0 := ne_of_gt hT
  have hLne : meanBaseline b ≠ 0 := by
    rw [meanBaseline]
    exact div_ne_zero hTne hNne
  rw [hid]
  unfold abortFraction
  field_simp [hNne, hLne]

/-- Threshold equivalence:
`(T_cap - T_cyc)/T_cap >= 1/5` iff
`(C/N) * (20D - mu) >= (1/5) * Lbar`,
under `N > 0`, `T_cap > 0`, and the coupling hypotheses. -/
theorem reduction_ge_one_fifth_iff_threshold
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (a b c : ι → ℚ) (D : ℚ)
    (h : CapCycleHyp A a b c D)
    (hN : 0 < Ncount ι) (hT : 0 < totalCap b) :
    (totalCap b - totalCyc c) / totalCap b ≥ (1 / 5 : ℚ) ↔
      abortFraction A * (20 * D - muAbort A a) ≥
        (1 / 5 : ℚ) * meanBaseline b := by
  have hid := cap_cycle_identity A a b c D h
  have hNne : Ncount ι ≠ 0 := ne_of_gt hN
  have hTne : totalCap b ≠ 0 := ne_of_gt hT
  have hLeft :
      ((totalCap b - totalCyc c) / totalCap b ≥ (1 / 5 : ℚ)) ↔
        (1 / 5 : ℚ) * totalCap b ≤
          (A.card : ℚ) * (20 * D - muAbort A a) := by
    rw [ge_iff_le, hid]
    rw [le_div_iff₀ hT]
  have hRight :
      (abortFraction A * (20 * D - muAbort A a) ≥
          (1 / 5 : ℚ) * meanBaseline b) ↔
        (1 / 5 : ℚ) * totalCap b ≤
          (A.card : ℚ) * (20 * D - muAbort A a) := by
    rw [ge_iff_le]
    unfold abortFraction meanBaseline
    have hleft :
        (1 / 5 : ℚ) * (totalCap b / Ncount ι) =
          ((1 / 5 : ℚ) * totalCap b) / Ncount ι := by ring
    have hright :
        ((A.card : ℚ) / Ncount ι) * (20 * D - muAbort A a) =
          ((A.card : ℚ) * (20 * D - muAbort A a)) / Ncount ι := by ring
    rw [hleft, hright]
    rw [div_le_div_iff_of_pos_right hN]
  exact hLeft.trans hRight.symm

end ECDLP.T10637

import Mathlib.Tactic

/-!
# Decomposition-BSGS cost bounds over ZMod r (R1093, T-10022)

Eigenvalue-independent cost model for a k-list meet-in-the-middle search in a
cyclic group of prime order r.  A target scalar in ZMod r is covered by a box
with side lengths b_1, ..., b_k; the search cost is the product of the first
k-1 box lengths plus the last box length.  The only arithmetic input is the
covering condition (product of the box lengths) >= r.  No endomorphism
eigenvalue is used.

The two-level and three-level cases are specializations of the general
two-term AM-GM inequality.  The general finite-k case is proved for an
arbitrary finite index type with a distinguished last box; this is the
k-list decomposition cost model.  The standard identity
`Finset.prod (Finset.univ.erase i0) b * b i0 = Finset.prod Finset.univ b`
is the bookkeeping that identifies the erased product with the full product.

Open question (labelled, not claimed, not used): a refined k >= 4 optimality
/ constant question for the optimal meet-in-the-middle split.  The AM-GM floor
proved below is unconditional for every k; this refined optimality question
is left open and is not claimed as a theorem.
-/

namespace ECDLP.R1093.DecompBSGS

open scoped BigOperators

/-- Two-term AM-GM with an explicit lower bound on the product. -/
theorem two_term_amgm {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (h : r ≤ A * B) : 2 * Real.sqrt r ≤ A + B := by
  have hAB : 0 ≤ A * B := le_trans hr h
  have hsqrt : Real.sqrt r ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt h
  have hgeom : 2 * Real.sqrt (A * B) ≤ A + B := by
    have hsq : (2 * Real.sqrt (A * B)) ^ 2 ≤ (A + B) ^ 2 := by
      have hs : Real.sqrt (A * B) ^ 2 = A * B := Real.sq_sqrt hAB
      nlinarith [hs, sq_nonneg (A - B)]
    have hnonneg₁ : 0 ≤ 2 * Real.sqrt (A * B) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hnonneg₂ : 0 ≤ A + B := add_nonneg hA hB
    have habs : |2 * Real.sqrt (A * B)| ≤ |A + B| := (sq_le_sq.mp hsq)
    simpa [abs_of_nonneg hnonneg₁, abs_of_nonneg hnonneg₂] using habs
  have h2 : 2 * Real.sqrt r ≤ 2 * Real.sqrt (A * B) :=
    mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  linarith

/-- Two-level decomposition: b_1*b_2 >= r implies b_1+b_2 >= 2*sqrt(r). -/
theorem two_level_cost (b1 b2 r : ℕ) (hr : 0 < r) (h : r ≤ b1 * b2) :
    2 * Real.sqrt (r : ℝ) ≤ (b1 : ℝ) + (b2 : ℝ) := by
  have hR : (0 : ℝ) ≤ r := le_of_lt (by exact_mod_cast hr)
  have h' : (r : ℝ) ≤ (b1 : ℝ) * (b2 : ℝ) := by exact_mod_cast h
  exact two_term_amgm (Nat.cast_nonneg b1) (Nat.cast_nonneg b2) hR h'

/-- Three-level decomposition: b_1*b_2*b_3 >= r implies
b_1*b_2 + b_3 >= 2*sqrt(r). -/
theorem three_level_cost (b1 b2 b3 r : ℕ) (hr : 0 < r)
    (h : r ≤ b1 * b2 * b3) :
    2 * Real.sqrt (r : ℝ) ≤ (b1 : ℝ) * (b2 : ℝ) + (b3 : ℝ) := by
  have hR : (0 : ℝ) ≤ r := le_of_lt (by exact_mod_cast hr)
  have h' : (r : ℝ) ≤ ((b1 : ℝ) * (b2 : ℝ)) * (b3 : ℝ) := by
    have hR2 : (r : ℝ) ≤ (b1 : ℝ) * (b2 : ℝ) * (b3 : ℝ) := by exact_mod_cast h
    simpa [mul_assoc] using hR2
  exact two_term_amgm (mul_nonneg (Nat.cast_nonneg b1) (Nat.cast_nonneg b2))
    (Nat.cast_nonneg b3) hR h'

/-- General k-list decomposition with a distinguished last box i0.
The cost is the product of all boxes except i0 plus the last box length.
Here k = Fintype.card ι.  The hypothesis is the covering condition on the
erased product times the last box length; by the standard
`Finset.prod_erase_mul` identity this is equivalent to the full product
condition `r <= ∏ i, b i`. -/
theorem general_k_cost (ι : Type*) [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (i0 : ι) (r : ℕ) (hr : 0 < r)
    (h : r ≤ Finset.prod (Finset.univ.erase i0) b * b i0) :
    2 * Real.sqrt (r : ℝ) ≤
      Finset.prod (Finset.univ.erase i0) (fun i => (b i : ℝ)) + (b i0 : ℝ) := by
  have hR : (0 : ℝ) ≤ r := le_of_lt (by exact_mod_cast hr)
  have h' : (r : ℝ) ≤
      Finset.prod (Finset.univ.erase i0) (fun i => (b i : ℝ)) * (b i0 : ℝ) := by
    exact_mod_cast h
  exact two_term_amgm
    (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (b i)))
    (Nat.cast_nonneg (b i0)) hR h'

/-- General k-list version stated with the full product over all k boxes. -/
theorem general_k_cost_full (ι : Type*) [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (i0 : ι) (r : ℕ) (hr : 0 < r)
    (h : r ≤ Finset.prod Finset.univ b) :
    2 * Real.sqrt (r : ℝ) ≤
      Finset.prod (Finset.univ.erase i0) (fun i => (b i : ℝ)) + (b i0 : ℝ) := by
  apply general_k_cost (ι := ι) b i0 r hr
  have h' : r ≤ Finset.prod (Finset.univ.erase i0) b * b i0 := by
    rw [Finset.prod_erase_mul (s := Finset.univ) (f := b)
      (h := Finset.mem_univ i0)]
    exact h
  exact h'

/-- Omega(sqrt r) floor for the general cyclic-group model, with explicit
constant 2: every covering decomposition has cost at least 2*sqrt(r). -/
theorem general_cyclic_group_omega_floor (ι : Type*) [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (i0 : ι) (r : ℕ) (hr : 0 < r)
    (h : r ≤ Finset.prod (Finset.univ.erase i0) b * b i0) :
    (2 : ℝ) * Real.sqrt (r : ℝ) ≤
      Finset.prod (Finset.univ.erase i0) (fun i => (b i : ℝ)) + (b i0 : ℝ) :=
  general_k_cost ι b i0 r hr h

/-- Omega(sqrt r) floor in the full-product form
`r <= ∏ i, b i`, matching the k-list cost
`prod_{i != last} b_i + b_last`. -/
theorem general_cyclic_group_omega_floor_full (ι : Type*) [Fintype ι] [DecidableEq ι]
    (b : ι → ℕ) (i0 : ι) (r : ℕ) (hr : 0 < r)
    (h : r ≤ Finset.prod Finset.univ b) :
    (2 : ℝ) * Real.sqrt (r : ℝ) ≤
      Finset.prod (Finset.univ.erase i0) (fun i => (b i : ℝ)) + (b i0 : ℝ) :=
  general_k_cost_full ι b i0 r hr h

end ECDLP.R1093.DecompBSGS

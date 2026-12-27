import Mathlib

namespace ECDLP.Barrier9807

/-- A deterministic covering BSGS variant, counting model.

`m` = number of stored baby steps (collision-resolution table size),
`g` = number of giant steps, `B` = collision-resolution budget,
`r` = prime group order.  The variant *covers* when every one of the
`r` residues is represented by at least one (baby, giant) pair; this
is the deterministic guarantee condition for BSGS-style resolution.
Work is counted as `m + g` group operations.  This model does NOT
capture probabilistic lambda-collision walks, advice/precomputation,
or expected-work-with-restarts semantics, which the task statement
does not define. -/
structure CoveringVariant where
  m : ℕ
  g : ℕ
  B : ℕ
  r : ℕ
  covers : r ≤ m * g
  budget : m ≤ B
  smallBudget : 10 * B < r

/-- Work of a covering variant. -/
def work (v : CoveringVariant) : ℕ := v.m + v.g

/-- Covering necessity: if the pair-representation map
`Fin m × Fin g → Fin r` is surjective, then `r ≤ m * g`. -/
theorem covering_necessary {m g r : ℕ}
    (f : Fin m × Fin g → Fin r) (hf : Function.Surjective f) :
    r ≤ m * g := by
  have h := Fintype.card_le_of_surjective f hf
  simpa using h

/-- Squared AM-GM barrier: `4r ≤ work^2`, i.e. `work ≥ 2√r`. -/
theorem four_mul_r_le_work_sq (v : CoveringVariant) :
    4 * v.r ≤ (work v) ^ 2 := by
  have hc : (v.r : ℝ) ≤ (v.m : ℝ) * v.g := by exact_mod_cast v.covers
  have h : ((4 * v.r : ℕ) : ℝ) ≤ (((work v) ^ 2 : ℕ) : ℝ) := by
    push_cast
    unfold work
    push_cast
    nlinarith [hc, sq_nonneg ((v.m : ℝ) - v.g)]
  exact_mod_cast h

/-- Main barrier in the covering model: work is at least `2√r`,
hence in particular at least `c√r` for every `c ≤ 2`, including
`c = 0.85`.  The budget hypothesis `B < r/10` is not needed for
this constant; it instead forces many giant steps (next theorem). -/
theorem work_ge_two_sqrt (v : CoveringVariant) :
    2 * Real.sqrt v.r ≤ (work v : ℝ) := by
  have h4 : (4 : ℝ) * v.r ≤ (work v : ℝ) ^ 2 := by
    exact_mod_cast four_mul_r_le_work_sq v
  have hsqrt : Real.sqrt ((4 : ℝ) * v.r) ≤ Real.sqrt ((work v : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt h4
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    Real.sqrt_sq (by positivity : (0:ℝ) ≤ work v)] at hsqrt
  have h2 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2] at hsqrt
  exact hsqrt

/-- Corollary with the task's constant: `0.85 * √r ≤ work`. -/
theorem work_ge_point85_sqrt (v : CoveringVariant) :
    (0.85 : ℝ) * Real.sqrt v.r ≤ (work v : ℝ) := by
  have h := work_ge_two_sqrt v
  have hs : (0:ℝ) ≤ Real.sqrt v.r := Real.sqrt_nonneg _
  nlinarith

/-- Budget consequence: if the table fits the budget `m ≤ B` with
`10B < r` and the variant covers with `m > 0`, then `g > 10`:
a small collision-resolution budget forces many giant steps. -/
theorem giant_steps_gt_ten (v : CoveringVariant) (hm : 0 < v.m) :
    10 < v.g := by
  by_contra h
  push_neg at h
  have h1 : v.m * v.g ≤ v.m * 10 := Nat.mul_le_mul_left v.m h
  have h2 : v.m * 10 ≤ v.B * 10 := Nat.mul_le_mul_right 10 v.budget
  have hc := v.covers
  have hs := v.smallBudget
  omega

/-- Non-vacuity: the model is inhabited, e.g. `m = g = 32`,
`B = 32`, `r = 1000` (covers since `1000 ≤ 1024`, `10B = 320 < 1000`). -/
def exampleVariant : CoveringVariant where
  m := 32
  g := 32
  B := 32
  r := 1000
  covers := by norm_num
  budget := by norm_num
  smallBudget := by norm_num

theorem example_work : work exampleVariant = 64 := rfl

end ECDLP.Barrier9807

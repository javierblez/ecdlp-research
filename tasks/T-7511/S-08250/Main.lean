import Mathlib

namespace ECDLP.R328

/-- Helper lemma: if `r ∣ d` and `-r < d < r`, then `d = 0`. -/
theorem eq_zero_of_dvd_of_abs_lt (r d : Int)
    (hdiv : r ∣ d) (hlow : -r < d) (hhigh : d < r) :
    d = 0 := by
  rcases hdiv with ⟨q, hq⟩
  have hr_pos : 0 < r := by linarith
  by_contra hne
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hne
    rw [hq, hq0, mul_zero]
  rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
  · have hq_le : q ≤ -1 := by omega
    have hrq : r * q ≤ -r := by nlinarith
    linarith
  · have hq_ge : 1 ≤ q := by omega
    have hrq : r ≤ r * q := by nlinarith
    linarith

/-- Exact integer scalar recovery for endpoint-seeded Pollard Kangaroo (`tame` at `b`, `wild` at `k`
in `[a, b]` with interval width `W = b - a < r`): for non-negative tame and wild travel distances
`0 ≤ dT < r - (b - a)` and `0 ≤ dW < r`, any modular collision `r ∣ ((b + dT) - (k + dW))`
uniquely determines `k = b + dT - dW` in `ℤ`. -/
theorem kangaroo_exact_int_recovery (a b r k dT dW : Int)
    (ha : a ≤ k) (hb : k ≤ b) (hW : b - a < r)
    (hdT_nonneg : 0 ≤ dT) (hdT_ub : dT < r - (b - a))
    (hdW_nonneg : 0 ≤ dW) (hdW_ub : dW < r)
    (hcoll : r ∣ ((b + dT) - (k + dW))) :
    k = b + dT - dW := by
  have hr_pos : 0 < r := by linarith [ha, hb, hW]
  have hdiff_dvd : r ∣ ((b + dT - dW) - k) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hcoll
  have hlow : -r < (b + dT - dW) - k := by
    linarith [hb, hdT_nonneg, hdW_ub, hr_pos]
  have hhigh : (b + dT - dW) - k < r := by
    linarith [ha, hdT_ub, hdW_nonneg, hW]
  have hzero : (b + dT - dW) - k = 0 :=
    eq_zero_of_dvd_of_abs_lt r ((b + dT - dW) - k) hdiff_dvd hlow hhigh
  linarith

/-- Midpoint-seeded Pollard Kangaroo exact integer scalar recovery and uniqueness in `ℤ`:
when the tame kangaroo starts at `m0 = (a + b) / 2` (`⌊(a + b) / 2⌋`) and collides with a wild
kangaroo starting at `[k]G` for `k ∈ [a, b]` with `b - a < r`, for non-negative travel distances
`0 ≤ dT < r - (m0 - a)` and `0 ≤ dW < r - (b - m0)`, the modular collision
`r ∣ ((m0 + dT) - (k + dW))` forces `k = m0 + dT - dW` uniquely in `ℤ`. -/
theorem kangaroo_midpoint_int_recovery (a b r k dT dW : Int)
    (ha : a ≤ k) (hb : k ≤ b) (hW : b - a < r)
    (hdT_nonneg : 0 ≤ dT) (hdT_ub : dT < r - ((a + b) / 2 - a))
    (hdW_nonneg : 0 ≤ dW) (hdW_ub : dW < r - (b - (a + b) / 2))
    (hcoll : r ∣ (((a + b) / 2 + dT) - (k + dW))) :
    k = (a + b) / 2 + dT - dW ∧
    ∀ k' : Int,
      a ≤ k' → k' ≤ b →
      r ∣ (((a + b) / 2 + dT) - (k' + dW)) →
      k' = (a + b) / 2 + dT - dW := by
  have hr_pos : 0 < r := by linarith [ha, hb, hW]
  have extract : ∀ x : Int, a ≤ x → x ≤ b →
      r ∣ (((a + b) / 2 + dT) - (x + dW)) →
      x = (a + b) / 2 + dT - dW := by
    intro x hax hxb hdivx
    have hdiff_dvd : r ∣ (((a + b) / 2 + dT - dW) - x) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hdivx
    have hlow : -r < ((a + b) / 2 + dT - dW) - x := by
      linarith [hxb, hdT_nonneg, hdW_ub, hr_pos]
    have hhigh : ((a + b) / 2 + dT - dW) - x < r := by
      linarith [hax, hdT_ub, hdW_nonneg, hW]
    have hzero : ((a + b) / 2 + dT - dW) - x = 0 :=
      eq_zero_of_dvd_of_abs_lt r (((a + b) / 2 + dT - dW) - x) hdiff_dvd hlow hhigh
    linarith
  exact ⟨extract k ha hb hcoll, extract⟩

/-- Group-level midpoint Kangaroo collision theorem in any `AddCommGroup`:
if `G` has additive order `r` (`b - a < r`) and `((a + b) / 2 + dT) • G = Q + dW • G`
where `Q = k • G` for `k ∈ [a, b]`, then `k = (a + b) / 2 + dT - dW` identically in `ℤ`. -/
theorem kangaroo_midpoint_group_recovery {A : Type*} [AddCommGroup A]
    (G Q : A) (r : Nat) (a b k dT dW : Int)
    (hord : addOrderOf G = r)
    (hQ : Q = k • G)
    (ha : a ≤ k) (hb : k ≤ b) (hW : b - a < (r : Int))
    (hdT_nonneg : 0 ≤ dT) (hdT_ub : dT < (r : Int) - ((a + b) / 2 - a))
    (hdW_nonneg : 0 ≤ dW) (hdW_ub : dW < (r : Int) - (b - (a + b) / 2))
    (hpoint_coll : ((a + b) / 2 + dT) • G = Q + dW • G) :
    k = (a + b) / 2 + dT - dW := by
  have hsub_zero : (((a + b) / 2 + dT) - (k + dW)) • G = 0 := by
    rw [sub_zsmul, hpoint_coll, hQ, add_zsmul]
    abel
  have hdvd_ord : (addOrderOf G : Int) ∣ (((a + b) / 2 + dT) - (k + dW)) :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub_zero
  rw [hord] at hdvd_ord
  exact (kangaroo_midpoint_int_recovery a b (r : Int) k dT dW
    ha hb hW hdT_nonneg hdT_ub hdW_nonneg hdW_ub hdvd_ord).1

/-- Exact algebraic AM-GM square-completion identity for Pollard Kangaroo mean jump size `m`:
`(W + 2 * m^2)^2 - 8 * m^2 * W = (W - 2 * m^2)^2`. -/
theorem kangaroo_jump_amgm_identity (W m : Int) :
    (W + 2 * m ^ 2) ^ 2 - 8 * m ^ 2 * W = (W - 2 * m ^ 2) ^ 2 := by
  ring

/-- AM-GM jump-optimality bound: `8 * m^2 * W ≤ (W + 2 * m^2)^2`, with equality at `W = 2 * m^2`. -/
theorem kangaroo_jump_amgm (W m : Int) :
    8 * m ^ 2 * W ≤ (W + 2 * m ^ 2) ^ 2 := by
  have hid := kangaroo_jump_amgm_identity W m
  have hsq : 0 ≤ (W - 2 * m ^ 2) ^ 2 := sq_nonneg (W - 2 * m ^ 2)
  linarith

/-- Parallel aggregate work conservation lower bound under `M`-processor van Oorschot-Wiener
Kangaroo execution: `2 * S ≤ M * (perProc + overhead)`. -/
theorem kangaroo_parallel_work_bound (S totalSteps M perProc overhead : Int)
    (hwork : 2 * S ≤ totalSteps)
    (hsched : totalSteps ≤ M * perProc + M * overhead) :
    2 * S ≤ M * (perProc + overhead) := by
  linarith

/-- Packaged `ECDLP.R328.H1` synthesis combining endpoint-seeded recovery, midpoint-seeded recovery,
AM-GM jump optimality, and `M`-processor aggregate work conservation. -/
theorem H1 (a b r k dT1 dW1 dT2 dW2 W m S totalSteps M perProc overhead : Int)
    (ha : a ≤ k) (hb : k ≤ b) (hW : b - a < r)
    (hdT1_nn : 0 ≤ dT1) (hdT1_ub : dT1 < r - (b - a))
    (hdW1_nn : 0 ≤ dW1) (hdW1_ub : dW1 < r)
    (hcoll1 : r ∣ ((b + dT1) - (k + dW1)))
    (hdT2_nn : 0 ≤ dT2) (hdT2_ub : dT2 < r - ((a + b) / 2 - a))
    (hdW2_nn : 0 ≤ dW2) (hdW2_ub : dW2 < r - (b - (a + b) / 2))
    (hcoll2 : r ∣ (((a + b) / 2 + dT2) - (k + dW2)))
    (hwork : 2 * S ≤ totalSteps)
    (hsched : totalSteps ≤ M * perProc + M * overhead) :
    k = b + dT1 - dW1 ∧
    k = (a + b) / 2 + dT2 - dW2 ∧
    8 * m ^ 2 * W ≤ (W + 2 * m ^ 2) ^ 2 ∧
    2 * S ≤ M * (perProc + overhead) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact kangaroo_exact_int_recovery a b r k dT1 dW1 ha hb hW hdT1_nn hdT1_ub hdW1_nn hdW1_ub hcoll1
  · exact (kangaroo_midpoint_int_recovery a b r k dT2 dW2 ha hb hW hdT2_nn hdT2_ub hdW2_nn hdW2_ub hcoll2).1
  · exact kangaroo_jump_amgm W m
  · exact kangaroo_parallel_work_bound S totalSteps M perProc overhead hwork hsched

end ECDLP.R328

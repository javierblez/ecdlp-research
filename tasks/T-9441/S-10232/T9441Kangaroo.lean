import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# T-9441: Pollard-Kangaroo Collision Extraction and Sharp AM-GM Step-Mean Optimality

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.Kangaroo`:
1. Exact cyclic-subgroup tame-wild collision congruence over `ZMod r`, canonical `Nat`
   and no-wrap `Int` recovery, shifted-interval `[a, a + W]` recovery, negation-map
   extraction, and same-herd (tame-tame / wild-wild) degeneracy characterization.
2. Exact integer and real AM-GM step-mean optimality barrier for Pollard's kangaroo
   expected group operations `W / (2 * m) + 2 * m >= 2 * sqrt W`, sharp equality
   characterization `4 * m ^ 2 = W` (`m = sqrt W / 2`), general scaling symmetry
   `alpha + 1 / alpha`, and exact `+25%` (`5 / 2` vs `2`) suboptimality at `m*/2` and `2*m*`.
-/

namespace ECDLP.Kangaroo

section CollisionExtraction

variable {G : Type*} [AddCommGroup G]

/-- Two integer scalar multiples of `P` coincide iff their scalars agree in `ZMod r`
where `r = addOrderOf P`. -/
theorem zsmul_eq_iff_zmod {P : G} {r : ℕ} (hr : addOrderOf P = r) (a b : ℤ) :
    a • P = b • P ↔ ((a : ZMod r) = (b : ZMod r)) := by
  rw [zsmul_eq_zsmul_iff_modEq, hr, ZMod.intCast_eq_intCast_iff]

/-- Tame-wild collision congruence (integer distances): if `Q = n • P` and
`dT • P = Q + dW • P`, then `((dT - dW : ℤ) : ZMod r) = (n : ZMod r)`. -/
theorem tame_wild_collision_zmod {P Q : G} {r : ℕ} (hr : addOrderOf P = r)
    {n dT dW : ℤ} (hQ : Q = n • P) (hcol : dT • P = Q + dW • P) :
    ((dT - dW : ℤ) : ZMod r) = (n : ZMod r) := by
  have h1 : (dT - dW) • P = n • P := by
    rw [sub_zsmul, hcol, hQ]
    abel
  exact (zsmul_eq_iff_zmod hr (dT - dW) n).mp h1

/-- Symmetric wild-tame collision congruence: `Q + dW • P = dT • P` yields the same
congruence mod `r`. -/
theorem wild_tame_collision_zmod {P Q : G} {r : ℕ} (hr : addOrderOf P = r)
    {n dT dW : ℤ} (hQ : Q = n • P) (hcol : Q + dW • P = dT • P) :
    ((dT - dW : ℤ) : ZMod r) = (n : ZMod r) :=
  tame_wild_collision_zmod hr hQ hcol.symm

/-- Natural-number distance specialization of tame-wild collision congruence. -/
theorem tame_wild_collision_zmod_nat {P Q : G} {r : ℕ} (hr : addOrderOf P = r)
    {n dT dW : ℕ} (hQ : Q = n • P) (hcol : dT • P = Q + dW • P) :
    (((dT : ℤ) - (dW : ℤ)) : ZMod r) = (n : ZMod r) := by
  have hQ' : Q = (n : ℤ) • P := by
    rw [hQ, natCast_zsmul]
  have hcol' : (dT : ℤ) • P = Q + (dW : ℤ) • P := by
    rw [natCast_zsmul, natCast_zsmul]
    exact hcol
  simpa using tame_wild_collision_zmod hr hQ' hcol'

/-- Canonical `Nat` recovery: for `0 < r` and any tame-wild collision `dT • P = Q + dW • P`,
the canonical residue `((dT - dW : ℤ) : ZMod r).val` satisfies `m • P = Q`. -/
theorem tame_wild_canonical_nat_recovery {P Q : G} {r : ℕ} (hr : addOrderOf P = r)
    (hrpos : 0 < r) {n dT dW : ℤ} (hQ : Q = n • P) (hcol : dT • P = Q + dW • P) :
    (((dT - dW : ℤ) : ZMod r).val) • P = Q := by
  have : NeZero r := ⟨Nat.ne_of_gt hrpos⟩
  have hz : ((dT - dW : ℤ) : ZMod r) = (n : ZMod r) :=
    tame_wild_collision_zmod hr hQ hcol
  have hm : ((((dT - dW : ℤ) : ZMod r).val : ℤ) : ZMod r) = (n : ZMod r) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hz]
  have hEq : ((((dT - dW : ℤ) : ZMod r).val : ℤ)) • P = n • P :=
    (zsmul_eq_iff_zmod hr _ n).mpr hm
  rw [hQ, ← hEq, natCast_zsmul]

/-- Exact integer recovery without modular wrap-around: if `|dT - dW - n| < r`,
then a tame-wild collision recovers `dT - dW = n` exactly in `ℤ`. -/
theorem tame_wild_exact_int_recovery {P Q : G} {r : ℕ} (hr : addOrderOf P = r)
    {n dT dW : ℤ} (hQ : Q = n • P) (hcol : dT • P = Q + dW • P)
    (hnowrap : |dT - dW - n| < (r : ℤ)) :
    dT - dW = n := by
  have hz : ((dT - dW : ℤ) : ZMod r) = (n : ZMod r) :=
    tame_wild_collision_zmod hr hQ hcol
  have hdvd : (r : ℤ) ∣ (dT - dW - n) := by
    have hsub : ((dT - dW - n : ℤ) : ZMod r) = 0 := by
      rw [Int.cast_sub, hz, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (dT - dW - n) r).mp hsub
  rcases hdvd with ⟨k, hk⟩
  have hlt : |(r : ℤ) * k| < (r : ℤ) := by
    rw [← hk]
    exact hnowrap
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg r)] at hlt
  have hk0 : k = 0 := by
    by_contra hkne
    have habs1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
    have hrnonneg : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    have hmul : (r : ℤ) * 1 ≤ (r : ℤ) * |k| := mul_le_mul_of_nonneg_left habs1 hrnonneg
    linarith
  rw [hk0, mul_zero] at hk
  omega

/-- Unique bounded-interval `Nat` recovery: when `n ≤ W < r`, the canonical `ZMod r`
residue of `dT - dW` equals `n` identically. -/
theorem tame_wild_bounded_nat_recovery {P Q : G} {r W n : ℕ} (hr : addOrderOf P = r)
    (hnW : n ≤ W) (hWr : W < r) {dT dW : ℤ}
    (hQ : Q = n • P) (hcol : dT • P = Q + dW • P) :
    (((dT - dW : ℤ) : ZMod r).val) = n := by
  have hnr : n < r := lt_of_le_of_lt hnW hWr
  have : NeZero r := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le n) hnr)⟩
  have hQ' : Q = (n : ℤ) • P := by
    rw [hQ, natCast_zsmul]
  have hz : ((dT - dW : ℤ) : ZMod r) = (n : ZMod r) := by
    simpa using tame_wild_collision_zmod hr hQ' hcol
  rw [hz, ZMod.val_natCast_of_lt hnr]

/-- Shifted-interval `[a, a + W]` recovery: if `Q = n • P` with `a ≤ n ≤ a + W` and
`W < r`, shifting the target to `Q' = Q - a • P` yields exact integer recovery
`a + ((dT - dW : ℤ) : ZMod r).val = n`. -/
theorem tame_wild_shifted_interval_recovery {P Q : G} {r W : ℕ} (hr : addOrderOf P = r)
    (hWr : W < r) {a n dT dW : ℤ}
    (hQ : Q = n • P) (han : a ≤ n) (hnW : n ≤ a + (W : ℤ))
    (hcol : dT • P = (Q - a • P) + dW • P) :
    a + ((((dT - dW : ℤ) : ZMod r).val : ℤ)) = n := by
  let m : ℕ := (n - a).toNat
  have hm_eq : (m : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
  have hmW : m ≤ W := by omega
  have hQ' : Q - a • P = m • P := by
    rw [hQ, ← natCast_zsmul, hm_eq, sub_zsmul]
    abel
  have hval : (((dT - dW : ℤ) : ZMod r).val) = m :=
    tame_wild_bounded_nat_recovery hr hmW hWr hQ' hcol
  rw [hval, hm_eq]
  ring

/-- Trap-anchored tame kangaroo: if the tame kangaroo starts at `bT • P` and walks `sT`
while the wild kangaroo starts at `Q` and walks `sW` to collide at `(bT + sT) • P = Q + sW • P`,
then `((bT + sT - sW : ℤ) : ZMod r) = (n : ZMod r)`. -/
theorem tame_trap_collision_zmod {P Q : G} {r : ℕ} (hr : addOrderOf P = r)
    {n bT sT sW : ℤ} (hQ : Q = n • P) (hcol : (bT + sT) • P = Q + sW • P) :
    ((bT + sT - sW : ℤ) : ZMod r) = (n : ZMod r) :=
  tame_wild_collision_zmod hr hQ hcol

/-- Negation-map kangaroo extraction: if the tame walk lands on the negation of the wild
walk (`dT • P = -(Q + dW • P)`), then `((-(dT + dW) : ℤ) : ZMod r) = (n : ZMod r)`. -/
theorem negation_map_collision_zmod {P Q : G} {r : ℕ} (hr : addOrderOf P = r)
    {n dT dW : ℤ} (hQ : Q = n • P) (hcol : dT • P = -(Q + dW • P)) :
    ((-(dT + dW) : ℤ) : ZMod r) = (n : ZMod r) := by
  have h1 : (-(dT + dW)) • P = n • P := by
    rw [neg_zsmul, add_zsmul, hcol, hQ]
    abel
  exact (zsmul_eq_iff_zmod hr (-(dT + dW)) n).mp h1

/-- Same-herd degeneracy (tame-tame): a collision between two tame kangaroos
`d1 • P = d2 • P` yields only `((d1 - d2 : ℤ) : ZMod r) = 0`, independent of `Q`. -/
theorem tame_tame_collision_degenerate {P : G} {r : ℕ} (hr : addOrderOf P = r)
    {d1 d2 : ℤ} (hcol : d1 • P = d2 • P) :
    ((d1 - d2 : ℤ) : ZMod r) = 0 := by
  have h := (zsmul_eq_iff_zmod hr d1 d2).mp hcol
  push_cast
  exact sub_eq_zero.mpr h

/-- Same-herd degeneracy (wild-wild): a collision between two wild kangaroos
`Q + d1 • P = Q + d2 • P` cancels `Q` and yields only `((d1 - d2 : ℤ) : ZMod r) = 0`. -/
theorem wild_wild_collision_degenerate {P Q : G} {r : ℕ} (hr : addOrderOf P = r)
    {d1 d2 : ℤ} (hcol : Q + d1 • P = Q + d2 • P) :
    ((d1 - d2 : ℤ) : ZMod r) = 0 := by
  have h1 : d1 • P = d2 • P := add_left_cancel hcol
  exact tame_tame_collision_degenerate hr h1

end CollisionExtraction

section StepMeanOptimality

/-- Exact polynomial square-difference identity over `ℤ`. -/
theorem work_poly_sq_int_identity (W m : ℤ) :
    (W + 4 * m ^ 2) ^ 2 - 16 * m ^ 2 * W = (W - 4 * m ^ 2) ^ 2 := by
  ring

/-- Polynomial AM-GM lower bound over `ℤ`: `16 * m ^ 2 * W ≤ (W + 4 * m ^ 2) ^ 2`. -/
theorem work_poly_sq_int_ge (W m : ℤ) :
    16 * m ^ 2 * W ≤ (W + 4 * m ^ 2) ^ 2 := by
  have h : 0 ≤ (W - 4 * m ^ 2) ^ 2 := sq_nonneg (W - 4 * m ^ 2)
  linarith [work_poly_sq_int_identity W m]

/-- Sharp equality characterization over `ℤ`: `(W + 4 * m ^ 2) ^ 2 = 16 * m ^ 2 * W ↔ 4 * m ^ 2 = W`. -/
theorem work_poly_sq_int_eq_iff (W m : ℤ) :
    (W + 4 * m ^ 2) ^ 2 = 16 * m ^ 2 * W ↔ 4 * m ^ 2 = W := by
  constructor
  · intro h
    have hsq : (W - 4 * m ^ 2) ^ 2 = 0 := by
      linarith [work_poly_sq_int_identity W m]
    have h0 : W - 4 * m ^ 2 = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro h
    rw [← h]
    ring

/-- Polynomial AM-GM lower bound over `ℝ`: `16 * m ^ 2 * W ≤ (W + 4 * m ^ 2) ^ 2`. -/
theorem work_poly_sq_real_ge (W m : ℝ) :
    16 * m ^ 2 * W ≤ (W + 4 * m ^ 2) ^ 2 := by
  have h : (W + 4 * m ^ 2) ^ 2 - 16 * m ^ 2 * W = (W - 4 * m ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (W - 4 * m ^ 2)]

/-- Sharp polynomial equality characterization over `ℝ`. -/
theorem work_poly_sq_real_eq_iff (W m : ℝ) :
    (W + 4 * m ^ 2) ^ 2 = 16 * m ^ 2 * W ↔ 4 * m ^ 2 = W := by
  constructor
  · intro h
    have hsq : (W - 4 * m ^ 2) ^ 2 = 0 := by linarith [show (W + 4 * m ^ 2) ^ 2 - 16 * m ^ 2 * W = (W - 4 * m ^ 2) ^ 2 by ring]
    have h0 : W - 4 * m ^ 2 = 0 := sq_eq_zero_iff.mp hsq
    linarith
  · intro h
    rw [← h]
    ring

/-- Exact nonnegative excess identity for Pollard-kangaroo expected work `W / (2m) + 2m`:
for `W ≥ 0` and `m ≠ 0`, `W / (2m) + 2m - 2*sqrt(W) = (sqrt(W) - 2m)^2 / (2m)`. -/
theorem kangaroo_work_excess_identity {W m : ℝ} (hW : 0 ≤ W) (hm : m ≠ 0) :
    W / (2 * m) + 2 * m - 2 * Real.sqrt W = (Real.sqrt W - 2 * m) ^ 2 / (2 * m) := by
  have hsq : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW
  field_simp [hm]
  nlinarith [hsq]

/-- Sharp AM-GM step-mean optimality barrier over `ℝ`: for all `W > 0` and `m > 0`,
`W / (2 * m) + 2 * m ≥ 2 * Real.sqrt W`. -/
theorem kangaroo_work_amgm_ge {W m : ℝ} (hW : 0 < W) (hm : 0 < m) :
    2 * Real.sqrt W ≤ W / (2 * m) + 2 * m := by
  have hex := kangaroo_work_excess_identity (le_of_lt hW) (ne_of_gt hm)
  have hnn : 0 ≤ (Real.sqrt W - 2 * m) ^ 2 / (2 * m) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Exact equality characterization over `ℝ` in quadratic form:
`W / (2 * m) + 2 * m = 2 * Real.sqrt W ↔ 4 * m ^ 2 = W`. -/
theorem kangaroo_work_amgm_eq_iff {W m : ℝ} (hW : 0 < W) (hm : 0 < m) :
    W / (2 * m) + 2 * m = 2 * Real.sqrt W ↔ 4 * m ^ 2 = W := by
  have hex := kangaroo_work_excess_identity (le_of_lt hW) (ne_of_gt hm)
  have h2m : (2 * m : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hdiv : (Real.sqrt W - 2 * m) ^ 2 / (2 * m) = 0 := by linarith
    have hsq : (Real.sqrt W - 2 * m) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right h2m
    have hsub : Real.sqrt W - 2 * m = 0 := sq_eq_zero_iff.mp hsq
    have hEq : Real.sqrt W = 2 * m := by linarith
    have hWsq : Real.sqrt W ^ 2 = W := Real.sq_sqrt (le_of_lt hW)
    rw [hEq] at hWsq
    nlinarith
  · intro h
    have hEq : Real.sqrt W = 2 * m := by
      rw [← h]
      have h2mnn : 0 ≤ 2 * m := by positivity
      have h4 : 4 * m ^ 2 = (2 * m) ^ 2 := by ring
      rw [h4, Real.sqrt_sq h2mnn]
    have hdiv : (Real.sqrt W - 2 * m) ^ 2 / (2 * m) = 0 := by
      rw [hEq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div]
    linarith

/-- Exact equality characterization in step-mean form: `m = Real.sqrt W / 2`. -/
theorem kangaroo_work_amgm_eq_sqrt_iff {W m : ℝ} (hW : 0 < W) (hm : 0 < m) :
    W / (2 * m) + 2 * m = 2 * Real.sqrt W ↔ m = Real.sqrt W / 2 := by
  rw [kangaroo_work_amgm_eq_iff hW hm]
  constructor
  · intro h
    have h2mnn : 0 ≤ 2 * m := by positivity
    have hsqrt : Real.sqrt W = 2 * m := by
      rw [← h]
      have h4 : 4 * m ^ 2 = (2 * m) ^ 2 := by ring
      rw [h4, Real.sqrt_sq h2mnn]
    linarith
  · intro h
    have hWsq : Real.sqrt W ^ 2 = W := Real.sq_sqrt (le_of_lt hW)
    rw [h]
    nlinarith

/-- General scaling symmetry law: for `m = α * (Real.sqrt W / 2)` with `α > 0`,
`W / (2 * m) + 2 * m = (α + 1 / α) * Real.sqrt W`. -/
theorem kangaroo_work_scaled {W α : ℝ} (hW : 0 < W) (hα : 0 < α) :
    let m := α * (Real.sqrt W / 2)
    W / (2 * m) + 2 * m = (α + 1 / α) * Real.sqrt W := by
  intro m
  have hspos : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hsne : Real.sqrt W ≠ 0 := ne_of_gt hspos
  have hαne : α ≠ 0 := ne_of_gt hα
  have hWsq : Real.sqrt W ^ 2 = W := Real.sq_sqrt (le_of_lt hW)
  dsimp only [m]
  field_simp [hsne, hαne]
  nlinarith [hWsq]

/-- Optimal step-mean work: at `m* = Real.sqrt W / 2`, expected work equals `2 * Real.sqrt W`. -/
theorem kangaroo_work_at_opt {W : ℝ} (hW : 0 < W) :
    let m := Real.sqrt W / 2
    W / (2 * m) + 2 * m = 2 * Real.sqrt W := by
  have h := kangaroo_work_scaled hW (by norm_num : (0 : ℝ) < 1)
  dsimp only at h ⊢
  rw [one_mul] at h
  linarith

/-- Exact `+25%` suboptimality at half the optimal step mean (`m = m* / 2`):
`W / (2 * m) + 2 * m = (5 / 2) * Real.sqrt W`. -/
theorem kangaroo_work_subopt_half {W : ℝ} (hW : 0 < W) :
    let m := (Real.sqrt W / 2) / 2
    W / (2 * m) + 2 * m = (5 / 2 : ℝ) * Real.sqrt W := by
  have h := kangaroo_work_scaled hW (by norm_num : (0 : ℝ) < 1 / 2)
  dsimp only at h ⊢
  have hrew : (1 / 2 : ℝ) * (Real.sqrt W / 2) = Real.sqrt W / 2 / 2 := by ring
  rw [hrew] at h
  linarith

/-- Exact `+25%` suboptimality at double the optimal step mean (`m = 2 * m*`):
`W / (2 * m) + 2 * m = (5 / 2) * Real.sqrt W`. -/
theorem kangaroo_work_subopt_double {W : ℝ} (hW : 0 < W) :
    let m := 2 * (Real.sqrt W / 2)
    W / (2 * m) + 2 * m = (5 / 2 : ℝ) * Real.sqrt W := by
  have h := kangaroo_work_scaled hW (by norm_num : (0 : ℝ) < 2)
  dsimp only at h ⊢
  linarith

end StepMeanOptimality

end ECDLP.Kangaroo

import Mathlib.Tactic

/-!
# T-9840: The `j = 1728` Semaev 3rd Summation Polynomial `S_3^(1728)`

Self-contained Lean 4 formalization over an arbitrary field `K` (`[Field K]`) of the
`b = 0` (`j = 1728`) specialization of the 3rd Semaev summation polynomial on
`E_a : y^2 = x^3 + a * x`:
  `semaev3_1728 a x1 x2 x3 = (x1 - x2)^2 * x3^2 - 2*(x1 + x2)*(x1*x2 + a)*x3 + (x1*x2 - a)^2`.

Proves:
1. CM `iota`-automorphism sign-flip invariance `S_3^(1728)(a, -x1, -x2, -x3) = S_3^(1728)(a, x1, x2, x3)`;
2. Quartic scaling homogeneity `S_3^(1728)(u^4*a, u^2*x1, u^2*x2, u^2*x3) = u^8 * S_3^(1728)(a, x1, x2, x3)`
   and vanishing-set equivalence for `u != 0`;
3. 2-torsion translation characterization `S_3^(1728)(a, x1, x2, 0) = (x1 * x2 - a)^2` and
   `S_3^(1728)(a, x1, x2, 0) = 0 <-> x1 * x2 = a` (plus explicit `x2 = a / x1` root);
4. Elementary-symmetric normal form `(e2 - a)^2 - 4 * e1 * e3`, full `S_3` symmetry,
   diagonal doubling / 3-division polynomial collapse `-(3*x^4 + 6*a*x^2 - a^2)`, and
   exact affine chord-addition Vieta factorization.
-/

namespace ECDLP.Semaev1728

/-- Affine `j = 1728` curve predicate `y^2 = x^3 + a * x`. -/
def OnE1728 {K : Type*} [Field K] (a x y : K) : Prop :=
  y ^ 2 = x ^ 3 + a * x

/-- The 3rd Semaev summation polynomial specialized to `j = 1728` (`b = 0`). -/
def semaev3_1728 {K : Type*} [Field K] (a x1 x2 x3 : K) : K :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 + x2) * (x1 * x2 + a) * x3 + (x1 * x2 - a) ^ 2

/-- 1. CM `iota`-automorphism sign-flip invariance:
`S_3^(1728)(a, -x1, -x2, -x3) = S_3^(1728)(a, x1, x2, x3)`. -/
theorem semaev3_1728_sign_flip {K : Type*} [Field K] (a x1 x2 x3 : K) :
    semaev3_1728 a (-x1) (-x2) (-x3) = semaev3_1728 a x1 x2 x3 := by
  unfold semaev3_1728
  ring

/-- 2. Quartic scaling homogeneity (weight 8):
`S_3^(1728)(u^4 * a, u^2 * x1, u^2 * x2, u^2 * x3) = u^8 * S_3^(1728)(a, x1, x2, x3)`. -/
theorem semaev3_1728_quartic_scale {K : Type*} [Field K] (a u x1 x2 x3 : K) :
    semaev3_1728 (u ^ 4 * a) (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3) =
      u ^ 8 * semaev3_1728 a x1 x2 x3 := by
  unfold semaev3_1728
  ring

/-- Vanishing-set equivalence under nonzero quartic scaling `u != 0`. -/
theorem semaev3_1728_quartic_scale_zero_iff {K : Type*} [Field K]
    (a u x1 x2 x3 : K) (hu : u ≠ 0) :
    semaev3_1728 (u ^ 4 * a) (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3) = 0 ↔
      semaev3_1728 a x1 x2 x3 = 0 := by
  rw [semaev3_1728_quartic_scale]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hu8 | hs
    · exact absurd hu8 (pow_ne_zero 8 hu)
    · exact hs
  · intro hs
    rw [hs, mul_zero]

/-- 3a. 2-torsion translation formula at `x3 = 0`:
`S_3^(1728)(a, x1, x2, 0) = (x1 * x2 - a)^2`. -/
theorem semaev3_1728_zero {K : Type*} [Field K] (a x1 x2 : K) :
    semaev3_1728 a x1 x2 0 = (x1 * x2 - a) ^ 2 := by
  unfold semaev3_1728
  ring

/-- 3b. 2-torsion translation vanishing characterization:
`S_3^(1728)(a, x1, x2, 0) = 0 <-> x1 * x2 = a`. -/
theorem semaev3_1728_zero_iff {K : Type*} [Field K] (a x1 x2 : K) :
    semaev3_1728 a x1 x2 0 = 0 ↔ x1 * x2 = a := by
  rw [semaev3_1728_zero, sq_eq_zero_iff, sub_eq_zero]

/-- 2-torsion translation `(x1, y1) + (0, 0)` has `x`-coordinate `a / x1`, which is an exact root. -/
theorem semaev3_1728_two_torsion_shift {K : Type*} [Field K]
    (a x1 : K) (hx1 : x1 ≠ 0) :
    semaev3_1728 a x1 (a / x1) 0 = 0 := by
  rw [semaev3_1728_zero_iff]
  exact mul_div_cancel₀ a hx1

/-- 4. Elementary-symmetric normal form `(e2 - a)^2 - 4 * e1 * e3`. -/
theorem semaev3_1728_elem_sym {K : Type*} [Field K] (a x1 x2 x3 : K) :
    semaev3_1728 a x1 x2 x3 =
      (x1 * x2 + x2 * x3 + x3 * x1 - a) ^ 2 -
        4 * (x1 + x2 + x3) * (x1 * x2 * x3) := by
  unfold semaev3_1728
  ring

/-- 5a. Symmetry swapping `x1` and `x2`. -/
theorem semaev3_1728_swap12 {K : Type*} [Field K] (a x1 x2 x3 : K) :
    semaev3_1728 a x2 x1 x3 = semaev3_1728 a x1 x2 x3 := by
  unfold semaev3_1728
  ring

/-- 5b. Symmetry swapping `x2` and `x3`. -/
theorem semaev3_1728_swap23 {K : Type*} [Field K] (a x1 x2 x3 : K) :
    semaev3_1728 a x1 x3 x2 = semaev3_1728 a x1 x2 x3 := by
  unfold semaev3_1728
  ring

/-- 5c. Symmetry swapping `x1` and `x3`. -/
theorem semaev3_1728_swap13 {K : Type*} [Field K] (a x1 x2 x3 : K) :
    semaev3_1728 a x3 x2 x1 = semaev3_1728 a x1 x2 x3 := by
  unfold semaev3_1728
  ring

/-- 6. Diagonal doubling specialization `S_3^(1728)(a, x, x, x3)` and 3-division polynomial collapse. -/
theorem semaev3_1728_diag {K : Type*} [Field K] (a x x3 : K) :
    semaev3_1728 a x x x3 = -4 * x * (x ^ 2 + a) * x3 + (x ^ 2 - a) ^ 2 := by
  unfold semaev3_1728
  ring

/-- Full triple diagonal equals the negative 3-division polynomial `-(3*x^4 + 6*a*x^2 - a^2)`. -/
theorem semaev3_1728_triple_diag {K : Type*} [Field K] (a x : K) :
    semaev3_1728 a x x x = -(3 * x ^ 4 + 6 * a * x ^ 2 - a ^ 2) := by
  unfold semaev3_1728
  ring

/-- 7. Exact Vieta chord-addition factorization over `E_a : y^2 = x^3 + a * x` for `x1 != x2`. -/
theorem semaev3_1728_vieta_factor {K : Type*} [Field K]
    (a x1 y1 x2 y2 x3 : K)
    (h1 : OnE1728 a x1 y1) (h2 : OnE1728 a x2 y2) (hne : x1 ≠ x2) :
    semaev3_1728 a x1 x2 x3 =
      (x1 - x2) ^ 2 *
        (x3 - (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) *
        (x3 - (((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) := by
  unfold semaev3_1728
  unfold OnE1728 at h1 h2
  have hdiff : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsq : (x1 - x2) ^ 2 = (x2 - x1) ^ 2 := by ring
  set xp : K := ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
  set xm : K := ((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
  have hsum : (x1 - x2) ^ 2 * (xp + xm) = 2 * (x1 + x2) * (x1 * x2 + a) := by
    rw [hsq]
    dsimp only [xp, xm]
    field_simp [hdiff]
    have hstep : 2 * (y1 ^ 2 + y2 ^ 2) - 2 * (x1 + x2) * (x2 - x1) ^ 2 =
        2 * (x1 + x2) * (x1 * x2 + a) := by
      rw [h1, h2]
      ring
    linear_combination hstep
  have hprod : (x1 - x2) ^ 2 * (xp * xm) = (x1 * x2 - a) ^ 2 := by
    rw [hsq]
    dsimp only [xp, xm]
    field_simp [hdiff]
    have hstep : (y2 ^ 2 - y1 ^ 2) ^ 2 - 2 * (x1 + x2) * (x2 - x1) ^ 2 * (y1 ^ 2 + y2 ^ 2) +
        (x1 + x2) ^ 2 * (x2 - x1) ^ 4 = (x1 * x2 - a) ^ 2 * (x2 - x1) ^ 2 := by
      rw [h1, h2]
      ring
    linear_combination hstep
  linear_combination x3 * hsum - hprod

end ECDLP.Semaev1728

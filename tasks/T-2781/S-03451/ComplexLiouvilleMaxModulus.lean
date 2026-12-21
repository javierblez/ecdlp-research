import Mathlib

/-!
# Complex Analysis Crown Jewels: Liouville's Theorem (1847), Maximum Modulus Principle, & Cauchy's Integral Formula

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `complex_liouville_bounded_entire`: **Liouville's Theorem (1847)** — every bounded entire
   holomorphic function `f : ℂ → ℂ` is constant (`∀ z w, f z = f w`).
2. `maximum_modulus_principle_const`: **Maximum Modulus Principle** — if `f : ℂ → ℂ` is
   holomorphic on a connected open set `U` and `‖f‖` attains a global maximum on `U` at an
   interior point `c ∈ U`, then `f` is constant on `U`.
3. `cauchy_integral_formula_disk`: **Cauchy's Integral Formula** — for every `f : ℂ → ℂ`
   holomorphic on the closed disk `Metric.closedBall c R` (`0 < R`) and every interior point
   `w ∈ Metric.ball c R`,
   `(2 * Real.pi * Complex.I)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • f z) = f w`.
-/

namespace ComplexLiouvilleMaxModulus

open Complex Metric

/-- **Liouville's Theorem for Bounded Entire Functions (1847)**:
    Every bounded entire function `f : ℂ → ℂ` is constant. -/
theorem complex_liouville_bounded_entire (f : ℂ → ℂ)
    (hdiff : Differentiable ℂ f) (hbdd : Bornology.IsBounded (Set.range f)) :
    ∀ z w : ℂ, f z = f w :=
  fun z w => hdiff.apply_eq_apply_of_bounded hbdd z w

/-- **Maximum Modulus Principle**:
    If `U : Set ℂ` is open and preconnected, `f : ℂ → ℂ` is differentiable on `U`, and `‖f‖`
    achieves its maximum on `U` at `c ∈ U`, then `f` is constant on `U`. -/
theorem maximum_modulus_principle_const (U : Set ℂ) (hopen : IsOpen U) (hconn : IsPreconnected U)
    (f : ℂ → ℂ) (hdiff : DifferentiableOn ℂ f U) (c : ℂ) (hc : c ∈ U)
    (hmax : IsMaxOn (norm ∘ f) U c) :
    Set.EqOn f (fun _ => f c) U :=
  Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hopen hdiff hc hmax

/-- **Cauchy's Integral Formula on Disks (1831)**:
    For every `f : ℂ → ℂ` continuous on `closedBall c R` and differentiable on `ball c R`, and
    every `w ∈ ball c R`, `(2πi)⁻¹ • ∮_{|z-c|=R} (z - w)⁻¹ • f(z) dz = f(w)`. -/
theorem cauchy_integral_formula_disk (c w : ℂ) (R : ℝ)
    (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (Metric.ball c R)) (hw : w ∈ Metric.ball c R) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • f z) = f w := by
  rw [hf.circleIntegral_sub_inv_smul hw]
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact inv_smul_smul₀ hne (f w)

end ComplexLiouvilleMaxModulus

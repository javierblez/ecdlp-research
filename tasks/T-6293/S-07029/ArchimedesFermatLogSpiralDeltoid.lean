import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Five classical curve identities:
1. Archimedean spiral radius difference.
2. Fermat spiral squared-radius ratio.
3. Logarithmic spiral radius ratio.
4. Deltoid implicit equation on the standard parameterization.
5. Tractrix tangent length is constant.
-/

/-- An Archimedean spiral `r = a + b θ` changes radius by `b` times the angle change. -/
theorem archimedean_spiral_step (a b θ1 θ2 : ℝ) :
    (a + b * θ2) - (a + b * θ1) = b * (θ2 - θ1) := by
  ring

/-- On a Fermat spiral `r^2 = a^2 θ`, squared radii are proportional to the angles. -/
theorem fermat_spiral_ratio (a r1 r2 θ1 θ2 : ℝ)
    (h1 : r1 ^ 2 = a ^ 2 * θ1) (h2 : r2 ^ 2 = a ^ 2 * θ2) :
    r1 ^ 2 * θ2 = r2 ^ 2 * θ1 := by
  rw [h1, h2]
  ring

/-- A logarithmic spiral `r = c exp(b θ)` multiplies its radius by `exp(b φ)` after an angle `φ`. -/
theorem log_spiral_ratio (c b θ φ : ℝ) :
    c * Real.exp (b * (θ + φ)) = (c * Real.exp (b * θ)) * Real.exp (b * φ) := by
  rw [mul_add, Real.exp_add]
  ring

/-- The standard deltoid parameterization satisfies the implicit deltoid equation. -/
theorem deltoid_param (a t : ℝ) :
    let x := a * (2 * Real.cos t + Real.cos (2 * t))
    let y := a * (2 * Real.sin t - Real.sin (2 * t))
    (x ^ 2 + y ^ 2) ^ 2 + 18 * a ^ 2 * (x ^ 2 + y ^ 2) - 27 * a ^ 4 =
      8 * a * x * (x ^ 2 - 3 * y ^ 2) := by
  simp only [Real.cos_two_mul, Real.sin_two_mul]
  have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  ring_nf
  rw [show Real.sin t ^ 4 = (Real.sin t ^ 2) ^ 2 by ring, hs]
  ring

/-- On the tractrix `x = a (u - tanh u)`, `y = a / cosh u`, the tangent meets the axis at distance `a`. -/
theorem tractrix_tangent_length (a u : ℝ) (hs : Real.sinh u ≠ 0) :
    let x := a * (u - Real.tanh u)
    let y := a / Real.cosh u
    let m := (-1 : ℝ) / Real.sinh u
    let X := x - y / m
    (x - X) ^ 2 + y ^ 2 = a ^ 2 := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  dsimp
  have hdiff :
      a * (u - Real.tanh u) -
          (a * (u - Real.tanh u) - (a / Real.cosh u) / ((-1 : ℝ) / Real.sinh u)) =
        (a / Real.cosh u) / ((-1 : ℝ) / Real.sinh u) := by
    ring
  rw [hdiff]
  have hquot :
      (a / Real.cosh u) / ((-1 : ℝ) / Real.sinh u) =
        -(a * Real.sinh u / Real.cosh u) := by
    field_simp [hs, hc]
  rw [hquot]
  field_simp [hc]
  have h := Real.cosh_sq_sub_sinh_sq u
  nlinarith [h]

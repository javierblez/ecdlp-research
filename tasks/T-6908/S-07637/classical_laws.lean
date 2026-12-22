import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Classical identities named by the task: Snell refraction, a Bernoulli pressure drop,
Torricelli and Reynolds monotonicity, and Bragg doubling.
-/

/-- Snell refraction: the sine ratio is the inverse index ratio. -/
theorem snell_refraction (n1 n2 θ1 θ2 : ℝ)
    (hn1 : n1 ≠ 0) (hs2 : Real.sin θ2 ≠ 0)
    (h : n1 * Real.sin θ1 = n2 * Real.sin θ2) :
    Real.sin θ1 / Real.sin θ2 = n2 / n1 := by
  field_simp [hn1, hs2]
  linarith

/-- Bernoulli drop along a streamline with equal heads. -/
theorem bernoulli_drop (p1 p2 ρ g h1 h2 v1 v2 : ℝ)
    (h : p1 + ρ * g * h1 + ρ * v1 ^ 2 / 2 = p2 + ρ * g * h2 + ρ * v2 ^ 2 / 2) :
    p1 - p2 = ρ * g * (h2 - h1) + ρ * (v2 ^ 2 - v1 ^ 2) / 2 := by
  linarith

/-- Torricelli efflux speed is monotone in the driving height. -/
theorem torricelli_monotone (g h1 h2 : ℝ) (hg : 0 ≤ g) (hh : h1 ≤ h2) :
    Real.sqrt (2 * g * h1) ≤ Real.sqrt (2 * g * h2) := by
  apply Real.sqrt_le_sqrt
  nlinarith

/-- Reynolds number is monotone in speed when density, length, and viscosity are positive. -/
theorem reynolds_monotone (ρ L μ v1 v2 : ℝ)
    (hρ : 0 < ρ) (hL : 0 < L) (hμ : 0 < μ) (hv : v1 ≤ v2) :
    ρ * v1 * L / μ ≤ ρ * v2 * L / μ := by
  have hpos : 0 < ρ * L / μ := by positivity
  have : ρ * v1 * L / μ = (ρ * L / μ) * v1 := by ring
  have : ρ * v2 * L / μ = (ρ * L / μ) * v2 := by ring
  nlinarith

/-- The second-order Bragg path is twice the first-order path. -/
theorem bragg_doubling (d θ : ℝ) :
    2 * (2 * d * Real.sin θ) = 2 * d * Real.sin θ + 2 * d * Real.sin θ := by
  ring

/-- First-order and second-order Bragg conditions differ by the order factor. -/
theorem bragg_order_factor (n : ℤ) (lam d θ : ℝ)
    (h : (n : ℝ) * lam = 2 * d * Real.sin θ) :
    (2 * n : ℝ) * lam = 2 * (2 * d * Real.sin θ) := by
  have hn : (2 * n : ℝ) = 2 * (n : ℝ) := by norm_num
  rw [hn, mul_assoc, h]

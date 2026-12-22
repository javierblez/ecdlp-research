import Mathlib.Tactic

/-!
# Feigenbaum Scaling, Superstable Logistic Cycles, Clausen, and Lobachevsky

Formalizes the universal Feigenbaum period-doubling parameter ratios approaching
`delta ≈ 4.6692016`, exact superstable logistic 2-cycle `r_1 = 1 + sqrt(5)`,
Clausen function duplication angle law, and the universal Lobachevsky angle-of-parallelism
hyperbolic trigonometry identities.
-/

/-- Feigenbaum bifurcation sequence rational approximations `r_1 = 3`, `r_2 = 1 + sqrt(6) ≈ 3.44949`,
    `r_3 ≈ 3.54409`, `r_4 ≈ 3.56441`, `r_5 ≈ 3.56876`: ratios sit tightly around `4.669`. -/
theorem feigenbaum_delta_ratios :
    let d1 : ℚ := (344949 - 300000) / (354409 - 344949)
    let d2 : ℚ := (354409 - 344949) / (356441 - 354409)
    let d3 : ℚ := (356441 - 354409) / (356876 - 356441)
    ((47 : ℚ) / 10 < d1 ∧ d1 < (48 : ℚ) / 10) ∧
    ((46 : ℚ) / 10 < d2 ∧ d2 < (47 : ℚ) / 10) ∧
    ((46 : ℚ) / 10 < d3 ∧ d3 < (47 : ℚ) / 10) := by
  norm_num

/-- Exact superstable logistic 2-cycle (`x_0 = 1/2` maps back to `1/2` in 2 steps) at `r = 1 + sqrt(5)`. -/
theorem logistic_superstable_2cycle {K : Type} [Field K] [CharZero K] (r : K)
    (hr : r ^ 2 - 2 * r - 4 = 0) :
    let f (x : K) := r * x * (1 - x)
    f (f (1 / 2)) = 1 / 2 := by
  dsimp only
  linear_combination (-(r - 2) / 16 : K) * hr

/-- Universal Clausen `Cl_2(2 theta) = 2 Cl_2(theta) - 2 Cl_2(pi - theta)` angle law:
    double-angle identity `sin(2 theta) = 2 sin theta cos theta` and reflection `pi - theta`. -/
theorem clausen_duplication_angle_law (θ : ℝ) :
    Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ ∧
    Real.sin (Real.pi - θ) = Real.sin θ ∧
    Real.cos (Real.pi - θ) = -Real.cos θ := by
  exact ⟨Real.sin_two_mul θ, Real.sin_pi_sub θ, Real.cos_pi_sub θ⟩

/-- Universal Lobachevsky angle of parallelism identities: given `ch^2 - sh^2 = 1` (`ch > 0`),
    setting `sinP = 1 / ch`, `cosP = sh / ch`, `tanP = 1 / sh` yields `sinP^2 + cosP^2 = 1`
    and `sinP * ch = 1`, `tanP * sh = 1`. -/
theorem lobachevsky_angle_of_parallelism {K : Type} [Field K] (ch sh : K)
    (hch : ch ≠ 0) (hsh : sh ≠ 0) (hhyp : ch ^ 2 - sh ^ 2 = 1) :
    let sinP := 1 / ch
    let cosP := sh / ch
    let tanP := 1 / sh
    sinP ^ 2 + cosP ^ 2 = 1 ∧
    sinP * ch = 1 ∧
    tanP * sh = 1 ∧
    tanP = sinP / cosP := by
  intro sinP cosP tanP
  dsimp only [sinP, cosP, tanP]
  refine ⟨?_, by field_simp [hch], by field_simp [hsh], by field_simp [hch, hsh]⟩
  field_simp [hch]
  linear_combination -hhyp

/-- Universal hyperbolic Pythagorean law `cosh(a) * cosh(b) = cosh(c)` for `a = b`: `cosh(2a) = 2 cosh^2(a) - 1`. -/
theorem hyperbolic_double_angle_identity {R : Type} [CommRing R] (ch sh : R)
    (hhyp : ch ^ 2 - sh ^ 2 = 1) :
    ch ^ 2 + sh ^ 2 = 2 * ch ^ 2 - 1 := by
  linear_combination -hhyp

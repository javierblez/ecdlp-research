import Mathlib.Tactic

/-!
# Adams-Bashforth, Romberg, Gauss-Legendre 2-pt, Von Neumann Stability, and RTS

Five numerical-analysis, PDE-stability, and optimal-smoothing theorems:
1. 2-step Adams-Bashforth integrates linear ODEs y' = a + b*t exactly.
2. Romberg extrapolation combines trapezoidal rules T(h) and T(h/2) to yield Simpson's rule.
3. 2-point Gauss-Legendre quadrature integrates every cubic polynomial on [-1, 1] exactly.
4. Von Neumann stability of explicit FTCS heat scheme: |1 - 2*r*(1 - c)| <= 1 for 0 <= r <= 1/2.
5. RTS smoother convex variance contraction P_s <= P_f.
-/

namespace J0AdamsRombergGaussLegendreRTS

/-- 2-step Adams-Bashforth y_{n+1} - y_n = (h/2)*(3*f_n - f_{n-1}) is exact for linear f(t)=a+b*t. -/
theorem adams_bashforth_2_exact_linear {K : Type*} [Field K] [CharZero K] (a b t h : K) :
    let f (s : K) := a + b * s
    (h / 2) * (3 * f t - f (t - h)) = a * h + b * h * (t + h / 2) := by
  dsimp only
  ring

/-- Romberg step (4 * T(h/2) - T(h)) / 3 recovers Simpson's 1/3 rule exactly. -/
theorem romberg_equals_simpson {K : Type*} [Field K] [CharZero K] (f0 f1 f2 h : K) :
    let T_h := h * (f0 + f2)
    let T_h2 := (h / 2) * (f0 + 2 * f1 + f2)
    (4 * T_h2 - T_h) / 3 = (h / 3) * (f0 + 4 * f1 + f2) := by
  dsimp only
  ring

/-- 2-point Gauss-Legendre quadrature at +-1/sqrt(3) integrates every cubic on [-1, 1] exactly. -/
theorem gauss_legendre_2pt_exact_cubic {K : Type*} [Field K] [CharZero K]
    (a b c d r : K) (hr : r ^ 2 = 1 / 3) :
    let p (x : K) := a + b * x + c * x ^ 2 + d * x ^ 3
    p (-r) + p r = 2 * a + 2 * c / 3 := by
  dsimp only
  linear_combination 2 * c * hr

/-- Von Neumann stability of 1D explicit heat equation FTCS: |1 - 2*r*(1-c)| <= 1 for 0 <= r <= 1/2. -/
theorem von_neumann_ftcs_stable {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r c : K) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    |1 - 2 * r * (1 - c)| ≤ 1 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1c : 1 - c ≤ 2 := by linarith
    have hprod : 2 * r * (1 - c) ≤ 2 * (1 / 2) * 2 := by nlinarith
    linarith
  · have h1c : 0 ≤ 1 - c := by linarith
    have hnn : 0 ≤ 2 * r * (1 - c) := by positivity
    linarith

/-- Rauch-Tung-Striebel (RTS) smoother variance formula keeps smoothed variance <= filtered variance. -/
theorem rts_smoother_variance_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (Pf PsNext Ppred G : K)
    (hdrop : PsNext ≤ Ppred) :
    Pf + G ^ 2 * (PsNext - Ppred) ≤ Pf := by
  have h1 : PsNext - Ppred ≤ 0 := sub_nonpos.mpr hdrop
  have h2 : G ^ 2 * (PsNext - Ppred) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg G) h1
  linarith

end J0AdamsRombergGaussLegendreRTS

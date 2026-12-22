import Mathlib.Tactic

/-!
# Adams-Bashforth 2, Verlet/Leapfrog, Lax-Wendroff, FTCS, and RTS Smoother

Five numerical-analysis, symplectic-integration, and PDE-stability theorems:
1. 2-step Adams-Bashforth exactness on linear ODEs.
2. Velocity Verlet linear-oscillator step matrix is symplectic (det = 1).
3. Lax-Wendroff amplification magnitude squared <= 1 for CFL |nu| <= 1.
4. FTCS explicit heat scheme von Neumann stability for 0 <= r <= 1/2.
5. RTS smoother variance contraction P_s <= P_f.
-/

namespace AdamsVerletLaxWendroffRTS

/-- 2-step Adams-Bashforth integrates linear RHS f(t) = a + b*t exactly. -/
theorem adams_bashforth_linear {K : Type*} [Field K] [CharZero K] (a b t h : K) :
    (h / 2) * (3 * (a + b * t) - (a + b * (t - h))) = a * h + b * h * (t + h / 2) := by
  ring

/-- Velocity Verlet linear-oscillator step matrix preserves phase-space area (det = 1). -/
theorem velocity_verlet_det_one {K : Type*} [Field K] [CharZero K] (h : K) :
    Matrix.det (!![1 - h ^ 2 / 2, h; -h + h ^ 3 / 4, 1 - h ^ 2 / 2] : Matrix (Fin 2) (Fin 2) K) = 1 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Lax-Wendroff amplification squared |G|^2 = 1 - nu^2*(1 - nu^2)*(1 - c)^2 <= 1 for |nu| <= 1. -/
theorem lax_wendroff_stable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (nu c : K) (hnu : nu ^ 2 ≤ 1) :
    1 - nu ^ 2 * (1 - nu ^ 2) * (1 - c) ^ 2 ≤ 1 := by
  have h1 : 0 ≤ nu ^ 2 := sq_nonneg nu
  have h2 : 0 ≤ 1 - nu ^ 2 := sub_nonneg.mpr hnu
  have h3 : 0 ≤ (1 - c) ^ 2 := sq_nonneg (1 - c)
  have hnn : 0 ≤ nu ^ 2 * (1 - nu ^ 2) * (1 - c) ^ 2 := by positivity
  linarith

/-- FTCS heat scheme von Neumann stability |1 - 2*r*(1 - c)| <= 1 for 0 <= r <= 1/2. -/
theorem ftcs_von_neumann_stable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r c : K) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) :
    |1 - 2 * r * (1 - c)| ≤ 1 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1c : 1 - c ≤ 2 := by linarith
    nlinarith
  · have hnn : 0 ≤ 2 * r * (1 - c) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- RTS smoother never increases filtered variance when P_sNext <= P_pred. -/
theorem rts_variance_contraction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Pf PsNext Ppred G : K) (hdrop : PsNext ≤ Ppred) :
    Pf + G ^ 2 * (PsNext - Ppred) ≤ Pf := by
  have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg G) (sub_nonpos.mpr hdrop)
  linarith

end AdamsVerletLaxWendroffRTS

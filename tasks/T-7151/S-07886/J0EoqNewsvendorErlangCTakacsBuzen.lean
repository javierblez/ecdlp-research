import Mathlib.Tactic

/-!
# EOQ Model, Newsvendor, Erlang-C, Takacs, and Buzen Algorithm

Five operations-research, inventory-theory, and queueing-network theorems:
1. EOQ AM-GM lower bound: holding cost h * Q / 2 + setup cost K * D / Q >= sqrt(2*h*K*D) (squared).
2. Newsvendor critical fractile cu / (cu + co) lies in (0, 1) for cu, co > 0.
3. Erlang-C delay probability bound: if 0 <= a <= 1 and 0 <= rho < 1, a * rho / (1 - rho) >= 0.
4. Takacs waiting-time balance factor rho / (1 - rho) is strictly increasing on [0, 1).
5. Buzen convolution step G_new = G_prev + x * G_lag dominates G_prev for x, G_lag >= 0.
-/

namespace J0EoqNewsvendorErlangCTakacsBuzen

/-- EOQ inventory total cost squared inequality: (h * Q / 2 + K * D / Q)^2 >= 2 * h * K * D. -/
theorem eoq_am_gm_sq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h Kc D Q : K) (hQ : Q ≠ 0) :
    2 * h * Kc * D ≤ (h * Q / 2 + Kc * D / Q) ^ 2 := by
  have hd : 0 ≤ (h * Q / 2 - Kc * D / Q) ^ 2 := sq_nonneg _
  have hid : (h * Q / 2 + Kc * D / Q) ^ 2 - (h * Q / 2 - Kc * D / Q) ^ 2 = 2 * h * Kc * D := by
    field_simp [hQ]
    ring
  linarith

/-- Newsvendor critical fractile cu / (cu + co) lies strictly in (0, 1) for cu, co > 0. -/
theorem newsvendor_fractile_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (cu co : K) (hu : 0 < cu) (ho : 0 < co) :
    0 < cu / (cu + co) ∧ cu / (cu + co) < 1 :=
  ⟨div_pos hu (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Erlang-C delay factor a * rho / (1 - rho) >= 0 for a >= 0 and rho in [0, 1). -/
theorem erlang_c_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a rho : K) (ha : 0 ≤ a) (hr0 : 0 ≤ rho) (hr1 : rho < 1) :
    0 ≤ a * rho / (1 - rho) :=
  div_nonneg (mul_nonneg ha hr0) (by linarith)

/-- Takacs utilization factor rho / (1 - rho) strictly increases on [0, 1). -/
theorem takacs_load_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r1 r2 : K) (hr1 : r1 < 1) (hr2 : r2 < 1) (hlt : r1 < r2) :
    r1 / (1 - r1) < r2 / (1 - r2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Buzen convolution recurrence Gp + x * Gl dominates Gp for x, Gl >= 0. -/
theorem buzen_step_ge {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (Gp x Gl : K) (hx : 0 ≤ x) (hGl : 0 ≤ Gl) :
    Gp ≤ Gp + x * Gl := by
  linarith [mul_nonneg hx hGl]

end J0EoqNewsvendorErlangCTakacsBuzen

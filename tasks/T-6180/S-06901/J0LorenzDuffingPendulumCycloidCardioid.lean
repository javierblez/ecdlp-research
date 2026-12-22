import Mathlib.Tactic

/-!
# Lorenz System, Duffing Potential, Pendulum Energy, Cycloid, and Cardioid

Five dynamical-systems and classical-geometry theorems:
1. Lorenz attractor constant divergence div(F) = -(sigma + 1 + beta) < 0 (volume contraction).
2. Duffing double-well potential V(x) = x^4/4 - x^2/2 achieves global min -1/4 at x = +-1.
3. Simple pendulum mechanical energy conservation along small-angle rotation.
4. Cycloid parametric arch height 0 <= a*(1 - cos t) <= 2*a.
5. Cardioid polar radius r = a*(1 + cos t) lies in [0, 2*a] and peaks at 2*a.
-/

namespace J0LorenzDuffingPendulumCycloidCardioid

/-- Lorenz vector field has constant negative divergence -(sig + 1 + beta) (dissipative flow). -/
theorem lorenz_volume_contraction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sig beta : K) (hs : 0 < sig) (hb : 0 < beta) :
    -sig + (-1) + (-beta) < 0 ∧ -sig + (-1) + (-beta) = -(sig + 1 + beta) := by
  exact ⟨by linarith, by ring⟩

/-- Duffing double-well potential V(x) = x^4/4 - x^2/2 attains global minimum -1/4 at x = +-1. -/
theorem duffing_double_well_min {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) :
    let V (u : K) := u ^ 4 / 4 - u ^ 2 / 2
    V x - (-1 / 4) = (x ^ 2 - 1) ^ 2 / 4 ∧ (-1 / 4) ≤ V x ∧ V 1 = -1 / 4 ∧ V (-1) = -1 / 4 := by
  dsimp only
  have hid : x ^ 4 / 4 - x ^ 2 / 2 - (-1 / 4) = (x ^ 2 - 1) ^ 2 / 4 := by ring
  refine ⟨hid, ?_, by ring, by ring⟩
  have hnn : 0 ≤ (x ^ 2 - 1) ^ 2 / 4 := by positivity
  linarith

/-- Small-angle pendulum energy w^2/2 + g*theta^2/2 is invariant under phase rotation. -/
theorem pendulum_small_angle_energy {K : Type*} [Field K] [CharZero K]
    (om th thd : K) (hom : om ≠ 0) :
    let E (q qd : K) := qd ^ 2 / 2 + om ^ 2 * q ^ 2 / 2
    E (thd / om) (-om * th) = E th thd := by
  dsimp only
  field_simp [hom]
  ring

/-- Cycloid arch height y = a*(1 - c) lies in [0, 2*a] for a >= 0 and -1 <= c <= 1. -/
theorem cycloid_height_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c : K) (ha : 0 ≤ a) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    0 ≤ a * (1 - c) ∧ a * (1 - c) ≤ 2 * a := by
  exact ⟨mul_nonneg ha (by linarith), by nlinarith⟩

/-- Cardioid polar radius r = a*(1 + c) satisfies 0 <= r <= 2*a with cusp r = 0 at c = -1. -/
theorem cardioid_radius_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c : K) (ha : 0 ≤ a) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    0 ≤ a * (1 + c) ∧ a * (1 + c) ≤ 2 * a ∧ a * (1 + (-1)) = 0 := by
  exact ⟨mul_nonneg ha (by linarith), by nlinarith, by ring⟩

end J0LorenzDuffingPendulumCycloidCardioid

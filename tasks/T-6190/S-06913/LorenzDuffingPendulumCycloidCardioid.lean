import Mathlib.Tactic

/-!
# Lorenz Contraction, Duffing Well, Pendulum Energy, Cycloid, and Cardioid

Five dynamical-systems and classical-geometry theorems:
1. Lorenz vector-field negative constant divergence.
2. Duffing double-well potential global minimum -1/4 at x = +-1.
3. Small-angle pendulum phase-rotation energy invariance.
4. Cycloid arch height bounds [0, 2*a].
5. Cardioid polar radius bounds [0, 2*a] and cusp at 0.
-/

namespace LorenzDuffingPendulumCycloidCardioid

/-- Lorenz flow contracts phase-space volume at constant rate -(sig + 1 + beta). -/
theorem lorenz_divergence_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sig beta : K) (hs : 0 < sig) (hb : 0 < beta) :
    -sig + (-1) + (-beta) < 0 ∧ -sig + (-1) + (-beta) = -(sig + 1 + beta) :=
  ⟨by linarith, by ring⟩

/-- Duffing double-well potential attains global minimum -1/4 at +-1. -/
theorem duffing_well_global_min {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) :
    x ^ 4 / 4 - x ^ 2 / 2 - (-1 / 4) = (x ^ 2 - 1) ^ 2 / 4 ∧
    (-1 / 4) ≤ x ^ 4 / 4 - x ^ 2 / 2 ∧
    (1 : K) ^ 4 / 4 - 1 ^ 2 / 2 = -1 / 4 := by
  refine ⟨by ring, ?_, by ring⟩
  have hnn : 0 ≤ (x ^ 2 - 1) ^ 2 / 4 := by positivity
  linarith [show x ^ 4 / 4 - x ^ 2 / 2 - (-1 / 4) = (x ^ 2 - 1) ^ 2 / 4 by ring]

/-- Small-angle pendulum Hamiltonian invariance under quarter-period rotation. -/
theorem pendulum_energy_invariance {K : Type*} [Field K] [CharZero K]
    (om th thd : K) (hom : om ≠ 0) :
    (-om * th) ^ 2 / 2 + om ^ 2 * (thd / om) ^ 2 / 2 = thd ^ 2 / 2 + om ^ 2 * th ^ 2 / 2 := by
  field_simp [hom]
  ring

/-- Cycloid height a*(1 - c) lies in [0, 2*a] for a >= 0 and -1 <= c <= 1. -/
theorem cycloid_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c : K) (ha : 0 ≤ a) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    0 ≤ a * (1 - c) ∧ a * (1 - c) ≤ 2 * a :=
  ⟨mul_nonneg ha (by linarith), by nlinarith⟩

/-- Cardioid radius a*(1 + c) lies in [0, 2*a] and vanishes at c = -1. -/
theorem cardioid_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a c : K) (ha : 0 ≤ a) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    0 ≤ a * (1 + c) ∧ a * (1 + c) ≤ 2 * a ∧ a * (1 + (-1)) = 0 :=
  ⟨mul_nonneg ha (by linarith), by nlinarith, by ring⟩

end LorenzDuffingPendulumCycloidCardioid

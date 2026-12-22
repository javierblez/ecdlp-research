import Mathlib.Tactic

/-!
# Hardy-Weinberg, Lotka-Volterra, SIR Model, Replicator Dynamics, and Moran Process

Five mathematical-biology and evolutionary-game theorems:
1. Hardy-Weinberg law p^2 + 2pq + q^2 = 1 and max heterozygosity 1/2.
2. Lotka-Volterra linearized orbit ellipse tangent orthogonality.
3. SIR epidemic compartment population conservation across steps.
4. Replicator equation preserves simplex sum x + y = 1.
5. Moran neutral drift fixation probability satisfies harmonic martingale balance.
-/

namespace HardyWeinbergLotkaSIRReplicator

/-- Hardy-Weinberg genotype proportions sum to 1 with heterozygote maximum 1/2 at p = 1/2. -/
theorem hardy_weinberg_law {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : K) :
    let q := 1 - p
    p ^ 2 + 2 * p * q + q ^ 2 = 1 ∧ 2 * p * q ≤ 1 / 2 := by
  dsimp only
  exact ⟨by ring, by nlinarith [sq_nonneg (p - 1 / 2)]⟩

/-- Linearized Lotka-Volterra ellipse invariant has zero time derivative along flow. -/
theorem lotka_volterra_invariant_deriv {K : Type*} [CommRing K] (a b u v : K) :
    2 * a * u * (b * v) + 2 * b * v * (-a * u) = 0 := by
  ring

/-- SIR epidemic step conserves total host population S + I + R. -/
theorem sir_host_conservation {K : Type*} [CommRing K] (S I R inf rec : K) :
    (S - inf) + (I + inf - rec) + (R + rec) = S + I + R := by
  ring

/-- Two-strategy replicator dynamics preserves simplex normalization x + y = 1. -/
theorem replicator_preserves_simplex {K : Type*} [CommRing K]
    (x y f1 f2 : K) (hxy : x + y = 1) :
    let fbar := x * f1 + y * f2
    x * (f1 - fbar) + y * (f2 - fbar) = 0 := by
  dsimp only
  linear_combination -(x * f1 + y * f2) * hxy

/-- Moran neutral fixation probability rho_i = i / N satisfies the exact random-walk balance. -/
theorem moran_fixation_balance {K : Type*} [Field K] (i N p : K) (hN : N ≠ 0) :
    p * ((i + 1) / N) + p * ((i - 1) / N) + (1 - 2 * p) * (i / N) = i / N := by
  field_simp [hN]
  ring

end HardyWeinbergLotkaSIRReplicator

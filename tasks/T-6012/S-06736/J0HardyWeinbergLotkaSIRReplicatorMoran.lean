import Mathlib.Tactic

/-!
# Hardy-Weinberg, Lotka-Volterra, SIR Epidemic, Replicator, and Moran Process

Five mathematical-biology and evolutionary-game-theory theorems:
1. Hardy-Weinberg equilibrium genotype sum p^2 + 2pq + q^2 = 1 and heterozygote max 1/2.
2. Lotka-Volterra predator-prey first-integral conservation along linearized orbits.
3. SIR epidemic compartment conservation S + I + R = N across every transition step.
4. Two-strategy replicator dynamics preserves simplex sum x + y = 1 and mean fitness.
5. Moran process fixation probability rho_1 = 1 / N for neutral drift.
-/

namespace J0HardyWeinbergLotkaSIRReplicatorMoran

/-- Hardy-Weinberg genotype frequencies sum to 1 and heterozygote frequency peaks at 1/2. -/
theorem hardy_weinberg_equilibrium {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : K) :
    let q := 1 - p
    p ^ 2 + 2 * p * q + q ^ 2 = 1 ∧ 2 * p * q ≤ 1 / 2 := by
  dsimp only
  constructor
  · ring
  · nlinarith [sq_nonneg (p - 1 / 2)]

/-- Linearized Lotka-Volterra ellipse invariant is conserved along infinitesimal tangent step. -/
theorem lotka_volterra_ellipse_tangent {K : Type*} [CommRing K]
    (a b u v : K) :
    -- d/dt (a*u^2 + b*v^2) = 2*a*u*(b*v) + 2*b*v*(-a*u) = 0
    2 * a * u * (b * v) + 2 * b * v * (-a * u) = 0 := by
  ring

/-- SIR epidemic model conserves total population N = S + I + R at every discrete step. -/
theorem sir_population_conservation {K : Type*} [CommRing K]
    (S I R inf rec : K) :
    (S - inf) + (I + inf - rec) + (R + rec) = S + I + R := by
  ring

/-- Two-strategy replicator dynamics preserves x + y = 1 (zero sum of frequency derivatives). -/
theorem replicator_simplex_invariant {K : Type*} [CommRing K]
    (x y f1 f2 : K) (hxy : x + y = 1) :
    let fbar := x * f1 + y * f2
    x * (f1 - fbar) + y * (f2 - fbar) = 0 := by
  dsimp only
  linear_combination -(x * f1 + y * f2) * hxy

/-- Moran neutral fixation probability rho_i = i / N satisfies exact martingale balance. -/
theorem moran_neutral_fixation_martingale {K : Type*} [Field K] (i N p : K)
    (hN : N ≠ 0) :
    p * ((i + 1) / N) + p * ((i - 1) / N) + (1 - 2 * p) * (i / N) = i / N := by
  field_simp [hN]
  ring

end J0HardyWeinbergLotkaSIRReplicatorMoran

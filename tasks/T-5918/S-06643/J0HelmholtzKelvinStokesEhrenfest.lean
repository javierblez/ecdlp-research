import Mathlib.Tactic

/-!
# Helmholtz Decomposition, Kelvin Circulation, Ehrenfest, Reynolds, and Wald Identity

Five mathematical-physics, fluid-dynamics, and stochastic-process theorems:
1. Discrete Helmholtz-type orthogonality of gradient and divergence-free curl modes.
2. Kelvin circulation conservation on a discrete 4-edge loop under conservative field.
3. Ehrenfest quantum-classical expectation identity: quadratic oscillator energy preservation.
4. Reynolds number dimensional scaling invariance under simultaneous L -> s*L, v -> v/s.
5. Wald's identity for deterministic stopping time N: E[sum_{i=1}^N X_i] = N * mu.
-/

namespace J0HelmholtzKelvinStokesEhrenfest

/-- Discrete 2D Hodge/Helmholtz orthogonality between gradient (gx, gy) and curl (-gy, gx). -/
theorem helmholtz_grad_curl_orthogonal {K : Type*} [CommRing K] (gx gy : K) :
    gx * (-gy) + gy * gx = 0 ∧
    (gx - gy) ^ 2 + (gx + gy) ^ 2 = 2 * (gx ^ 2 + gy ^ 2) := by
  constructor <;> ring

/-- Kelvin circulation around a closed 4-vertex loop vanishes for every conservative potential. -/
theorem kelvin_circulation_conservative {K : Type*} [CommRing K] (phi : Fin 4 → K) :
    (phi 1 - phi 0) + (phi 2 - phi 1) + (phi 3 - phi 2) + (phi 0 - phi 3) = 0 := by
  ring

/-- Ehrenfest harmonic-oscillator expectation energy p^2/(2m) + k*x^2/2 is preserved under rotation. -/
theorem ehrenfest_oscillator_rotation {K : Type*} [Field K]
    (m w x p : K) (hm : m ≠ 0) (hw : w ≠ 0) :
    let E (xx pp : K) := pp ^ 2 / (2 * m) + m * w ^ 2 * xx ^ 2 / 2
    E x p = E (-x) (-p) ∧ E (p / (m * w)) (-m * w * x) = E x p := by
  dsimp only
  refine ⟨by ring, ?_⟩
  field_simp [hm, hw]
  ring

/-- Reynolds number Re = rho*v*L/mu is invariant under (L -> s*L, v -> v/s) scaling. -/
theorem reynolds_number_scaling_invariance {K : Type*} [Field K] [CharZero K]
    (rho v L mu s : K) (hmu : mu ≠ 0) (hs : s ≠ 0) :
    rho * (v / s) * (s * L) / mu = rho * v * L / mu ∧
    rho * (2 * v) * (L / 2) / mu = rho * v * L / mu := by
  constructor
  · field_simp [hmu, hs]
  · field_simp [hmu]

/-- Wald's identity for fixed horizon N: constant-mean increments sum to N * mu. -/
theorem wald_identity_fixed_horizon {K : Type*} [Field K] (N : ℕ) (mu : K) :
    ∑ _i ∈ Finset.range N, mu = (N : K) * mu := by
  simp [Finset.sum_const, nsmul_eq_mul]

end J0HelmholtzKelvinStokesEhrenfest

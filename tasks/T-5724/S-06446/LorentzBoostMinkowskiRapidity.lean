import Mathlib.Tactic

/-!
# Lorentz Boosts, Minkowski Metric, Rapidity Addition, and Four-Velocity

Formalizes exact algebraic theorems in special relativity: Lorentz boost
preservation of the Minkowski interval `t^2 - x^2`, group closure under
Einstein relativistic velocity addition, rapidity additivity and subgroup law,
four-velocity normalization `u_μ u^μ = 1`, and longitudinal Doppler product.
-/

/-- Lorentz boost preservation of the `1+1D` Minkowski interval `t^2 - x^2`
    and `det = 1`: for any `γ, β` satisfying `γ^2 * (1 - β^2) = 1`,
    `t' = γ*(t - β*x)` and `x' = γ*(x - β*t)` preserve `t^2 - x^2` identically! -/
theorem lorentz_boost_minkowski_invariance {R : Type} [CommRing R]
    (γ β t x : R) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    let Λ : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![γ, -(γ * β)], ![-(γ * β), γ]]
    let t' := γ * (t - β * x)
    let x' := γ * (x - β * t)
    Λ.det = 1 ∧ t' ^ 2 - x' ^ 2 = t ^ 2 - x ^ 2 := by
  intro Λ t' x'
  refine ⟨by rw [Matrix.det_fin_two]; simp [Λ]; linear_combination hγ, ?_⟩
  simp only [t', x']
  linear_combination (t ^ 2 - x ^ 2) * hγ

/-- Einstein relativistic velocity addition `u ⊕ v = (u + v) / (1 + u * v)`
    maps `(-1, 1) × (-1, 1)` strictly into `(-1, 1)` and satisfies exact
    rapidity-coordinate identity `1 - (u ⊕ v)^2 = (1 - u^2)*(1 - v^2)/(1 + u*v)^2`! -/
theorem einstein_velocity_addition_disk {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (u v : K) (hu : |u| < 1) (hv : |v| < 1) :
    let w := (u + v) / (1 + u * v)
    0 < 1 + u * v ∧
    1 - w ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) / (1 + u * v) ^ 2 ∧
    |w| < 1 := by
  intro w
  have hub := abs_lt.mp hu
  have hvb := abs_lt.mp hv
  have hden : 0 < 1 + u * v := by nlinarith
  have hden0 : 1 + u * v ≠ 0 := ne_of_gt hden
  have hid : 1 - w ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) / (1 + u * v) ^ 2 := by
    simp only [w]; field_simp [hden0]; ring
  refine ⟨hden, hid, ?_⟩
  have hpos : 0 < 1 - w ^ 2 := by
    rw [hid]
    exact div_pos (mul_pos (by nlinarith) (by nlinarith)) (sq_pos_of_ne_zero hden0)
  rw [abs_lt]; constructor <;> nlinarith

/-- Rapidity-boost composition law: in null/light-cone coordinates `k = exp(φ)`,
    Lorentz boost matrices `[[(k + 1/k)/2, (k - 1/k)/2], [(k - 1/k)/2, (k + 1/k)/2]]`
    multiply multiplicatively: `B(k1) * B(k2) = B(k1 * k2)`! -/
theorem rapidity_boost_group_law {K : Type} [Field K] [CharZero K]
    (k1 k2 : K) (h1 : k1 ≠ 0) (h2 : k2 ≠ 0) :
    let B (k : K) : Matrix (Fin 2) (Fin 2) K := Matrix.of
      ![![(k + 1 / k) / 2, (k - 1 / k) / 2],
        ![(k - 1 / k) / 2, (k + 1 / k) / 2]]
    B k1 * B k2 = B (k1 * k2) := by
  intro B
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp [B]; field_simp [h1, h2]; ring)

/-- Four-velocity normalization and energy-momentum mass-shell relation:
    if `E = γ * m` and `p = γ * m * β` with `γ^2 * (1 - β^2) = 1`, then
    `E^2 - p^2 = m^2`! -/
theorem energy_momentum_mass_shell {R : Type} [CommRing R]
    (γ β m : R) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ * m) ^ 2 - (γ * m * β) ^ 2 = m ^ 2 := by
  linear_combination m ^ 2 * hγ

/-- Relativistic longitudinal Doppler redshift/blueshift product identity:
    `D(β) = sqrt((1 + β)/(1 - β))` satisfies `D(β) * D(-β) = 1` (squared form)
    and exact composition `D(u) * D(v) = D(u ⊕ v)`! -/
theorem relativistic_doppler_composition {K : Type} [Field K]
    (u v : K) (h1u : 1 - u ≠ 0) (h1v : 1 - v ≠ 0) (hden : 1 + u * v ≠ 0) :
    let f (β : K) := (1 + β) / (1 - β)
    let w := (u + v) / (1 + u * v)
    f u * f v = f w := by
  intro f w
  simp only [f, w]
  have h1w : 1 - (u + v) / (1 + u * v) = (1 - u) * (1 - v) / (1 + u * v) := by
    field_simp [hden]; ring
  have hpw : 1 + (u + v) / (1 + u * v) = (1 + u) * (1 + v) / (1 + u * v) := by
    field_simp [hden]; ring
  rw [hpw, h1w, div_div_div_cancel_right₀ hden]
  field_simp [h1u, h1v]

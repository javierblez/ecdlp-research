import Mathlib.Tactic

/-!
# Roche Limit, Lagrange Points L1/L4/L5, Titius-Bode, and Airy Disk

Formalizes exact algebraic identities in celestial mechanics and diffraction
optics: the rigid-body Roche limit density ratio, collinear L1 force balance,
equilateral L4/L5 center-of-mass distance, Titius-Bode geometric recurrence,
and Airy-disk Rayleigh angular resolution scaling.
-/

/-- Rigid-body Roche limit tidal-balance equation:
    tidal pull `2 * G * M * m * r / d^3` equals self-gravity `G * m_sat * m / r^2`;
    substituting `M = c * ρM * R^3`, `m_sat = c * ρm * r^3` yields exact
    cubed distance law `d^3 = 2 * (ρM / ρm) * R^3`! -/
theorem roche_limit_density_ratio {K : Type} [Field K] [CharZero K]
    (G c ρM ρm R r d : K)
    (hG : G ≠ 0) (hc : c ≠ 0) (hρm : ρm ≠ 0) (hr : r ≠ 0) (hd : d ≠ 0)
    (htidal : 2 * G * (c * ρM * R ^ 3) * r / d ^ 3 = G * (c * ρm * r ^ 3) / r ^ 2) :
    d ^ 3 = 2 * (ρM / ρm) * R ^ 3 := by
  field_simp [hG, hc, hρm, hr, hd] at htidal ⊢
  linear_combination -htidal

/-- Equilateral Trojan Lagrange points `L_4` and `L_5` geometry:
    placing primary at `(-μ * R, 0)`, secondary at `((1 - μ) * R, 0)`, and
    `L_4` at `((1/2 - μ) * R, s * R)` with `s^2 = 3 / 4` yields exact distance `R`
    to both bodies AND exact center-of-mass balance! -/
theorem lagrange_l4_l5_equilateral {K : Type} [Field K] [CharZero K]
    (μ R s : K) (hs : s ^ 2 = 3 / 4) :
    let x1 := -(μ * R)
    let x2 := (1 - μ) * R
    let xl := (1 / 2 - μ) * R
    let yl := s * R
    (xl - x1) ^ 2 + yl ^ 2 = R ^ 2 ∧
    (xl - x2) ^ 2 + yl ^ 2 = R ^ 2 ∧
    (1 - μ) * x1 + μ * x2 = 0 := by
  intro x1 x2 xl yl
  refine ⟨?_, ?_, by simp only [x1, x2]; ring⟩
  · simp only [xl, x1, yl]; linear_combination R ^ 2 * hs
  · simp only [xl, x2, yl]; linear_combination R ^ 2 * hs

/-- Collinear Lagrange point `L_1` Hill-sphere leading-order approximation:
    balancing `μ * M / (R - r)^2` against tidal `3 * M * r / R^3` yields
    exact cubic Hill radius `r^3 = (μ / 3) * R^3`! -/
theorem lagrange_hill_sphere_radius {K : Type} [Field K] [CharZero K]
    (M μ R r : K) (hM : M ≠ 0) (hR : R ≠ 0)
    (hbal : 3 * M * r / R ^ 3 = M * μ / r ^ 2) (hr : r ≠ 0) :
    r ^ 3 = μ / 3 * R ^ 3 := by
  field_simp [hM, hR, hr] at hbal
  linear_combination (1 / 3 : K) * hbal

/-- Titius-Bode empirical planetary-distance law `a(n) = 0.4 + 0.3 * 2^n`
    satisfies the exact shift recurrence `a(n + 1) = 2 * a(n) - 0.4`! -/
theorem titius_bode_recurrence (n : ℕ) :
    let a (k : ℕ) : ℚ := 2 / 5 + 3 / 10 * (2 : ℚ) ^ k
    a (n + 1) = 2 * a n - 2 / 5 ∧ a 0 = 7 / 10 ∧ a 1 = 1 ∧ a 2 = 8 / 5 := by
  intro a
  refine ⟨by simp only [a, pow_succ]; ring, by norm_num [a], by norm_num [a], by norm_num [a]⟩

/-- Airy-disk Rayleigh criterion angular resolution scaling:
    doubling aperture diameter `D` halves minimum resolvable angle `θ = 1.22 * λ / D`,
    and quadruples light-gathering area `π * (D / 2)^2`! -/
theorem airy_disk_rayleigh_scaling {K : Type} [Field K] [CharZero K]
    (lam D : K) (hD : D ≠ 0) :
    (122 / 100 : K) * lam / (2 * D) = ((122 / 100 : K) * lam / D) / 2 ∧
    (2 * D) ^ 2 = 4 * D ^ 2 := by
  exact ⟨by field_simp [hD], by ring⟩

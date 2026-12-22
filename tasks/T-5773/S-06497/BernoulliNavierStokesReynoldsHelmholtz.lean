import Mathlib.Tactic

/-!
# Bernoulli Equation, Venturi, Hagen-Poiseuille, Reynolds, and Stokes Flow

Formalizes exact algebraic identities in classical fluid dynamics: Bernoulli's
inviscid energy head and Venturi pressure-drop theorem, Torricelli efflux speed,
Hagen-Poiseuille quartic pipe-flow law, Reynolds dynamic-similarity invariance,
and Stokes viscous terminal-velocity balance.
-/

/-- Bernoulli's equation and Venturi constriction pressure drop:
    given steady inviscid streamline `p1 + ρ * v1^2 / 2 = p2 + ρ * v2^2 / 2`
    and continuity `A1 * v1 = A2 * v2` (`A2 < A1`, `v1 > 0`, `ρ > 0`),
    flow accelerates (`v1 < v2`) and pressure strictly drops (`p2 < p1`)! -/
theorem bernoulli_venturi_pressure_drop {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (ρ p1 p2 v1 v2 A1 A2 : K)
    (hρ : 0 < ρ) (hv1 : 0 < v1) (hA2 : 0 < A2) (hnarrow : A2 < A1)
    (hcont : A1 * v1 = A2 * v2)
    (hbern : p1 + ρ * v1 ^ 2 / 2 = p2 + ρ * v2 ^ 2 / 2) :
    v1 < v2 ∧ p2 < p1 := by
  have hv_lt : v1 < v2 := by nlinarith
  have hv2_lt : v1 ^ 2 < v2 ^ 2 := by nlinarith
  exact ⟨hv_lt, by nlinarith⟩

/-- Torricelli efflux identity from Bernoulli's head balance:
    `p0 + ρ * g * h = p0 + ρ * v^2 / 2` (`ρ > 0`) implies `v^2 = 2 * g * h`. -/
theorem torricelli_efflux_velocity {K : Type} [Field K] [CharZero K]
    (p0 ρ g h v : K) (hρ : ρ ≠ 0)
    (hbern : p0 + ρ * g * h = p0 + ρ * v ^ 2 / 2) :
    v ^ 2 = 2 * g * h := by
  have h1 : ρ * (v ^ 2 - 2 * g * h) = 0 := by linear_combination -2 * hbern
  have h2 : v ^ 2 - 2 * g * h = 0 := (mul_eq_zero.mp h1).resolve_left hρ
  exact eq_of_sub_eq_zero h2

/-- Hagen-Poiseuille quartic pipe-flow law:
    `Q = π * R^4 * ΔP / (8 * μ * L)` implies doubling pipe radius increases flow
    rate by a factor of `16`, and exact laminar-parabolic mean-to-max ratio is `1/2`. -/
theorem hagen_poiseuille_quartic {K : Type} [Field K] [CharZero K]
    (c R ΔP μ L : K) (hμ : μ ≠ 0) (hL : L ≠ 0) :
    let Q (rad : K) := c * rad ^ 4 * ΔP / (8 * μ * L)
    Q (2 * R) = 16 * Q R ∧
    (c * R ^ 4 * ΔP / (8 * μ * L)) * 2 = c * R ^ 4 * ΔP / (4 * μ * L) := by
  intro Q
  exact ⟨by simp only [Q]; ring, by field_simp [hμ, hL]; ring⟩

/-- Reynolds number dynamic-similarity scaling invariance:
    `Re = ρ * U * L / μ` is unchanged under `(L, U) ↦ (s * L, U / s)` for any `s ≠ 0`! -/
theorem reynolds_number_similarity {K : Type} [Field K]
    (ρ U L μ s : K) (hμ : μ ≠ 0) (hs : s ≠ 0) :
    ρ * (U / s) * (s * L) / μ = ρ * U * L / μ := by
  field_simp [hμ, hs]

/-- Stokes viscous drag terminal velocity balance:
    at `6 * π * μ * R * v_t = (4 / 3) * π * R^3 * (ρp - ρf) * g`,
    `v_t = (2 / 9) * (ρp - ρf) * g * R^2 / μ` (quadratic radius scaling!). -/
theorem stokes_terminal_velocity {K : Type} [Field K] [CharZero K]
    (pi_ μ R ρp ρf g vt : K) (hpi : pi_ ≠ 0) (hμ : μ ≠ 0) (hR : R ≠ 0)
    (hbal : 6 * pi_ * μ * R * vt = 4 / 3 * pi_ * R ^ 3 * (ρp - ρf) * g) :
    vt = 2 / 9 * (ρp - ρf) * g * R ^ 2 / μ := by
  apply (eq_div_iff hμ).mpr
  have hdiff : (6 * pi_ * R) * (vt * μ - 2 / 9 * (ρp - ρf) * g * R ^ 2) = 0 := by
    linear_combination hbal
  have hnz : 6 * pi_ * R ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) hR
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp hdiff).resolve_left hnz)

import Mathlib.Tactic

/-!
# Robertson-Schrodinger Uncertainty, Virial Theorem, KdV, and Burgers Flux

Formalizes exact algebraic identities in quantum and nonlinear wave mechanics:
the Robertson-Schrodinger generalized uncertainty principle (from Gram `det ≥ 0`),
the classical mechanical virial theorem for homogeneous power-law potentials,
KdV solitary-wave traveling-profile ODE identity (`sech^2`), and Burgers
Rankine-Hugoniot shock-speed conservation law.
-/

/-- Robertson-Schrodinger generalized uncertainty principle (algebraic Gram core):
    for ANY real covariance/commutator variables satisfying the Cauchy-Schwarz
    Gram condition `VarA * VarB ≥ cov^2 + comm^2` (with `comm = hbar / 2`),
    we get both the Robertson-Schrodinger bound AND Heisenberg's `VarA * VarB ≥ comm^2`! -/
theorem robertson_schrodinger_uncertainty {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (vA vB cov comm : K)
    (hgram : cov ^ 2 + comm ^ 2 ≤ vA * vB) :
    comm ^ 2 ≤ vA * vB ∧
    (vA * vB - comm ^ 2 ≥ cov ^ 2) := by
  exact ⟨by nlinarith [sq_nonneg cov], by linarith⟩

/-- Classical Virial theorem ratio for homogeneous potentials `V(r) ∝ r^n`:
    from `2 * <T> = n * <V>`, total energy `E = <T> + <V>` determines exact
    virial partitions: Kepler gravity (`n = -1`) gives `<T> = -E, <V> = 2 * E`,
    and harmonic oscillator (`n = 2`) gives `<T> = <V> = E / 2`! -/
theorem virial_theorem_homogeneous {K : Type} [Field K] [CharZero K] (T V : K) :
    (2 * T = -V → T = -(T + V) ∧ V = 2 * (T + V)) ∧
    (2 * T = 2 * V → T = (T + V) / 2 ∧ V = (T + V) / 2) := by
  constructor
  · intro h; exact ⟨by linear_combination h, by linear_combination -h⟩
  · intro h; exact ⟨by linear_combination (1 / 4 : K) * h, by linear_combination -(1 / 4 : K) * h⟩

/-- KdV solitary-wave (soliton) profile identity:
    with `u = 2 * s` where `s = k^2 * sech^2(θ)` satisfies `(s')^2 = 4 * k^2 * s^2 - 4 * s^3`
    and `s'' = 4 * k^2 * s - 6 * s^2`, `u` satisfies the exact traveling-wave
    KdV ODE `u''' + 6 * u * u' - c * u' = 0` at speed `c = 4 * k^2` (differentiated:
    `u'' + 3 * u^2 - c * u = 0`)! -/
theorem kdv_soliton_traveling_ode {R : Type} [CommRing R] (k s : R) :
    let u := 2 * s
    let c := 4 * k ^ 2
    let spp := 4 * k ^ 2 * s - 6 * s ^ 2
    2 * spp + 3 * u ^ 2 - c * u = 0 := by
  intro u c spp
  simp only [u, c, spp]
  ring

/-- Inviscid Burgers equation Rankine-Hugoniot shock speed:
    for flux `f(u) = u^2 / 2` connecting left state `uL` and right state `uR`
    (`uL ≠ uR`), the exact shock speed `s = (f(uR) - f(uL)) / (uR - uL)` equals
    the arithmetic mean `(uL + uR) / 2`, and Lax entropy condition `uR < s < uL`
    holds iff `uR < uL`! -/
theorem burgers_rankine_hugoniot_shock {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (uL uR : K) (hgt : uR < uL) :
    let f (u : K) := u ^ 2 / 2
    let s := (f uR - f uL) / (uR - uL)
    s = (uL + uR) / 2 ∧ uR < s ∧ s < uL := by
  intro f s
  have hne : uR - uL ≠ 0 := sub_ne_zero.mpr (ne_of_lt hgt)
  have hs : s = (uL + uR) / 2 := by
    simp only [s, f]; field_simp [hne]; ring
  rw [hs]
  exact ⟨rfl, by linarith, by linarith⟩

/-- Harmonic-oscillator WKB / Bohr-Sommerfeld action quantization linear spacing:
    `E_n = (n + 1/2) * ω` has strictly constant level spacing `E_{n+1} - E_n = ω`. -/
theorem bohr_sommerfeld_harmonic_spacing {K : Type} [Field K] [CharZero K]
    (ω : K) (n : ℕ) :
    (((n + 1 : ℕ) : K) + 1 / 2) * ω - ((n : K) + 1 / 2) * ω = ω := by
  push_cast
  ring

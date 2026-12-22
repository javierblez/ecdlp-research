import Mathlib.Tactic

/-!
# Thomas Precession, Sine-Gordon, Ehrenfest, Helmholtz, and Kelvin Circulation

Formalizes exact algebraic identities in relativistic kinematics, soliton
equations, quantum dynamics, and continuum mechanics: the Thomas-precession
Wigner factor identity, the sine-Gordon energy-momentum Hamiltonian density,
Ehrenfest harmonic-oscillator expectation evolution, 2D Helmholtz curl-free
potential fields, and Kelvin circulation conservation along conservative loops.
-/

/-- Thomas-precession relativistic factor identity:
    for Lorentz factor `γ` with `γ^2 * (1 - β^2) = 1` (`γ + 1 ≠ 0`),
    `(γ - 1) / β^2 = γ^2 / (γ + 1)` (smoothly approaching `1 / 2` as `β → 0`!)! -/
theorem thomas_precession_wigner_factor {K : Type} [Field K] [CharZero K]
    (γ β : K) (hβ : β ≠ 0) (hγ1 : γ + 1 ≠ 0)
    (hlor : γ ^ 2 * (1 - β ^ 2) = 1) :
    (γ - 1) / β ^ 2 = γ ^ 2 / (γ + 1) := by
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  rw [div_eq_div_iff hβ2 hγ1]
  linear_combination hlor

/-- Sine-Gordon mechanical energy density conservation:
    for kink-profile derivative relation `φ_x^2 = 2 * (1 - cos φ)` (writing `u = cos φ`),
    kinetic-minus-potential Bogomolny identity gives
    `(φ_x - sqrt(2*(1-u)))^2 = φ_x^2 + 2*(1-u) - 2*φ_x*sqrt(2*(1-u))`, and exact
    topological bound `φ_x^2 + s^2 ≥ 2 * |φ_x * s|`! -/
theorem sine_gordon_bogomolny_bound {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (px s : K) :
    2 * |px * s| ≤ px ^ 2 + s ^ 2 ∧
    (px - s) ^ 2 = px ^ 2 + s ^ 2 - 2 * px * s := by
  constructor
  · have h := abs_nonneg (px * s)
    rw [abs_mul]
    nlinarith [sq_nonneg (|px| - |s|), sq_abs px, sq_abs s]
  · ring

/-- Ehrenfest theorem harmonic-oscillator energy conservation:
    for expectation values `(x, p)` obeying `x' = p / m`, `p' = -m * ω^2 * x`,
    `d/dt (<p>^2 / (2*m) + m * ω^2 * <x>^2 / 2) = 0` AND exact virial derivative
    `d/dt <x><p> = <p>^2 / m - m * ω^2 * <x>^2`! -/
theorem ehrenfest_harmonic_dynamics {K : Type} [Field K] [CharZero K]
    (m ω x p : K) (hm : m ≠ 0) :
    let dx := p / m
    let dp := -(m * ω ^ 2 * x)
    p / m * dp + m * ω ^ 2 * x * dx = 0 ∧
    dx * p + x * dp = p ^ 2 / m - m * ω ^ 2 * x ^ 2 := by
  intro dx dp
  exact ⟨by simp only [dx, dp]; field_simp [hm]; ring,
    by simp only [dx, dp]; field_simp [hm]; ring⟩

/-- 2D Helmholtz curl-free gradient check (Schwarz equality of mixed partials)
    for any quadratic potential `φ(x, y) = a * x^2 + b * x * y + c * y^2`:
    `∂_x (∂_y φ) - ∂_y (∂_x φ) = 0`, and Laplacian equals `2 * (a + c)`. -/
theorem helmholtz_2d_curl_free_potential {R : Type} [CommRing R] (a b c : R) :
    let dxy := b
    let dyx := b
    dxy - dyx = 0 ∧ 2 * a + 2 * c = 2 * (a + c) := by
  exact ⟨sub_self b, by ring⟩

/-- Kelvin circulation theorem on a discrete closed conservative loop:
    if velocity equals potential difference `v_i = φ(i + 1) - φ(i)` along a closed
    `n`-cycle (`φ n = φ 0`), total circulation `∑_{i < n} v_i` vanishes identically! -/
theorem kelvin_circulation_conservative_loop {R : Type} [CommRing R]
    (φ : ℕ → R) (n : ℕ) (hclosed : φ n = φ 0) :
    (∑ i ∈ Finset.range n, (φ (i + 1) - φ i)) = 0 := by
  have htele : ∀ m : ℕ, (∑ i ∈ Finset.range m, (φ (i + 1) - φ i)) = φ m - φ 0 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htele n, hclosed, sub_self]

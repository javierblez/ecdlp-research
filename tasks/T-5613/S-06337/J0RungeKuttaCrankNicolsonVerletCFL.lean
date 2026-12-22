import Mathlib.Tactic

/-!
# Crank-Nicolson, Runge-Kutta, Lax-Wendroff CFL, Stormer-Verlet, and Romberg

Formalizes exact stability and symplecticity theorems in numerical differential
equations: unconditional A-stability and Pade accuracy of Crank-Nicolson, RK2
stability on `[-2, 0]`, the Lax-Wendroff von Neumann CFL condition `|ν| ≤ 1`,
exact symplectic area preservation and shadow Hamiltonian conservation of
Stormer-Verlet, and fourth-order Richardson/Romberg extrapolation.
-/

/-- Crank-Nicolson unconditional A-stability and second-order Pade accuracy:
    `R(z) = (1 + z/2) / (1 - z/2)` satisfies `|R(x)| ≤ 1` for EVERY `x ≤ 0`,
    and `R(z) - (1 + z + z^2 / 2) = z^3 / (4 * (1 - z/2))`. -/
theorem crank_nicolson_a_stability {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) (hx : x ≤ 0) :
    let R := (1 + x / 2) / (1 - x / 2)
    |R| ≤ 1 ∧
    R - (1 + x + x ^ 2 / 2) = x ^ 3 / (4 * (1 - x / 2)) := by
  intro R
  have hden : 0 < 1 - x / 2 := by linarith
  have hden0 : 1 - x / 2 ≠ 0 := ne_of_gt hden
  refine ⟨?_, ?_⟩
  · simp only [R]
    rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
    constructor <;> linarith
  · simp only [R]
    have h2x : 2 - x ≠ 0 := by linarith
    field_simp [hden0, h2x]
    ring

/-- Explicit RK2 (Heun / midpoint) stability polynomial `R2(x) = 1 + x + x^2 / 2`:
    satisfies `|R2(x)| ≤ 1` for every `x ∈ [-2, 0]` (sharp stability interval). -/
theorem runge_kutta_rk2_stability {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x : K) (hx0 : -2 ≤ x) (hx1 : x ≤ 0) :
    |1 + x + x ^ 2 / 2| ≤ 1 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (x + 1)]
  · nlinarith

/-- Lax-Wendroff von Neumann stability under the CFL condition `|ν| ≤ 1`:
    for `s = sin^2(θ/2) ∈ [0, 1]`, the squared amplification factor
    `G2 = 1 - 4 * ν^2 * (1 - ν^2) * s^2` satisfies `0 ≤ G2 ≤ 1` whenever `ν^2 ≤ 1`! -/
theorem lax_wendroff_von_neumann_cfl {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (ν s : K)
    (hcfl : ν ^ 2 ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let G2 := 1 - 4 * ν ^ 2 * (1 - ν ^ 2) * s ^ 2
    0 ≤ G2 ∧ G2 ≤ 1 := by
  intro G2
  have hν2 : 0 ≤ ν ^ 2 := sq_nonneg ν
  have h1ν : 0 ≤ 1 - ν ^ 2 := sub_nonneg.mpr hcfl
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hs2_le : s ^ 2 ≤ 1 := by nlinarith
  have hmax : 4 * ν ^ 2 * (1 - ν ^ 2) ≤ 1 := by nlinarith [sq_nonneg (2 * ν ^ 2 - 1)]
  refine ⟨?_, ?_⟩
  · simp only [G2]; nlinarith
  · simp only [G2]; nlinarith [mul_nonneg (mul_nonneg hν2 h1ν) hs2_nn]

/-- Stormer-Verlet / leapfrog symplectic integrator for the harmonic oscillator
    with step `h`: one step `(q, p) ↦ (q', p')` has Jacobian matrix `M` with
    `det(M) = 1` (exact symplecticity) and preserves the exact modified shadow
    Hamiltonian `H_mod(q, p) = p^2 + (1 - h^2 / 4) * q^2`! -/
theorem stormer_verlet_symplectic_shadow {K : Type} [Field K] [CharZero K]
    (h q p : K) :
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.of
      ![![1 - h ^ 2 / 2, h], ![-h + h ^ 3 / 4, 1 - h ^ 2 / 2]]
    let q' := (1 - h ^ 2 / 2) * q + h * p
    let p' := (-h + h ^ 3 / 4) * q + (1 - h ^ 2 / 2) * p
    M.det = 1 ∧
    p' ^ 2 + (1 - h ^ 2 / 4) * q' ^ 2 = p ^ 2 + (1 - h ^ 2 / 4) * q ^ 2 := by
  intro M q' p'
  refine ⟨by rw [Matrix.det_fin_two]; simp [M]; ring, ?_⟩
  simp only [q', p']
  ring

/-- Richardson / Romberg extrapolation cancels the `O(h^2)` error term:
    for `A(h) = I + c * h^2 + d * h^4`, `(4 * A(h/2) - A(h)) / 3 = I - d * h^4 / 4`. -/
theorem richardson_romberg_extrapolation {K : Type} [Field K] [CharZero K]
    (I c d h : K) :
    let A (step : K) := I + c * step ^ 2 + d * step ^ 4
    (4 * A (h / 2) - A h) / 3 = I - d * h ^ 4 / 4 := by
  intro A
  simp only [A]
  ring

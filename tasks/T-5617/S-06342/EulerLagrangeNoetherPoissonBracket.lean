import Mathlib.Tactic

/-!
# Euler-Lagrange, Noether Conservation, Poisson Bracket, and Gauss-Legendre

Formalizes exact algebraic theorems in analytical mechanics and quadrature:
canonical 2D Poisson bracket antisymmetry, Leibniz rule, and canonical relation;
Noether's angular-momentum conservation for central forces; Euler-Lagrange energy
conservation for the harmonic oscillator; Legendre Lagrangian-Hamiltonian duality;
and exact degree-3 2-point Gauss-Legendre quadrature over any field with `t^2 = 1/3`.
-/

/-- Canonical `2D` Poisson bracket `{f, g} = fq * gp - fp * gq`:
    antisymmetry `{f, g} = -{g, f}`, `{f, f} = 0`, canonical relation `{q, p} = 1`,
    and exact Leibniz product rule `{f, g * h} = g * {f, h} + h * {f, g}`. -/
theorem poisson_bracket_canonical_leibniz {R : Type} [CommRing R]
    (fq fp gq gp g h hq hp : R) :
    let pb (aq ap bq bp : R) := aq * bp - ap * bq
    pb fq fp gq gp = -pb gq gp fq fp ∧
    pb fq fp fq fp = 0 ∧
    pb 1 0 0 1 = 1 ∧
    pb fq fp (g * hq + h * gq) (g * hp + h * gp) = g * pb fq fp hq hp + h * pb fq fp gq gp := by
  intro pb
  exact ⟨by simp only [pb]; ring, by simp only [pb]; ring,
    by simp only [pb]; ring, by simp only [pb]; ring⟩

/-- Noether's theorem for a 2D central force `q'' = f * q`:
    the time derivative of angular momentum `L = q1 * p2 - q2 * p1` along
    `q1' = p1, q2' = p2, p1' = f * q1, p2' = f * q2` vanishes identically! -/
theorem noether_central_force_angular_momentum {R : Type} [CommRing R]
    (q1 q2 p1 p2 f : R) :
    (p1 * p2 + q1 * (f * q2)) - (p2 * p1 + q2 * (f * q1)) = 0 := by
  ring

/-- Euler-Lagrange energy conservation for the 1D harmonic oscillator
    `q' = p / m`, `p' = -k * q` (`m ≠ 0`):
    `d/dt (p^2 / (2 * m) + k * q^2 / 2) = 0` identically! -/
theorem euler_lagrange_harmonic_energy {K : Type} [Field K] [CharZero K]
    (m k q p : K) (hm : m ≠ 0) :
    (p / m) * (-k * q) + k * q * (p / m) = 0 := by
  ring

/-- Legendre transform duality between Lagrangian `L = m * v^2 / 2 - V` and
    Hamiltonian `H = p^2 / (2 * m) + V` (`m > 0`):
    exact Young's inequality `p * v - L ≤ H` with exact deficit
    `(m / 2) * (v - p / m)^2`, attaining equality at canonical momentum `p = m * v`! -/
theorem legendre_transform_lagrangian_hamiltonian {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m v p V : K) (hm : 0 < m) :
    let L := m * v ^ 2 / 2 - V
    let H := p ^ 2 / (2 * m) + V
    H - (p * v - L) = (m / 2) * (v - p / m) ^ 2 ∧
    p * v - L ≤ H ∧
    (m * v) * v - L = (m * v) ^ 2 / (2 * m) + V := by
  intro L H
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hid : H - (p * v - L) = (m / 2) * (v - p / m) ^ 2 := by
    simp only [H, L]; field_simp [hm0]; ring
  refine ⟨hid, by linarith [mul_nonneg (show 0 ≤ m / 2 by linarith) (sq_nonneg (v - p / m))], ?_⟩
  simp only [L]; field_simp [hm0]; ring

/-- Exact 2-point Gauss-Legendre quadrature on `[-1, 1]`:
    for ANY node `t` satisfying `t^2 = 1 / 3` (i.e. `t = 1 / sqrt(3)`),
    evaluating `P(t) + P(-t)` integrates EVERY cubic polynomial
    `P(x) = a0 + a1*x + a2*x^2 + a3*x^3` over `[-1, 1]` EXACTLY
    (`= 2 * a0 + (2 / 3) * a2`)! -/
theorem gauss_legendre_2point_exact {K : Type} [Field K] [CharZero K]
    (a0 a1 a2 a3 t : K) (ht : t ^ 2 = 1 / 3) :
    let P (x : K) := a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3
    P t + P (-t) = 2 * a0 + 2 / 3 * a2 := by
  intro P
  simp only [P]
  have hcalc : (a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) +
      (a0 + a1 * (-t) + a2 * (-t) ^ 2 + a3 * (-t) ^ 3) = 2 * a0 + 2 * a2 * t ^ 2 := by
    ring
  rw [hcalc, ht]
  ring

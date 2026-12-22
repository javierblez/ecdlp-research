import Mathlib.Tactic

/-!
# Goursat Triangle, Morera Additivity, Jensen-Blaschke, Jackson, and Bernstein-Markov

Formalizes the exact scaling cancellation in Goursat's triangle subdivision proof,
Morera's interior-edge cancellation on a 2x2 grid, Blaschke factor unimodularity
for Jensen's formula, the exact Bernstein/Jackson quadratic error constant `1/(4n)`,
and sharp Bernstein-Markov inequalities for the degree-2 Chebyshev polynomial.
-/

/-- Goursat triangle subdivision cancellation: after `k` quadrisections, the number
    of subtriangles is `4^k`, each perimeter is `L / 2^k`, and the quadratic error
    bound `4^k * eps * (L / 2^k)^2` equals `eps * L^2` identically for all `k`. -/
theorem goursat_subdivision_scaling {K : Type} [Field K] [CharZero K] (eps L : K) (k : ℕ) :
    (4 : K) ^ k * (eps * (L / (2 : K) ^ k) ^ 2) = eps * L ^ 2 := by
  have h2 : (2 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h4 : (4 : K) ^ k = ((2 : K) ^ k) ^ 2 := by
    rw [show (4 : K) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [h4]
  field_simp [h2]

/-- Morera rectangle additivity: oriented boundary integrals over the four subrectangles
    of a `2x2` grid cancel all four interior edges identically. -/
theorem morera_grid_interior_cancellation {R : Type} [CommRing R]
    (b1 b2 r1 r2 t1 t2 l1 l2 mH1 mH2 mV1 mV2 : R) :
    let I11 := b1 + mV1 - mH1 - l1
    let I12 := b2 + r1 - mH2 - mV1
    let I21 := mH1 + mV2 - t1 - l2
    let I22 := mH2 + r2 - t2 - mV2
    I11 + I12 + I21 + I22 = (b1 + b2) + (r1 + r2) - (t1 + t2) - (l1 + l2) := by
  intro I11 I12 I21 I22
  simp only [I11, I12, I21, I22]
  ring

/-- Jensen formula / Blaschke factor unimodularity: when `z * z' = 1` (representing
    `z' = bar(z)` on the unit circle `|z| = 1`), the squared modulus identity
    `(z - a) * (z' - a') = (1 - a' * z) * (1 - a * z')` holds identically over any
    commutative ring. -/
theorem jensen_blaschke_unit_circle {R : Type} [CommRing R] (z z' a a' : R)
    (hz : z * z' = 1) :
    (z - a) * (z' - a') = (1 - a' * z) * (1 - a * z') := by
  linear_combination (1 - a * a') * hz

/-- Jackson / Bernstein quadratic approximation error (Popoviciu-Voronovskaja constant):
    for `x in [0, 1]`, `B_n(t^2)(x) - x^2 = x * (1 - x) / n <= 1 / (4 * n)` with equality
    at `x = 1/2`. -/
theorem jackson_bernstein_quadratic_bound {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x n : K) (hn : 0 < n) :
    x * (1 - x) / n ≤ 1 / (4 * n) ∧
    (1 / (4 * n) - x * (1 - x) / n = (2 * x - 1) ^ 2 / (4 * n)) := by
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hid : 1 / (4 * n) - x * (1 - x) / n = (2 * x - 1) ^ 2 / (4 * n) := by
    field_simp [hn0]; ring
  refine ⟨?_, hid⟩
  have hnn : 0 ≤ (2 * x - 1) ^ 2 / (4 * n) := by positivity
  linarith

/-- Sharp Bernstein and Markov inequalities on `[-1, 1]` for the degree-2 Chebyshev
    polynomial `T_2(x) = 2x^2 - 1` (`T_2'(x) = 4x`):
    Markov equality `T_2'(1) = 4 = 2^2 * 1` and global Bernstein bound
    `(1 - x^2) * (T_2'(x))^2 = 4 - 4 * T_2(x)^2 <= 4`. -/
theorem bernstein_markov_chebyshev_deg2 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) :
    let T2 (t : K) := 2 * t ^ 2 - 1
    let dT2 (t : K) := 4 * t
    dT2 1 = 2 ^ 2 * T2 1 ∧
    (1 - x ^ 2) * (dT2 x) ^ 2 = 4 - 4 * (T2 x) ^ 2 ∧
    (1 - x ^ 2) * (dT2 x) ^ 2 ≤ 4 := by
  intro T2 dT2
  refine ⟨by norm_num [T2, dT2], by simp only [T2, dT2]; ring, ?_⟩
  have h1 : (1 - x ^ 2) * (dT2 x) ^ 2 = 4 - 4 * (T2 x) ^ 2 := by simp only [T2, dT2]; ring
  have h2 : 0 ≤ 4 * (T2 x) ^ 2 := by positivity
  linarith

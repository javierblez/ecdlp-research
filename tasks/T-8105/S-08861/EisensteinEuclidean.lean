import Mathlib.Tactic

/-!
# T-8105: `ℤ[ω]` Euclidean division contraction `4 * N(r0, r1) ≤ 3 * N^2 < 4 * N^2`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R383J0` proving:
1. `ECDLP.R383J0.H2`: for `N > 0` and rounding residuals `-N ≤ 2 * r0 ≤ N` and
   `-N ≤ 2 * r1 ≤ N`, the Eisenstein norm `N(r0, r1) = r0^2 - r0*r1 + r1^2` satisfies
   `4 * N(r0, r1) ≤ 3 * N^2` and `N(r0, r1) < N^2`.
2. `ECDLP.R383J0.exists_nearest_int_residual`: constructive existence of nearest-integer
   quotient `q = (2 * m + N) / (2 * N)` with `-N ≤ 2 * (m - q * N) ≤ N`.
3. `ECDLP.R383J0.eisenstein_euclidean_division`: full constructive Euclidean division in
   `ℤ[ω]` (`ω^2 + ω + 1 = 0`), showing that for any `α = (a, b)` and nonzero `β = (c, d)`,
   there exist `q = (q0, q1)` and `ρ = (rem0, rem1)` with `α = q * β + ρ` and
   `4 * N(ρ) ≤ 3 * N(β)` and `N(ρ) < N(β)`.
4. `ECDLP.R383J0.eisenstein_contraction_sharp`: sharpness of the `3/4` worst-case bound
   at `N = 2, r0 = 1, r1 = -1`.
-/

namespace ECDLP.R383J0

/-- **T-8105 target theorem `ECDLP.R383J0.H2`**:
For `N > 0` and rounding residuals `-N ≤ 2 * r0 ≤ N`, `-N ≤ 2 * r1 ≤ N`,
the Eisenstein norm `N(r0, r1) = r0^2 - r0 * r1 + r1^2` satisfies
`4 * N(r0, r1) ≤ 3 * N^2` and `N(r0, r1) < N^2`. -/
theorem H2 (N r0 r1 : ℤ)
    (hN : 0 < N)
    (hr0_lo : -N ≤ 2 * r0) (hr0_hi : 2 * r0 ≤ N)
    (hr1_lo : -N ≤ 2 * r1) (hr1_hi : 2 * r1 ≤ N) :
    let norm : ℤ → ℤ → ℤ := fun x y => x ^ 2 - x * y + y ^ 2
    4 * norm r0 r1 ≤ 3 * N ^ 2 ∧ norm r0 r1 < N ^ 2 := by
  dsimp only
  have h1 : 0 ≤ (N - 2 * r0) * (N + 2 * r0) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (N - 2 * r1) * (N + 2 * r1) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (N - 2 * r0) * (N - 2 * r1) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (N + 2 * r0) * (N + 2 * r1) := mul_nonneg (by linarith) (by linarith)
  have hid :
      2 * (3 * N ^ 2 - 4 * (r0 ^ 2 - r0 * r1 + r1 ^ 2)) =
        2 * ((N - 2 * r0) * (N + 2 * r0)) +
        2 * ((N - 2 * r1) * (N + 2 * r1)) +
        (N - 2 * r0) * (N - 2 * r1) +
        (N + 2 * r0) * (N + 2 * r1) := by
    ring
  have hbound : 4 * (r0 ^ 2 - r0 * r1 + r1 ^ 2) ≤ 3 * N ^ 2 := by linarith
  have hN2 : 0 < N ^ 2 := by positivity
  exact ⟨hbound, by linarith⟩

/-- Constructive nearest-integer rounding residual: for `N > 0` and any `m : ℤ`,
`q = (2 * m + N) / (2 * N)` satisfies `-N ≤ 2 * (m - q * N) ≤ N`. -/
theorem exists_nearest_int_residual (m N : ℤ) (hN : 0 < N) :
    ∃ q : ℤ, -N ≤ 2 * (m - q * N) ∧ 2 * (m - q * N) ≤ N := by
  refine ⟨(2 * m + N) / (2 * N), ?_⟩
  have h2N : 0 < 2 * N := by linarith
  have hdiv : 2 * N * ((2 * m + N) / (2 * N)) + (2 * m + N) % (2 * N) = 2 * m + N :=
    Int.mul_ediv_add_emod (2 * m + N) (2 * N)
  have hrem_lo : 0 ≤ (2 * m + N) % (2 * N) := Int.emod_nonneg (2 * m + N) (by linarith)
  have hrem_hi : (2 * m + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos (2 * m + N) h2N
  constructor <;> linarith

/-- Full constructive Euclidean division in `ℤ[ω]` (`ω^2 + ω + 1 = 0`):
for any `α = (a, b)` and nonzero `β = (c, d)`, there exist quotient `q = (q0, q1)`
and remainder `ρ = (rem0, rem1)` such that `α = q * β + ρ` in `ℤ[ω]`,
`4 * N(ρ) ≤ 3 * N(β)`, and `N(ρ) < N(β)`. -/
theorem eisenstein_euclidean_division (a b c d : ℤ) (hβ : c ≠ 0 ∨ d ≠ 0) :
    ∃ q0 q1 rem0 rem1 : ℤ,
      a = (q0 * c - q1 * d) + rem0 ∧
      b = (q0 * d + q1 * c - q1 * d) + rem1 ∧
      4 * (rem0 ^ 2 - rem0 * rem1 + rem1 ^ 2) ≤ 3 * (c ^ 2 - c * d + d ^ 2) ∧
      (rem0 ^ 2 - rem0 * rem1 + rem1 ^ 2) < (c ^ 2 - c * d + d ^ 2) := by
  set N : ℤ := c ^ 2 - c * d + d ^ 2
  have hN_pos : 0 < N := by
    have h4 : 4 * N = (2 * c - d) ^ 2 + 3 * d ^ 2 := by dsimp [N]; ring
    rcases hβ with hc | hd
    · by_cases hd0 : d = 0
      · subst hd0
        have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
        nlinarith
      · have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
        nlinarith [sq_nonneg (2 * c - d)]
    · have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      nlinarith [sq_nonneg (2 * c - d)]
  -- Compute α * conj(β) = (m0, m1) where conj(c, d) = (c - d, -d)
  set m0 : ℤ := a * c - a * d + b * d
  set m1 : ℤ := b * c - a * d
  obtain ⟨q0, hq0_lo, hq0_hi⟩ := exists_nearest_int_residual m0 N hN_pos
  obtain ⟨q1, hq1_lo, hq1_hi⟩ := exists_nearest_int_residual m1 N hN_pos
  set r0 : ℤ := m0 - q0 * N
  set r1 : ℤ := m1 - q1 * N
  set rem0 : ℤ := a - (q0 * c - q1 * d)
  set rem1 : ℤ := b - (q0 * d + q1 * c - q1 * d)
  have hH2 := H2 N r0 r1 hN_pos hq0_lo hq0_hi hq1_lo hq1_hi
  -- Key algebraic identity: N(ρ) * N(β) = N(ρ * conj(β)) = N(r0, r1)
  have hnorm_mul : (rem0 ^ 2 - rem0 * rem1 + rem1 ^ 2) * N = r0 ^ 2 - r0 * r1 + r1 ^ 2 := by
    dsimp [N, m0, m1, r0, r1, rem0, rem1]
    ring
  have h4le : 4 * (rem0 ^ 2 - rem0 * rem1 + rem1 ^ 2) ≤ 3 * N := by
    nlinarith [hH2.1, hnorm_mul, hN_pos]
  have hlt : rem0 ^ 2 - rem0 * rem1 + rem1 ^ 2 < N := by
    nlinarith [h4le, hN_pos]
  exact ⟨q0, q1, rem0, rem1, by dsimp [rem0]; ring, by dsimp [rem1]; ring, h4le, hlt⟩

/-- Sharpness of the `3/4` worst-case Euclidean contraction ratio in `ℤ[ω]`:
at `N = 2, r0 = 1, r1 = -1` (hitting the rounding boundary `-N = 2*r1` and `2*r0 = N`),
`4 * N(r0, r1) = 3 * N^2` with equality. -/
theorem eisenstein_contraction_sharp :
    let N : ℤ := 2
    let r0 : ℤ := 1
    let r1 : ℤ := -1
    0 < N ∧ -N ≤ 2 * r0 ∧ 2 * r0 ≤ N ∧ -N ≤ 2 * r1 ∧ 2 * r1 ≤ N ∧
      4 * (r0 ^ 2 - r0 * r1 + r1 ^ 2) = 3 * N ^ 2 := by
  decide

end ECDLP.R383J0

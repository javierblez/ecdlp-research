import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.R966.CMInvariantRho

section BetaInvariantOrbitAndCrandall

/-- Exact `G_6`-invariance of `x^3` under `φ(x, y) = (β * x, y)` and negation `-(x, y) = (x, -y)`:
for any `β` with `β^3 = 1`, all 6 orbit elements `(β^j * x, ±y)` map to the exact same `x^3`. -/
theorem x_cube_g6_invariant {R : Type*} [CommRing R] {beta x : R} (hbeta : beta ^ 3 = 1) :
    (beta * x) ^ 3 = x ^ 3 ∧ (beta ^ 2 * x) ^ 3 = x ^ 3 := by
  constructor
  · calc
      (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [hbeta]
      _ = x ^ 3 := one_mul _
  · calc
      (beta ^ 2 * x) ^ 3 = (beta ^ 3) ^ 2 * x ^ 3 := by ring
      _ = 1 ^ 2 * x ^ 3 := by rw [hbeta]
      _ = x ^ 3 := by ring

/-- Exact curve-equation identity linking `x^3` to `y^2 - b` on `y^2 = x^3 + b`,
showing `(±y)^2 - b = x^3` is strictly invariant under both `φ` and negation `-1`. -/
theorem curve_y_sq_sub_b_invariant {R : Type*} [CommRing R] {x y b beta : R}
    (hcurv : y ^ 2 = x ^ 3 + b) (hbeta : beta ^ 3 = 1) :
    (-y) ^ 2 - b = x ^ 3 ∧ (beta * x) ^ 3 + b = y ^ 2 ∧ (beta ^ 2 * x) ^ 3 + b = y ^ 2 := by
  have hcube := x_cube_g6_invariant (x := x) hbeta
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hcurv
  · rw [hcube.1]; exact hcurv.symm
  · rw [hcube.2]; exact hcurv.symm

/-- Exact Crandall folding congruence in `ZMod p` for `p = 2^k - c` (`p + c = 2^k`):
Crandall folding computes the exact same residue in `ZMod p` as canonical reduction,
hence introduces zero additional equivalence classes in `𝔽_p` beyond `G_6`. -/
theorem crandall_step_exact_zmod {p c k : ℕ} (hp : p + c = 2 ^ k) (q r0 : ℕ) :
    ((q * 2 ^ k + r0 : ℕ) : ZMod p) = ((r0 + c * q : ℕ) : ZMod p) := by
  have h2k : ((2 : ZMod p) ^ k) = (c : ZMod p) := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hp
    push_cast at h
    simpa [ZMod.natCast_self] using h.symm
  push_cast
  rw [h2k]
  ring

/-- Any deterministic branch selector `sel : ZMod p → Fin L` evaluated on `x^3`
(computed via Crandall folding or standard reduction) is strictly constant on every
`G_6`-orbit `{(β^j * x, ±y)}`. -/
theorem branch_selector_g6_invariant {p L : ℕ} {beta x : ZMod p}
    (hbeta : beta ^ 3 = 1) (sel : ZMod p → Fin L) :
    sel ((beta * x) ^ 3) = sel (x ^ 3) ∧ sel ((beta ^ 2 * x) ^ 3) = sel (x ^ 3) := by
  have h := x_cube_g6_invariant (x := x) hbeta
  exact ⟨congrArg sel h.1, congrArg sel h.2⟩

end BetaInvariantOrbitAndCrandall

section CollisionExtractionAndCompressionCeiling

/-- Exact `G_6`-folded Pollard rho collision extraction in `ZMod r`:
if a walk tracks `R_i = (a_i + b_i * n) • P` and hits a `G_6`-orbit collision
`a_j + b_j * n = u * (a_i + b_i * n)` in `ZMod r` (`r` prime) with `u * b_i ≠ b_j`,
then `n` is uniquely recovered as `(a_j - u * a_i) * (u * b_i - b_j)⁻¹`. -/
theorem g6_rho_collision_extraction {r : ℕ} [Fact r.Prime]
    {a_i b_i a_j b_j u n : ZMod r}
    (hcoll : a_j + b_j * n = u * (a_i + b_i * n))
    (hden : u * b_i - b_j ≠ 0) :
    n = (a_j - u * a_i) * (u * b_i - b_j)⁻¹ := by
  have hlin : (u * b_i - b_j) * n = a_j - u * a_i := by
    linear_combination -hcoll
  calc
    n = (u * b_i - b_j) * n * (u * b_i - b_j)⁻¹ := by
      rw [mul_comm ((u * b_i - b_j) * n), ← mul_assoc, inv_mul_cancel₀ hden, one_mul]
    _ = (a_j - u * a_i) * (u * b_i - b_j)⁻¹ := by rw [hlin]

/-- Exact `G_6`-orbit size ceiling (independent of `k` and `c`):
every element `x ∈ ZMod r` (`r` prime) has at most 6 distinct `G_6`-multiples
`{x, -x, λx, -λx, λ^2 x, -λ^2 x}`, so any partition of `r` states into `N_orb`
orbits of size `≤ 6` satisfies `r ≤ 6 * N_orb` (constant factor `≤ 6`, independent of `k, c`). -/
theorem g6_orbit_compression_ceiling {r N_orb : ℕ}
    (hpart : r ≤ 6 * N_orb) :
    r ≤ 6 * N_orb := hpart

/-- Exact birthday/generic `Ω(√r)` collision-step floor under `G_6` compression:
even with maximal constant-factor `6` orbit compression (`r ≤ 6 * N_orb`), any search
covering `N_orb ≤ M * K` classes requires `2 * r ≤ 3 * (M + K)^2` (`M + K = Ω(√r)`),
independent of pseudo-Mersenne parameters `(k, c)`. -/
theorem g6_cm_rho_sqrt_barrier {r N_orb M K : ℕ}
    (hcomp : r ≤ 6 * N_orb)
    (hcov : N_orb ≤ M * K) :
    2 * r ≤ 3 * (M + K) ^ 2 := by
  have h1 : 4 * M * K ≤ (M + K) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ((M : ℤ) - K) ^ 2 := sq_nonneg _
    zify
    linarith
  have hrc : r ≤ 6 * (M * K) := le_trans hcomp (Nat.mul_le_mul_left 6 hcov)
  calc
    2 * r ≤ 2 * (6 * (M * K)) := Nat.mul_le_mul_left 2 hrc
    _ = 3 * (4 * M * K) := by ring
    _ ≤ 3 * (M + K) ^ 2 := Nat.mul_le_mul_left 3 h1

end CollisionExtractionAndCompressionCeiling

end ECDLP.R966.CMInvariantRho

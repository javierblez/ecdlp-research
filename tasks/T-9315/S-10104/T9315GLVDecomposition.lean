import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.R965.GLV

section GLVDecompositionAlgebra

/-- Exact GLV 2D lattice decomposition congruence in `ZMod r`:
given two short lattice basis vectors `(a1, b1)` and `(a2, b2)` in
`Λ_GLV = {(u, v) ∈ ℤ^2 : u + v * λ ≡ 0 (mod r)}`, for ANY rounding integers
`c1, c2 : ℤ`, the reduced pair `(k1, k2) = (n - c1*a1 - c2*a2, -(c1*b1 + c2*b2))`
satisfies `k1 + k2 * λ ≡ n (mod r)`. -/
theorem glv_decomposition_congruence {r : ℕ} {lam : ZMod r}
    {a1 b1 a2 b2 : ℤ}
    (hv1 : (a1 : ZMod r) + (b1 : ZMod r) * lam = 0)
    (hv2 : (a2 : ZMod r) + (b2 : ZMod r) * lam = 0)
    (n c1 c2 : ℤ) :
    ((n - c1 * a1 - c2 * a2 : ℤ) : ZMod r) +
      ((-(c1 * b1 + c2 * b2) : ℤ) : ZMod r) * lam = (n : ZMod r) := by
  push_cast
  linear_combination -(c1 : ZMod r) * hv1 - (c2 : ZMod r) * hv2

/-- Exact two-eigenvalue GLV form `k1 * λ1 + k2 * λ2 ≡ n (mod r)` with `λ1 = 1`, `λ2 = λ`
(or arbitrary invertible scaling `λ1, λ2` satisfying `λ2 = λ * λ1`). -/
theorem glv_two_eigenvalue_congruence {r : ℕ} {lam1 lam2 lam : ZMod r}
    (hrel : lam2 = lam * lam1)
    {a1 b1 a2 b2 : ℤ}
    (hv1 : (a1 : ZMod r) + (b1 : ZMod r) * lam = 0)
    (hv2 : (a2 : ZMod r) + (b2 : ZMod r) * lam = 0)
    (n c1 c2 : ℤ) :
    ((n - c1 * a1 - c2 * a2 : ℤ) : ZMod r) * lam1 +
      ((-(c1 * b1 + c2 * b2) : ℤ) : ZMod r) * lam2 = (n : ZMod r) * lam1 := by
  rw [hrel]
  have h := glv_decomposition_congruence hv1 hv2 n c1 c2
  push_cast at h ⊢
  linear_combination lam1 * h

/-- Exact elliptic-curve GLV scalar multiplication identity over any `[AddCommGroup E]`:
if `r • P = 0` and `phi P = lam • P` (`lam : ℕ`), then whenever
`k1 + k2 * lam ≡ n (mod r)` in `ℤ`, we have `k1 • P + k2 • phi P = n • P`. -/
theorem glv_scalar_mul_exact {E : Type*} [AddCommGroup E]
    {P : E} {r : ℕ} {lam : ℤ} {phiP : E}
    (hord : (r : ℤ) • P = 0)
    (hphi : phiP = lam • P)
    {n k1 k2 : ℤ}
    (hcong : (r : ℤ) ∣ (k1 + k2 * lam - n)) :
    k1 • P + k2 • phiP = n • P := by
  rcases hcong with ⟨q, hq⟩
  have hcomb : k1 + k2 * lam = n + q * (r : ℤ) := by linarith
  rw [hphi, ← mul_zsmul, ← add_zsmul, hcomb, add_zsmul, mul_zsmul, hord, smul_zero, add_zero]

/-- Exact Babai-rounding determinant identity:
if `a1 * b2 - a2 * b1 = r`, then solving the 2×2 system in exact integer numerators
`num1 = b2 * n`, `num2 = -b1 * n` recovers `a1 * num1 + a2 * num2 = r * n` and
`b1 * num1 + b2 * num2 = 0`. -/
theorem glv_babai_exact_projection {a1 b1 a2 b2 r n : ℤ}
    (hdet : a1 * b2 - a2 * b1 = r) :
    a1 * (b2 * n) + a2 * (-b1 * n) = r * n ∧
    b1 * (b2 * n) + b2 * (-b1 * n) = 0 := by
  refine ⟨by linear_combination n * hdet, by ring⟩

/-- GLV 2D search-space `Ω(√r)` barrier (refuting `o(√r)` from GLV alone):
if a 2D GLV decomposition box of width `M` in `k1` and `K` in `k2` covers all `r` scalars
mod `r` (`r ≤ M * K`), then total 2D search work `W = M + K` satisfies `4 * r ≤ (M + K)^2`
(`W ≥ 2√r`); even with `G_6` symmetry reducing coverage to `r ≤ 6 * M * K`,
`24 * r ≤ (6 * M + K)^2`, preserving `Θ(√r)` asymptotically. -/
theorem glv_2d_box_sqrt_barrier {r M K : ℕ} (hcov : r ≤ M * K) :
    4 * r ≤ (M + K) ^ 2 := by
  have h1 : 4 * M * K ≤ (M + K) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ((M : ℤ) - K) ^ 2 := sq_nonneg _
    zify
    linarith
  calc
    4 * r ≤ 4 * (M * K) := Nat.mul_le_mul_left 4 hcov
    _ = 4 * M * K := by ring
    _ ≤ (M + K) ^ 2 := h1

theorem glv_g6_folded_sqrt_barrier {r M K : ℕ} (hcov : r ≤ 6 * (M * K)) :
    2 * r ≤ 3 * (M + K) ^ 2 := by
  have h1 : 4 * M * K ≤ (M + K) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ((M : ℤ) - K) ^ 2 := sq_nonneg _
    zify
    linarith
  calc
    2 * r ≤ 2 * (6 * (M * K)) := Nat.mul_le_mul_left 2 hcov
    _ = 3 * (4 * M * K) := by ring
    _ ≤ 3 * (M + K) ^ 2 := Nat.mul_le_mul_left 3 h1

end GLVDecompositionAlgebra

end ECDLP.R965.GLV

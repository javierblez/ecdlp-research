import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

namespace B23F_2

/-- Universal Iterated `G_2` Frobenius Power Law in ANY `AddCommGroup G`:
    if `ψ(Q) = u • Q`, then `ψ^[k](Q) = (u^k) • Q` for EVERY `k : ℕ`! -/
theorem frobenius_iter_eq_pow_zsmul {G : Type*} [AddCommGroup G] (ψ : G →+ G) (u : ℤ) (Q : G)
    (hψ : ψ Q = u • Q) : ∀ k : ℕ, ψ^[k] Q = (u ^ k) • Q := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_zsmul, hψ, ← mul_zsmul, pow_succ]

/-- Unified Half-Embedding-Degree Anti-Involution Theorem for `BLS12`, `BLS24`, and `BLS48`:
    for ANY `m : ℕ` (`m = 2` for `BLS12`, `m = 4` for `BLS24`, `m = 8` for `BLS48`),
    whenever `ψ(Q) = u • Q` and `(u^(2*m) - u^m + 1) • Q = 0`,
    `ψ^[3*m](Q) = -Q` AND `ψ^[6*m](Q) = Q` (unifying `k = 12, 24, 48` simultaneously!). -/
theorem bls_unified_g2_anti_involution {G : Type*} [AddCommGroup G] (ψ : G →+ G) (u : ℤ) (Q : G)
    (m : ℕ) (hψ : ψ Q = u • Q) (hr : (u ^ (2 * m) - u ^ m + 1) • Q = 0) :
    (ψ^[3 * m] Q = -Q) ∧ (ψ^[6 * m] Q = Q) := by
  have hsum : u ^ (3 * m) + 1 = (u ^ m + 1) * (u ^ (2 * m) - u ^ m + 1) := by
    have h2 : u ^ (2 * m) = (u ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have h3 : u ^ (3 * m) = (u ^ m) ^ 3 := by rw [mul_comm, pow_mul]
    rw [h2, h3]; ring
  have hanti : ψ^[3 * m] Q = -Q := by
    rw [frobenius_iter_eq_pow_zsmul ψ u Q hψ (3 * m)]
    have h0 : (u ^ (3 * m) + 1) • Q = 0 := by rw [hsum, mul_zsmul, hr, zsmul_zero]
    rw [add_zsmul, one_zsmul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  refine ⟨hanti, ?_⟩
  have h6 : 6 * m = 3 * m + 3 * m := by omega
  rw [h6, Function.iterate_add_apply, hanti]
  have hneg : ∀ k : ℕ, ψ^[k] (-Q) = -(ψ^[k] Q) := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_neg, Function.iterate_succ_apply']
  rw [hneg, hanti, neg_neg]

end B23F_2

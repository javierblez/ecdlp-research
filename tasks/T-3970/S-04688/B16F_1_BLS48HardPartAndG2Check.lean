import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Hom.Defs

namespace B16F_1

/-- Exact `BLS48` (`k = 48, j = 0`) Hayashida hard-part factorization over ANY `CommRing R`:
    whenever `r = u^16 - u^8 + 1` and `3*(p - u) = (u - 1)^2 * r`,
    `3 * Φ_48(p) = 3 * (p^16 - p^8 + 1) = ((u-1)^2*(p+u)*(p^2+u^2)*(p^4+u^4)*(p^8+u^8-1) + 3) * r`. -/
theorem bls48_hayashida_hard_part {R : Type*} [CommRing R] (u p r : R)
    (hr : r = u ^ 16 - u ^ 8 + 1) (hp : 3 * (p - u) = (u - 1) ^ 2 * r) :
    3 * (p ^ 16 - p ^ 8 + 1) =
      ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) + 3) * r := by
  have h1 : 3 * (p ^ 16 - p ^ 8 + 1) - 3 * r =
      3 * (p - u) * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) := by
    rw [hr]; ring
  calc 3 * (p ^ 16 - p ^ 8 + 1)
      = (3 * (p ^ 16 - p ^ 8 + 1) - 3 * r) + 3 * r := by ring
    _ = 3 * (p - u) * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) + 3 * r := by
        rw [h1]
    _ = ((u - 1) ^ 2 * r) * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) + 3 * r := by
        rw [hp]
    _ = ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) + 3) * r := by
        ring

private lemma iter_eig {G : Type*} [AddCommGroup G] (ψ : G →+ G) (u : ℤ) (Q : G)
    (hψ : ψ Q = u • Q) : ∀ k : ℕ, ψ^[k] Q = (u ^ k) • Q
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iter_eig ψ u Q hψ k, map_zsmul, hψ, ← mul_zsmul, pow_succ]

/-- Fast `BLS48` `G_2` Frobenius subgroup check (Scott 2021): in any `AddCommGroup G` with
    Frobenius endomorphism `ψ : G →+ G`, if `ψ(Q) = u • Q` and `Q` lies in the `Φ_48`-kernel
    `ψ^[16](Q) - ψ^[8](Q) + Q = 0`, then `(u^16 - u^8 + 1) • Q = 0` (`Q ∈ G_2[r]`). -/
theorem bls48_fast_g2_frobenius_check {G : Type*} [AddCommGroup G]
    (ψ : G →+ G) (u : ℤ) (Q : G)
    (hψ : ψ Q = u • Q)
    (hphi : ψ^[16] Q - ψ^[8] Q + Q = 0) :
    (u ^ 16 - u ^ 8 + 1) • Q = 0 := by
  rw [add_zsmul, sub_zsmul, one_zsmul, ← iter_eig ψ u Q hψ 16, ← iter_eig ψ u Q hψ 8]
  simpa [sub_eq_add_neg] using hphi

end B16F_1

import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B23F_1

def pBN {R : Type*} [CommRing R] (u : R) : R := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
def rBN {R : Type*} [CommRing R] (u : R) : R := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Universal Vercauteren (2010) Barreto-Naehrig Optimal-Ate Short-Vector Theorem over ANY `CommRing R`:
    1. `(6*u + 2) + (6*u^2) - (6*u^2)^2 + (6*u^2)^3 = (6*u^2 - 6*u + 2) * r_BN(u)`.
    2. `r_BN(u) ∣ ((6*u + 2) + p_BN(u) - p_BN(u)^2 + p_BN(u)^3)` (full prime-tower divisibility!). -/
theorem universal_bn_optimal_ate_6u2 {R : Type*} [CommRing R] (u : R) :
    ((6 * u + 2) + (6 * u ^ 2) - (6 * u ^ 2) ^ 2 + (6 * u ^ 2) ^ 3 = (6 * u ^ 2 - 6 * u + 2) * rBN u) ∧
    (rBN u ∣ ((6 * u + 2) + pBN u - pBN u ^ 2 + pBN u ^ 3)) := by
  have hred : (6 * u + 2) + (6 * u ^ 2) - (6 * u ^ 2) ^ 2 + (6 * u ^ 2) ^ 3 =
      (6 * u ^ 2 - 6 * u + 2) * rBN u := by unfold rBN; ring
  refine ⟨hred, ?_⟩
  set r := rBN u
  set pb := 6 * u ^ 2
  have hp : pBN u = r + pb := by unfold pBN r rBN pb; ring
  refine ⟨1 - (r + 2 * pb) + (r ^ 2 + 3 * r * pb + 3 * pb ^ 2) + (6 * u ^ 2 - 6 * u + 2), ?_⟩
  calc (6 * u + 2) + pBN u - pBN u ^ 2 + pBN u ^ 3
      = (6 * u + 2) + (r + pb) - (r + pb) ^ 2 + (r + pb) ^ 3 := by rw [hp]
    _ = r * (1 - (r + 2 * pb) + (r ^ 2 + 3 * r * pb + 3 * pb ^ 2)) +
        ((6 * u + 2) + pb - pb ^ 2 + pb ^ 3) := by ring
    _ = r * (1 - (r + 2 * pb) + (r ^ 2 + 3 * r * pb + 3 * pb ^ 2)) +
        (6 * u ^ 2 - 6 * u + 2) * r := by rw [hred]
    _ = r * (1 - (r + 2 * pb) + (r ^ 2 + 3 * r * pb + 3 * pb ^ 2) + (6 * u ^ 2 - 6 * u + 2)) := by ring

/-- Group-level BN Optimal-Ate `G_2` Frobenius Relation in ANY `AddCommGroup G`:
    when `ψ(Q) = p_BN(u) • Q` and `r_BN(u) • Q = 0`, `(6*u + 2)•Q + ψ(Q) - ψ^[2](Q) + ψ^[3](Q) = 0`! -/
theorem bn_optimal_ate_g2_group_law {G : Type*} [AddCommGroup G] (ψ : G →+ G) (u : ℤ) (Q : G)
    (hψ : ψ Q = pBN u • Q) (hr : rBN u • Q = 0) :
    (6 * u + 2) • Q + ψ Q - ψ^[2] Q + ψ^[3] Q = 0 := by
  have hψ2 : ψ^[2] Q = (pBN u ^ 2) • Q := by
    change ψ (ψ Q) = (pBN u ^ 2) • Q
    rw [hψ, map_zsmul, hψ, ← mul_zsmul, sq]
  have hψ3 : ψ^[3] Q = (pBN u ^ 3) • Q := by
    change ψ (ψ^[2] Q) = (pBN u ^ 3) • Q
    rw [hψ2, map_zsmul, hψ, ← mul_zsmul]; congr 1; ring
  rcases (universal_bn_optimal_ate_6u2 u).2 with ⟨q, hq⟩
  rw [hψ, hψ2, hψ3, ← add_zsmul, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← add_zsmul]
  rw [show 6 * u + 2 + pBN u + -pBN u ^ 2 + pBN u ^ 3 = (6 * u + 2) + pBN u - pBN u ^ 2 + pBN u ^ 3 by ring]
  rw [hq, mul_comm, mul_zsmul, hr, zsmul_zero]

end B23F_1

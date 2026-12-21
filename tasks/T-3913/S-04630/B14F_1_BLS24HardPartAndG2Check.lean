import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B14F_1

/-- Exact `BLS24` (`k = 24`, `j = 0`, 192-bit security) final-exponentiation hard-part factorization
    over ANY `CommRing R`: `3 * Φ_24(p) = ((u - 1)^2 * (p + u) * (p^2 + u^2) * (p^4 + u^4 - 1) + 3) * r`. -/
theorem bls24_hayashida_hard_part {R : Type*} [CommRing R] (u p r : R)
    (hr : r = u ^ 8 - u ^ 4 + 1)
    (hp : 3 * p = (u - 1) ^ 2 * r + 3 * u) :
    3 * (p ^ 8 - p ^ 4 + 1) =
      ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) + 3) * r := by
  have hdiff : 3 * (p - u) = (u - 1) ^ 2 * r := by
    calc 3 * (p - u) = 3 * p - 3 * u := by ring
      _ = ((u - 1) ^ 2 * r + 3 * u) - 3 * u := by rw [hp]
      _ = (u - 1) ^ 2 * r := by ring
  calc 3 * (p ^ 8 - p ^ 4 + 1)
      = (3 * (p - u)) * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) + 3 * (u ^ 8 - u ^ 4 + 1) := by ring
    _ = ((u - 1) ^ 2 * r) * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) + 3 * r := by rw [hdiff, ← hr]
    _ = ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4 - 1) + 3) * r := by ring

/-- Fast `BLS24` `G_2` Frobenius subgroup check: on `E'(F_{p^4})` where Frobenius `ψ : G →+ G`
    obeys `ψ^8 - ψ^4 + id = 0`, verifying `ψ(Q) = u • Q` forces `(u^8 - u^4 + 1) • Q = 0`. -/
theorem bls24_fast_g2_check {G : Type*} [AddCommGroup G] (psi : G →+ G)
    (hchar : ∀ Q : G, psi (psi (psi (psi (psi (psi (psi (psi Q))))))) -
      psi (psi (psi (psi Q))) + Q = 0)
    (Q : G) (u : ℤ) (heig : psi Q = u • Q) :
    (u ^ 8 - u ^ 4 + 1) • Q = 0 := by
  have h2 : psi (psi Q) = (u ^ 2) • Q := by
    rw [heig, map_zsmul, heig, ← mul_zsmul]; congr 1; ring
  have h4 : psi (psi (psi (psi Q))) = (u ^ 4) • Q := by
    calc psi (psi (psi (psi Q))) = psi (psi ((u ^ 2) • Q)) := by rw [h2]
      _ = (u ^ 2) • psi (psi Q) := by rw [map_zsmul, map_zsmul]
      _ = (u ^ 2) • ((u ^ 2) • Q) := by rw [h2]
      _ = (u ^ 4) • Q := by rw [← mul_zsmul]; congr 1; ring
  have h8 : psi (psi (psi (psi (psi (psi (psi (psi Q))))))) = (u ^ 8) • Q := by
    calc psi (psi (psi (psi (psi (psi (psi (psi Q)))))))
        = psi (psi (psi (psi ((u ^ 4) • Q)))) := by rw [h4]
      _ = (u ^ 4) • psi (psi (psi (psi Q))) := by rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      _ = (u ^ 4) • ((u ^ 4) • Q) := by rw [h4]
      _ = (u ^ 8) • Q := by rw [← mul_zsmul]; congr 1; ring
  have hsum := hchar Q
  rw [h8, h4] at hsum
  have hcomb : (u ^ 8) • Q - (u ^ 4) • Q + Q = (u ^ 8 - u ^ 4 + 1) • Q := by
    have h1 : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
    have hsub : (u ^ 8) • Q - (u ^ 4) • Q = (u ^ 8 - u ^ 4) • Q := by rw [sub_zsmul]; abel
    rw [hsub]
    conv_lhs => rhs; rw [h1]
    rw [← add_zsmul]
  rwa [hcomb] at hsum

end B14F_1

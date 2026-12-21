import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B13D_2

/-- Scott (2021) fast `BLS12` `G_2` subgroup membership check: on the sextic twist where Frobenius
    `ψ : G →+ G` obeys `Φ_12(ψ) = ψ^4 - ψ^2 + id = 0`, checking the 64-bit equation `ψ(Q) = u • Q`
    (or `ψ(Q) = (-u) • Q`) AUTOMATICALLY proves `(u^4 - u^2 + 1) • Q = 0` (`Q ∈ G_2`). -/
theorem scott_fast_g2_check {G : Type*} [AddCommGroup G] (psi : G →+ G)
    (hchar : ∀ Q : G, psi (psi (psi (psi Q))) - psi (psi Q) + Q = 0)
    (Q : G) (u : ℤ) (heig : psi Q = u • Q ∨ psi Q = (-u) • Q) :
    (u ^ 4 - u ^ 2 + 1) • Q = 0 := by
  have h2 : psi (psi Q) = (u ^ 2) • Q := by
    rcases heig with h | h
    · rw [h, map_zsmul, h, ← mul_zsmul]; congr 1; ring
    · rw [h, map_zsmul, h, ← mul_zsmul]; congr 1; ring
  have h4 : psi (psi (psi (psi Q))) = (u ^ 4) • Q := by
    calc psi (psi (psi (psi Q)))
        = psi (psi ((u ^ 2) • Q)) := by rw [h2]
      _ = (u ^ 2) • (psi (psi Q)) := by rw [map_zsmul, map_zsmul]
      _ = (u ^ 2) • ((u ^ 2) • Q) := by rw [h2]
      _ = (u ^ 4) • Q := by rw [← mul_zsmul]; congr 1; ring
  have hsum := hchar Q
  rw [h4, h2] at hsum
  have hcomb : (u ^ 4) • Q - (u ^ 2) • Q + Q = (u ^ 4 - u ^ 2 + 1) • Q := by
    have h1 : Q = (1 : ℤ) • Q := (one_zsmul Q).symm
    have hsub : (u ^ 4) • Q - (u ^ 2) • Q = (u ^ 4 - u ^ 2) • Q := by
      rw [sub_zsmul]; abel
    rw [hsub]
    conv_lhs => rhs; rw [h1]
    rw [← add_zsmul]
  rwa [hcomb] at hsum

end B13D_2

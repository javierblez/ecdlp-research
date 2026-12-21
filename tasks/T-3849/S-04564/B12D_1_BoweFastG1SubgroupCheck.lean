import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B12D_1

/-- Sean Bowe (2019) fast `BLS12` `G_1` subgroup membership check: on any `j = 0` curve with CM
    endomorphism `φ : G →+ G` (`φ^2 + φ + id = 0`), verifying `φ(P) = (-u^2) • P` (a single
    half-width scalar multiplication vs full 255-bit `r = u^4 - u^2 + 1`) AUTOMATICALLY guarantees
    `r(u) • P = (u^4 - u^2 + 1) • P = 0`. -/
theorem bowe_fast_g1_check {G : Type*} [AddCommGroup G] (phi : G →+ G)
    (hchar : ∀ P : G, phi (phi P) + phi P + P = 0)
    (P : G) (u : ℤ) (heig : phi P = (-(u ^ 2)) • P) :
    (u ^ 4 - u ^ 2 + 1) • P = 0 := by
  have hphi2 : phi (phi P) = (u ^ 4) • P := by
    rw [heig, map_zsmul, heig, ← mul_zsmul]
    congr 1; ring
  have hsum := hchar P
  rw [hphi2, heig] at hsum
  have hcomb : (u ^ 4) • P + (-(u ^ 2)) • P + P = (u ^ 4 - u ^ 2 + 1) • P := by
    have h1 : P = (1 : ℤ) • P := (one_zsmul P).symm
    conv_lhs => rhs; rw [h1]
    rw [← add_zsmul, ← add_zsmul]
    rfl
  rwa [hcomb] at hsum

/-- Conjugate eigenvalue form of Bowe's `BLS12` `G_1` subgroup test: `φ(P) = (u^2 - 1) • P`
    equivalently certifies `(u^4 - u^2 + 1) • P = 0` in half-width scalar cost. -/
theorem bowe_fast_g1_check_conj {G : Type*} [AddCommGroup G] (phi : G →+ G)
    (hchar : ∀ P : G, phi (phi P) + phi P + P = 0)
    (P : G) (u : ℤ) (heig : phi P = (u ^ 2 - 1) • P) :
    (u ^ 4 - u ^ 2 + 1) • P = 0 := by
  have hphi2 : phi (phi P) = ((u ^ 2 - 1) ^ 2) • P := by
    rw [heig, map_zsmul, heig, ← mul_zsmul]
    congr 1; ring
  have hsum := hchar P
  rw [hphi2, heig] at hsum
  have hcomb : ((u ^ 2 - 1) ^ 2) • P + (u ^ 2 - 1) • P + P = (u ^ 4 - u ^ 2 + 1) • P := by
    have h1 : P = (1 : ℤ) • P := (one_zsmul P).symm
    conv_lhs => rhs; rw [h1]
    rw [← add_zsmul, ← add_zsmul]
    congr 1; ring
  rwa [hcomb] at hsum

end B12D_1

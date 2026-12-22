import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B57H_2

def eSub {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 - y.1, x.2 - y.2)
def eMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eNorm {R : Type*} [CommRing R] (z : R × R) : R := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2
def eTr {R : Type*} [CommRing R] (z : R × R) : R := 2 * z.1 - z.2

/-- Universal Barreto-Naehrig (`BN`, `k = 12, j = 0`) Exact Eisenstein `G_1`/`G_2` Eigen-Factorization &
    Sextic-Twist Order Theorem `#E'_BN(F_{p^2}) = r * (2*p - r)` over ANY `CommRing R`. -/
theorem universal_bn_eisenstein_g2_sextic_twist {R : Type*} [CommRing R] (u : R) :
    let p := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
    let t := 6 * u ^ 2 + 1
    let r := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
    let pi : R × R := (6 * u ^ 2 + 2 * u + 1, 6 * u ^ 2 + 4 * u + 1)
    let rho2 : R × R := (6 * u ^ 2 + 2 * u, 6 * u ^ 2 + 4 * u + 1)
    let rho1 : R × R := (-2 * u - 1, -(6 * u ^ 2 + 4 * u + 1))
    let q : R × R := (-6 * u ^ 2 - 6 * u, -(6 * u + 1))
    (eNorm pi = p ∧ eTr pi = t) ∧
    (eMul rho1 rho2 = (r, 0) ∧ eNorm rho1 = r ∧ eNorm rho2 = r) ∧
    (eSub pi (1, 0) = rho2 ∧ eNorm (eSub pi (1, 0)) = r) ∧
    (eSub pi (6 * u ^ 2, 0) = (-rho1.1, -rho1.2)) ∧
    (eSub (eMul pi pi) (1, 1) = eMul rho1 q) ∧
    (eNorm q = 2 * p - r) ∧
    (eNorm (eSub (eMul pi pi) (1, 1)) = r * (2 * p - r)) := by
  dsimp only
  have hnorm_mul : ∀ x y : R × R, eNorm (eMul x y) = eNorm x * eNorm y := fun x y => by
    unfold eNorm eMul; ring
  have hfac : eSub (eMul (6 * u ^ 2 + 2 * u + 1, 6 * u ^ 2 + 4 * u + 1)
                         (6 * u ^ 2 + 2 * u + 1, 6 * u ^ 2 + 4 * u + 1)) (1, 1) =
      eMul (-2 * u - 1, -(6 * u ^ 2 + 4 * u + 1)) (-6 * u ^ 2 - 6 * u, -(6 * u + 1)) := by
    unfold eSub eMul; apply Prod.ext <;> ring
  have hnr1 : eNorm (-2 * u - 1, -(6 * u ^ 2 + 4 * u + 1)) =
      36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1 := by unfold eNorm; ring
  have hnq : eNorm (-6 * u ^ 2 - 6 * u, -(6 * u + 1)) =
      2 * (36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1) -
      (36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1) := by unfold eNorm; ring
  refine ⟨⟨by unfold eNorm; ring, by unfold eTr; ring⟩,
          ⟨by unfold eMul; apply Prod.ext <;> ring, hnr1, by unfold eNorm; ring⟩,
          ⟨by unfold eSub; apply Prod.ext <;> ring, by unfold eSub eNorm; ring⟩,
          by unfold eSub; apply Prod.ext <;> ring,
          hfac, hnq, ?_⟩
  rw [hfac, hnorm_mul, hnr1, hnq]

end B57H_2

import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B58H_1

def eAdd {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 + y.1, x.2 + y.2)
def eSub {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 - y.1, x.2 - y.2)
def eMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eNorm {R : Type*} [CommRing R] (z : R × R) : R := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2
def eTr {R : Type*} [CommRing R] (z : R × R) : R := 2 * z.1 - z.2

/-- Universal `KSS18` (`k = 18, j = 0, D = 3`) Exact Eisenstein Frobenius `G_1`/`G_2` Eigen-Factorization &
    `G_2` Sextic-Twist Order Divisibility `RKSS18(x) ∣ eNorm((21*π)^3 + 9261*ω)` over ANY `CommRing R`. -/
theorem universal_kss18_eisenstein_g2_sextic_twist {R : Type*} [CommRing R] (x : R) :
    let R18 := x ^ 6 + 37 * x ^ 3 + 343
    let p21 := x ^ 8 + 5 * x ^ 7 + 7 * x ^ 6 + 37 * x ^ 5 + 188 * x ^ 4 +
               259 * x ^ 3 + 343 * x ^ 2 + 1763 * x + 2401
    let rho1 : R × R := (x ^ 3 + 19, 1)
    let rho2 : R × R := (x ^ 3 + 18, -1)
    let pi21 : R × R := (4 * x ^ 4 + 7 * x ^ 3 + 71 * x + 140, 5 * x ^ 4 + 14 * x ^ 3 + 94 * x + 259)
    let a := x ^ 4 + 16 * x
    let pi21_3 : R × R := eMul (eMul pi21 pi21) pi21
    (eNorm pi21 = 21 * p21 ∧ eTr pi21 = 3 * (a + 7)) ∧
    (eMul rho1 rho2 = (R18, 0) ∧ eNorm rho1 = R18 ∧ eNorm rho2 = R18) ∧
    (eSub pi21 (21, 0) = eMul rho1 (4 * x + 7, 5 * x + 14)) ∧
    (eSub pi21 (3 * a, 0) = eMul rho2 (x + 7, 5 * x + 14)) ∧
    (∃ Q2 : R × R, eAdd pi21_3 (0, 9261) = eMul rho2 Q2) ∧
    (R18 ∣ eNorm (eAdd pi21_3 (0, 9261))) := by
  dsimp only
  set R18 := x ^ 6 + 37 * x ^ 3 + 343
  set rho1 : R × R := (x ^ 3 + 19, 1)
  set rho2 : R × R := (x ^ 3 + 18, -1)
  set pi21 : R × R := (4 * x ^ 4 + 7 * x ^ 3 + 71 * x + 140, 5 * x ^ 4 + 14 * x ^ 3 + 94 * x + 259)
  set a := x ^ 4 + 16 * x
  set q2 : R × R := (x + 7, 5 * x + 14)
  set pi21_3 : R × R := eMul (eMul pi21 pi21) pi21
  have hnorm_mul : ∀ u v : R × R, eNorm (eMul u v) = eNorm u * eNorm v := fun u v => by
    unfold eNorm eMul; ring
  have hnr2 : eNorm rho2 = R18 := by dsimp only [rho2, R18, eNorm]; ring
  have hpi_g2 : eSub pi21 (3 * a, 0) = eMul rho2 q2 := by
    dsimp only [pi21, a, rho2, q2, eSub, eMul]; apply Prod.ext <;> ring
  have hcube_diff : eSub pi21_3 (27 * a ^ 3, 0) =
      eMul rho2 (eMul q2 (eAdd (eAdd (eMul pi21 pi21) (eMul pi21 (3 * a, 0))) (9 * a ^ 2, 0))) := by
    have hid : eSub pi21_3 (27 * a ^ 3, 0) =
        eMul (eSub pi21 (3 * a, 0)) (eAdd (eAdd (eMul pi21 pi21) (eMul pi21 (3 * a, 0))) (9 * a ^ 2, 0)) := by
      dsimp only [pi21_3, eAdd, eSub, eMul]; apply Prod.ext <;> ring
    rw [hid, hpi_g2]
    unfold eMul; apply Prod.ext <;> ring
  have hrem_g2 : eAdd (27 * a ^ 3, 0) (0, 9261) =
      eMul rho2 (eMul (27, 0) (eSub (eMul (x ^ 6 + 11 * x ^ 3 + 18, 0) rho1) (343, 0))) := by
    dsimp only [a, rho1, rho2, eAdd, eSub, eMul]; apply Prod.ext <;> ring
  set Q2 : R × R :=
    eAdd (eMul q2 (eAdd (eAdd (eMul pi21 pi21) (eMul pi21 (3 * a, 0))) (9 * a ^ 2, 0)))
         (eMul (27, 0) (eSub (eMul (x ^ 6 + 11 * x ^ 3 + 18, 0) rho1) (343, 0)))
  have hQ2 : eAdd pi21_3 (0, 9261) = eMul rho2 Q2 := by
    have hsplit : eAdd pi21_3 (0, 9261) = eAdd (eSub pi21_3 (27 * a ^ 3, 0)) (eAdd (27 * a ^ 3, 0) (0, 9261)) := by
      unfold eAdd eSub; apply Prod.ext <;> ring
    rw [hsplit, hcube_diff, hrem_g2]
    dsimp only [Q2, eAdd, eMul]; apply Prod.ext <;> ring
  refine ⟨⟨by dsimp only [pi21, eNorm]; ring, by dsimp only [pi21, a, eTr]; ring⟩,
          ⟨by dsimp only [rho1, rho2, R18, eMul]; apply Prod.ext <;> ring,
           by dsimp only [rho1, R18, eNorm]; ring, hnr2⟩,
          by dsimp only [pi21, rho1, eSub, eMul]; apply Prod.ext <;> ring,
          hpi_g2, ⟨Q2, hQ2⟩, ⟨eNorm Q2, by rw [hQ2, hnorm_mul, hnr2]⟩⟩

end B58H_1

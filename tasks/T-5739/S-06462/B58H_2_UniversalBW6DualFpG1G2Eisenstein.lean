import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B58H_2

def eAdd {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 + y.1, x.2 + y.2)
def eSub {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 - y.1, x.2 - y.2)
def eMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eNorm {R : Type*} [CommRing R] (z : R × R) : R := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

/-- Universal `BW6` (`k = 6, j = 0`, all `s, m1, m2 : R`, covering `BW6-761` at `(m1,m2)=(11,9)`)
    Exact Dual `F_p` `G_1` & `G_2` Sextic-Twist Eisenstein Factorization over ANY `CommRing R`. -/
theorem universal_bw6_dual_fp_g1_g2_eisenstein {R : Type*} [CommRing R] (s m1 m2 : R) :
    let u := 3 * s + 1
    let rBW6 := 3 * s ^ 2 * (u ^ 4 - u ^ 2 + 1) + u
    let rho2 : R × R := eAdd (1, 0) (eMul (s, 0) (eMul (1, 2) (u ^ 2 - 1, -1)))
    let rho1 : R × R := (rho2.1 - rho2.2, -rho2.2)
    let y0 := 81 * s ^ 5 + 54 * s ^ 4 + 9 * s ^ 3 + 3 * s ^ 2 + s + 1
    let pi : R × R := eAdd (2 * y0, y0) (eMul (rBW6, 0) (m1, m2))
    let q1 : R × R := eAdd (1, 9 * s ^ 2 + 1) (eMul rho2 (m1, m2))
    let q2 : R × R := eAdd (1, -(9 * s ^ 2)) (eMul rho1 (m1, m2))
    (eMul rho1 rho2 = (rBW6, 0) ∧ eNorm rho1 = rBW6 ∧ eNorm rho2 = rBW6) ∧
    (3 * y0 = u ^ 5 - 3 * u ^ 4 + 3 * u ^ 3 - u + 3) ∧
    (eSub pi (1, 0) = eMul rho1 q1 ∧ rBW6 ∣ eNorm (eSub pi (1, 0))) ∧
    (eSub pi (1, 1) = eMul rho2 q2 ∧ rBW6 ∣ eNorm (eSub pi (1, 1))) := by
  dsimp only
  set u := 3 * s + 1
  set rBW6 := 3 * s ^ 2 * (u ^ 4 - u ^ 2 + 1) + u
  set rho2 : R × R := eAdd (1, 0) (eMul (s, 0) (eMul (1, 2) (u ^ 2 - 1, -1)))
  set rho1 : R × R := (rho2.1 - rho2.2, -rho2.2)
  set y0 := 81 * s ^ 5 + 54 * s ^ 4 + 9 * s ^ 3 + 3 * s ^ 2 + s + 1
  set pi : R × R := eAdd (2 * y0, y0) (eMul (rBW6, 0) (m1, m2))
  set q1 : R × R := eAdd (1, 9 * s ^ 2 + 1) (eMul rho2 (m1, m2))
  set q2 : R × R := eAdd (1, -(9 * s ^ 2)) (eMul rho1 (m1, m2))
  have hnorm_mul : ∀ x y : R × R, eNorm (eMul x y) = eNorm x * eNorm y := fun x y => by
    unfold eNorm eMul; ring
  have hprod : eMul rho1 rho2 = (rBW6, 0) := by
    dsimp only [rho1, rho2, rBW6, u, eAdd, eMul]; apply Prod.ext <;> ring
  have hnr1 : eNorm rho1 = rBW6 := by dsimp only [rho1, rho2, rBW6, u, eAdd, eMul, eNorm]; ring
  have hnr2 : eNorm rho2 = rBW6 := by dsimp only [rho2, rBW6, u, eAdd, eMul, eNorm]; ring
  have hbase1 : eSub (2 * y0, y0) (1, 0) = eMul rho1 (1, 9 * s ^ 2 + 1) := by
    dsimp only [y0, rho1, rho2, u, eAdd, eSub, eMul]; apply Prod.ext <;> ring
  have hbase2 : eSub (2 * y0, y0) (1, 1) = eMul rho2 (1, -(9 * s ^ 2)) := by
    dsimp only [y0, rho2, u, eAdd, eSub, eMul]; apply Prod.ext <;> ring
  have hpi1 : eSub pi (1, 0) = eMul rho1 q1 := by
    have hsplit : eSub pi (1, 0) = eAdd (eSub (2 * y0, y0) (1, 0)) (eMul (eMul rho1 rho2) (m1, m2)) := by
      rw [hprod]; dsimp only [pi, eAdd, eSub]; apply Prod.ext <;> ring
    rw [hsplit, hbase1]
    dsimp only [q1, eAdd, eMul]; apply Prod.ext <;> ring
  have hpi2 : eSub pi (1, 1) = eMul rho2 q2 := by
    have hprod' : eMul rho2 rho1 = (rBW6, 0) := by
      rw [← hprod]; unfold eMul; apply Prod.ext <;> ring
    have hsplit : eSub pi (1, 1) = eAdd (eSub (2 * y0, y0) (1, 1)) (eMul (eMul rho2 rho1) (m1, m2)) := by
      rw [hprod']; dsimp only [pi, eAdd, eSub]; apply Prod.ext <;> ring
    rw [hsplit, hbase2]
    dsimp only [q2, eAdd, eMul]; apply Prod.ext <;> ring
  refine ⟨⟨hprod, hnr1, hnr2⟩, by dsimp only [y0, u]; ring,
          ⟨hpi1, ⟨eNorm q1, by rw [hpi1, hnorm_mul, hnr1]⟩⟩,
          ⟨hpi2, ⟨eNorm q2, by rw [hpi2, hnorm_mul, hnr2]⟩⟩⟩

end B58H_2

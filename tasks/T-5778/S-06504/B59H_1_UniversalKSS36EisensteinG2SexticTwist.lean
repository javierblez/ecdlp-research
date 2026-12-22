import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B59H_1

def eAdd {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 + y.1, x.2 + y.2)
def eSub {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 - y.1, x.2 - y.2)
def eMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eNorm {R : Type*} [CommRing R] (z : R × R) : R := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2
def eTr {R : Type*} [CommRing R] (z : R × R) : R := 2 * z.1 - z.2

def ePow {R : Type*} [CommRing R] (z : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => eMul (ePow z n) z

private theorem eMul_assoc {R : Type*} [CommRing R] (a b c : R × R) :
    eMul (eMul a b) c = eMul a (eMul b c) := by
  unfold eMul; apply Prod.ext <;> ring

private theorem eMul_add {R : Type*} [CommRing R] (a b c : R × R) :
    eMul a (eAdd b c) = eAdd (eMul a b) (eMul a c) := by
  unfold eMul eAdd; apply Prod.ext <;> ring

private theorem ePow6_sub_scalar {R : Type*} [CommRing R] (u : R × R) (s : R) :
    let u2 := eMul u u
    let u3 := eMul u2 u
    let u4 := eMul u3 u
    let u5 := eMul u4 u
    let S5 := eAdd (eAdd (eAdd u5 (eMul u4 (s, 0))) (eAdd (eMul u3 (s ^ 2, 0)) (eMul u2 (s ^ 3, 0))))
                   (eAdd (eMul u (s ^ 4, 0)) (s ^ 5, 0))
    eSub (ePow u 6) (s ^ 6, 0) = eMul (eSub u (s, 0)) S5 := by
  dsimp only [ePow, eAdd, eSub, eMul]
  apply Prod.ext <;> ring

/-- Universal 256-Bit-Security `KSS36` (`k = 36, j = 0, D = 3`) Exact Eisenstein Frobenius `G_1`/`G_2`
    Eigen-Factorization & `G_2` `F_{p^6}` Sextic-Twist Divisibility `RKSS36 ∣ eNorm(pi777^6 - 777^6*(1+ω))`. -/
theorem universal_kss36_eisenstein_g2_sextic_twist {R : Type*} [CommRing R] (x : R) :
    let R36 := x ^ 12 + 683 * x ^ 6 + 117649
    let p_num := x ^ 14 - 4 * x ^ 13 + 7 * x ^ 12 + 683 * x ^ 8 - 2510 * x ^ 7 +
                 4781 * x ^ 6 + 117649 * x ^ 2 - 386569 * x + 823543
    let rho1 : R × R := (x ^ 6 + 360, 37)
    let rho2 : R × R := (x ^ 6 + 323, -37)
    let a1 := 2 * x ^ 7 + 757 * x
    let pi777 : R × R := (x ^ 7 + 7 * x ^ 6 + 508 * x + 2779, -4 * x ^ 7 + 14 * x ^ 6 - 1255 * x + 4781)
    let pi777_6 : R × R := ePow pi777 6
    (eNorm pi777 = 21 * p_num ∧ eTr pi777 = 3 * (a1 + 259)) ∧
    (eMul rho1 rho2 = (R36, 0) ∧ eNorm rho1 = R36 ∧ eNorm rho2 = R36) ∧
    (eSub pi777 (777, 0) = eMul rho1 (x + 7, -4 * x + 14)) ∧
    (eSub pi777 (3 * a1, 0) = eMul rho2 (-5 * x + 7, -4 * x + 14)) ∧
    (∃ Q2 : R × R, eSub pi777_6 (777 ^ 6, 777 ^ 6) = eMul rho2 Q2) ∧
    (R36 ∣ eNorm (eSub pi777_6 (777 ^ 6, 777 ^ 6))) := by
  dsimp only
  set R36 := x ^ 12 + 683 * x ^ 6 + 117649
  set rho1 : R × R := (x ^ 6 + 360, 37)
  set rho2 : R × R := (x ^ 6 + 323, -37)
  set a1 := 2 * x ^ 7 + 757 * x
  set pi777 : R × R := (x ^ 7 + 7 * x ^ 6 + 508 * x + 2779, -4 * x ^ 7 + 14 * x ^ 6 - 1255 * x + 4781)
  set q2 : R × R := (-5 * x + 7, -4 * x + 14)
  set s := 3 * a1
  have hnorm_mul : ∀ u v : R × R, eNorm (eMul u v) = eNorm u * eNorm v := fun u v => by
    unfold eNorm eMul; ring
  have hnr2 : eNorm rho2 = R36 := by dsimp only [rho2, R36, eNorm]; ring
  have hpi_g2 : eSub pi777 (s, 0) = eMul rho2 q2 := by
    dsimp only [pi777, s, a1, rho2, q2, eSub, eMul]; apply Prod.ext <;> ring
  set u2 := eMul pi777 pi777
  set u3 := eMul u2 pi777
  set u4 := eMul u3 pi777
  set u5 := eMul u4 pi777
  set S5 := eAdd (eAdd (eAdd u5 (eMul u4 (s, 0))) (eAdd (eMul u3 (s ^ 2, 0)) (eMul u2 (s ^ 3, 0))))
                 (eAdd (eMul pi777 (s ^ 4, 0)) (s ^ 5, 0))
  have hpow_diff : eSub (ePow pi777 6) (s ^ 6, 0) = eMul rho2 (eMul q2 S5) := by
    have h6 := ePow6_sub_scalar pi777 s
    dsimp only at h6
    rw [h6, hpi_g2, eMul_assoc]
  set qa : R := 64 * x ^ 30 + 101632 * x ^ 24 + 60587568 * x ^ 18 +
                16069482768 * x ^ 12 + 1599585865884 * x ^ 6 - 24963824520
  have ha1_6 : a1 ^ 6 - 37 ^ 5 * 7 ^ 6 * (x ^ 6 + 360) = qa * R36 := by
    dsimp only [a1, qa, R36]; ring
  have hrho_prod : eMul rho2 rho1 = (R36, 0) := by
    dsimp only [rho1, rho2, R36, eMul]; apply Prod.ext <;> ring
  have hrem_g2 : eSub (s ^ 6, 0) (777 ^ 6, 777 ^ 6) =
      eMul rho2 (eMul (729, 0) (eAdd (eMul (qa, 0) rho1) (37 ^ 5 * 7 ^ 6, 0))) := by
    have hsplit_s : s ^ 6 = 729 * (qa * R36 + 37 ^ 5 * 7 ^ 6 * (x ^ 6 + 360)) := by
      have h1 : a1 ^ 6 = qa * R36 + 37 ^ 5 * 7 ^ 6 * (x ^ 6 + 360) := by
        calc a1 ^ 6 = (a1 ^ 6 - 37 ^ 5 * 7 ^ 6 * (x ^ 6 + 360)) + 37 ^ 5 * 7 ^ 6 * (x ^ 6 + 360) := by ring
          _ = qa * R36 + 37 ^ 5 * 7 ^ 6 * (x ^ 6 + 360) := by rw [ha1_6]
      calc s ^ 6 = 729 * a1 ^ 6 := by dsimp only [s]; ring
        _ = 729 * (qa * R36 + 37 ^ 5 * 7 ^ 6 * (x ^ 6 + 360)) := by rw [h1]
    rw [hsplit_s]
    dsimp only [rho1, rho2, R36, eSub, eAdd, eMul]
    apply Prod.ext <;> ring
  set Q2 : R × R := eAdd (eMul q2 S5) (eMul (729, 0) (eAdd (eMul (qa, 0) rho1) (37 ^ 5 * 7 ^ 6, 0)))
  have hQ2 : eSub (ePow pi777 6) (777 ^ 6, 777 ^ 6) = eMul rho2 Q2 := by
    have hsplit : eSub (ePow pi777 6) (777 ^ 6, 777 ^ 6) =
        eAdd (eSub (ePow pi777 6) (s ^ 6, 0)) (eSub (s ^ 6, 0) (777 ^ 6, 777 ^ 6)) := by
      unfold eAdd eSub; apply Prod.ext <;> ring
    rw [hsplit, hpow_diff, hrem_g2, ← eMul_add]
  refine ⟨⟨by dsimp only [pi777, eNorm]; ring, by dsimp only [pi777, a1, eTr]; ring⟩,
          ⟨by dsimp only [rho1, rho2, R36, eMul]; apply Prod.ext <;> ring,
           by dsimp only [rho1, R36, eNorm]; ring, hnr2⟩,
          by dsimp only [pi777, rho1, eSub, eMul]; apply Prod.ext <;> ring,
          hpi_g2, ⟨Q2, hQ2⟩, ⟨eNorm Q2, by rw [hQ2, hnorm_mul, hnr2]⟩⟩

end B59H_1

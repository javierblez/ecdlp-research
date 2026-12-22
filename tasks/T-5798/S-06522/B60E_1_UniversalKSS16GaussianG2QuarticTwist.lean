import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B60E_1

def gAdd {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 + y.1, x.2 + y.2)
def gSub {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 - y.1, x.2 - y.2)
def gMul {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def gNorm {R : Type*} [CommRing R] (z : R × R) : R := z.1 ^ 2 + z.2 ^ 2
def gTr {R : Type*} [CommRing R] (z : R × R) : R := 2 * z.1

def gPow {R : Type*} [CommRing R] (z : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => gMul (gPow z n) z

private theorem gMul_assoc {R : Type*} [CommRing R] (a b c : R × R) :
    gMul (gMul a b) c = gMul a (gMul b c) := by
  unfold gMul; apply Prod.ext <;> ring

private theorem gMul_add {R : Type*} [CommRing R] (a b c : R × R) :
    gMul a (gAdd b c) = gAdd (gMul a b) (gMul a c) := by
  unfold gMul gAdd; apply Prod.ext <;> ring

private theorem gPow4_sub_scalar {R : Type*} [CommRing R] (u : R × R) (s : R) :
    let u2 := gMul u u
    let u3 := gMul u2 u
    let S3 := gAdd (gAdd u3 (gMul u2 (s, 0))) (gAdd (gMul u (s ^ 2, 0)) (s ^ 3, 0))
    gSub (gPow u 4) (s ^ 4, 0) = gMul (gSub u (s, 0)) S3 := by
  dsimp only [gPow, gAdd, gSub, gMul]
  apply Prod.ext <;> ring

/-- Universal `KSS16` (`k = 16, j = 1728, D = 1`) Exact Gaussian Frobenius `G_1`/`G_2` Eigen-Factorization &
    `G_2` `F_{p^4}` Quartic-Twist Order Divisibility `R16 ∣ gNorm(pi70^4 + 70^4*i)` over ANY `CommRing R`. -/
theorem universal_kss16_gaussian_g2_quartic_twist {R : Type*} [CommRing R] (x : R) :
    let R16 := x ^ 8 + 48 * x ^ 4 + 625
    let p980 := x ^ 10 + 2 * x ^ 9 + 5 * x ^ 8 + 48 * x ^ 6 + 152 * x ^ 5 +
                240 * x ^ 4 + 625 * x ^ 2 + 2398 * x + 3125
    let rho1 : R × R := (x ^ 4 + 24, 7)
    let rho2 : R × R := (x ^ 4 + 24, -7)
    let a := 2 * x ^ 5 + 41 * x
    let pi70 : R × R := (a + 35, x ^ 5 + 5 * x ^ 4 + 38 * x + 120)
    let pi70_4 : R × R := gPow pi70 4
    (gNorm pi70 = 5 * p980 ∧ gTr pi70 = 2 * (a + 35)) ∧
    (gMul rho1 rho2 = (R16, 0) ∧ gNorm rho1 = R16 ∧ gNorm rho2 = R16) ∧
    (gSub pi70 (70, 0) = gMul rho1 (2 * x, x + 5)) ∧
    (gSub pi70 (2 * a, 0) = gMul rho2 (-2 * x, x + 5)) ∧
    (∃ Q2 : R × R, gAdd pi70_4 (0, 24010000) = gMul rho2 Q2) ∧
    (R16 ∣ gNorm (gAdd pi70_4 (0, 24010000))) := by
  dsimp only
  set R16 := x ^ 8 + 48 * x ^ 4 + 625
  set rho1 : R × R := (x ^ 4 + 24, 7)
  set rho2 : R × R := (x ^ 4 + 24, -7)
  set a := 2 * x ^ 5 + 41 * x
  set pi70 : R × R := (a + 35, x ^ 5 + 5 * x ^ 4 + 38 * x + 120)
  set q2 : R × R := (-2 * x, x + 5)
  set s := 2 * a
  have hnorm_mul : ∀ u v : R × R, gNorm (gMul u v) = gNorm u * gNorm v := fun u v => by
    unfold gNorm gMul; ring
  have hnr2 : gNorm rho2 = R16 := by dsimp only [rho2, R16, gNorm]; ring
  have hpi_g2 : gSub pi70 (s, 0) = gMul rho2 q2 := by
    dsimp only [pi70, s, a, rho2, q2, gSub, gMul]; apply Prod.ext <;> ring
  set u2 := gMul pi70 pi70
  set u3 := gMul u2 pi70
  set S3 := gAdd (gAdd u3 (gMul u2 (s, 0))) (gAdd (gMul pi70 (s ^ 2, 0)) (s ^ 3, 0))
  have hpow_diff : gSub (gPow pi70 4) (s ^ 4, 0) = gMul rho2 (gMul q2 S3) := by
    have h4 := gPow4_sub_scalar pi70 s
    dsimp only at h4
    rw [h4, hpi_g2, gMul_assoc]
  set qa : R := 16 * x ^ 12 + 544 * x ^ 8 + 4232 * x ^ 4 + 8232
  have ha4 : a ^ 4 + 214375 * (x ^ 4 + 24) = qa * R16 := by
    dsimp only [a, qa, R16]; ring
  have hrem_g2 : gAdd (s ^ 4, 0) (0, 24010000) =
      gMul rho2 (gSub (gMul (16 * qa, 0) rho1) (3430000, 0)) := by
    have hsplit_s : s ^ 4 = 16 * (qa * R16 - 214375 * (x ^ 4 + 24)) := by
      have h1 : a ^ 4 = qa * R16 - 214375 * (x ^ 4 + 24) := by
        calc a ^ 4 = (a ^ 4 + 214375 * (x ^ 4 + 24)) - 214375 * (x ^ 4 + 24) := by ring
          _ = qa * R16 - 214375 * (x ^ 4 + 24) := by rw [ha4]
      calc s ^ 4 = 16 * a ^ 4 := by dsimp only [s]; ring
        _ = 16 * (qa * R16 - 214375 * (x ^ 4 + 24)) := by rw [h1]
    rw [hsplit_s]
    dsimp only [rho1, rho2, R16, gAdd, gSub, gMul]
    apply Prod.ext <;> ring
  set Q2 : R × R := gAdd (gMul q2 S3) (gSub (gMul (16 * qa, 0) rho1) (3430000, 0))
  have hQ2 : gAdd (gPow pi70 4) (0, 24010000) = gMul rho2 Q2 := by
    have hsplit : gAdd (gPow pi70 4) (0, 24010000) =
        gAdd (gSub (gPow pi70 4) (s ^ 4, 0)) (gAdd (s ^ 4, 0) (0, 24010000)) := by
      unfold gAdd gSub; apply Prod.ext <;> ring
    rw [hsplit, hpow_diff, hrem_g2, ← gMul_add]
  refine ⟨⟨by dsimp only [pi70, a, gNorm]; ring, rfl⟩,
          ⟨by dsimp only [rho1, rho2, R16, gMul]; apply Prod.ext <;> ring,
           by dsimp only [rho1, R16, gNorm]; ring, hnr2⟩,
          by dsimp only [pi70, a, rho1, gSub, gMul]; apply Prod.ext <;> ring,
          hpi_g2, ⟨Q2, hQ2⟩, ⟨gNorm Q2, by rw [hQ2, hnorm_mul, hnr2]⟩⟩

end B60E_1

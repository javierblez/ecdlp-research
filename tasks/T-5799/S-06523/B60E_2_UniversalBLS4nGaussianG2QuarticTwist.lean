import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B60E_2

def gAdd {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 + y.1, x.2 + y.2)
def gSub {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 - y.1, x.2 - y.2)
def gMul {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def gNorm {R : Type*} [CommRing R] (z : R × R) : R := z.1 ^ 2 + z.2 ^ 2
def gTr {R : Type*} [CommRing R] (z : R × R) : R := 2 * z.1

def gPow {R : Type*} [CommRing R] (z : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => gMul (gPow z n) z

private theorem gPow_sub_scalar_dvd {R : Type*} [CommRing R]
    (z w q : R × R) (c : R) (h : gSub z (c, 0) = gMul w q) :
    ∀ m : ℕ, ∃ Q : R × R, gSub (gPow z m) (c ^ m, 0) = gMul w Q := by
  intro m
  induction m with
  | zero =>
      refine ⟨(0, 0), ?_⟩
      unfold gPow gSub gMul; apply Prod.ext <;> ring
  | succ m ih =>
      obtain ⟨Qm, hQm⟩ := ih
      refine ⟨gAdd (gMul Qm z) (gMul (c ^ m, 0) q), ?_⟩
      have hstep : gSub (gPow z (m + 1)) (c ^ (m + 1), 0) =
          gAdd (gMul (gSub (gPow z m) (c ^ m, 0)) z) (gMul (c ^ m, 0) (gSub z (c, 0))) := by
        have hgp : gPow z (m + 1) = gMul (gPow z m) z := rfl
        rw [hgp, pow_succ]
        unfold gAdd gSub gMul; apply Prod.ext <;> ring
      rw [hstep, hQm, h]
      unfold gAdd gMul; apply Prod.ext <;> ring

/-- Universal `BLS-(4*n)` (`k = 4*n, j = 1728, D = 1`, ALL `s : R` and ALL `n : ℕ`) Exact Gaussian
    Frobenius `G_1`/`G_2` Eigen-Factorization & `G_2` `F_{p^n}` Quartic-Twist Order Divisibility. -/
theorem universal_bls4n_gaussian_g2_quartic_twist {R : Type*} [CommRing R] (s : R) (n : ℕ) :
    let u := 2 * s + 1
    let un := u ^ n
    let R_BLS := un ^ 2 + 1
    let rho1 : R × R := (un, 1)
    let rho2 : R × R := (un, -1)
    let pi : R × R := (s + 1, s * un)
    (gNorm pi = (s + 1) ^ 2 + s ^ 2 * un ^ 2 ∧ gTr pi = u + 1) ∧
    (gMul rho1 rho2 = (R_BLS, 0) ∧ gNorm rho1 = R_BLS ∧ gNorm rho2 = R_BLS) ∧
    (gSub pi (1, 0) = gMul rho2 (0, s) ∧ R_BLS ∣ gNorm (gSub pi (1, 0))) ∧
    (gSub pi (u, 0) = gMul rho1 (0, s)) ∧
    (∃ Q2 : R × R, gAdd (gPow pi n) (0, 1) = gMul rho1 Q2) ∧
    (R_BLS ∣ gNorm (gAdd (gPow pi n) (0, 1))) := by
  dsimp only
  set u := 2 * s + 1
  set un := u ^ n
  set R_BLS := un ^ 2 + 1
  set rho1 : R × R := (un, 1)
  set rho2 : R × R := (un, -1)
  set pi : R × R := (s + 1, s * un)
  have hnorm_mul : ∀ x y : R × R, gNorm (gMul x y) = gNorm x * gNorm y := fun x y => by
    unfold gNorm gMul; ring
  have hnr1 : gNorm rho1 = R_BLS := by dsimp only [rho1, R_BLS, gNorm]; ring
  have hnr2 : gNorm rho2 = R_BLS := by dsimp only [rho2, R_BLS, gNorm]; ring
  have hpi1 : gSub pi (1, 0) = gMul rho2 (0, s) := by
    dsimp only [pi, rho2, gSub, gMul]; apply Prod.ext <;> ring
  have hpi2 : gSub pi (u, 0) = gMul rho1 (0, s) := by
    dsimp only [pi, u, rho1, gSub, gMul]; apply Prod.ext <;> ring
  obtain ⟨Qn, hQn⟩ := gPow_sub_scalar_dvd pi rho1 (0, s) u hpi2 n
  have hQ2 : gAdd (gPow pi n) (0, 1) = gMul rho1 (gAdd Qn (1, 0)) := by
    have hsplit : gAdd (gPow pi n) (0, 1) = gAdd (gSub (gPow pi n) (un, 0)) rho1 := by
      dsimp only [rho1, gAdd, gSub]; apply Prod.ext <;> ring
    rw [hsplit, hQn]
    unfold gAdd gMul; apply Prod.ext <;> ring
  refine ⟨⟨by dsimp only [pi, gNorm]; ring, by dsimp only [pi, u, gTr]; ring⟩,
          ⟨by dsimp only [rho1, rho2, R_BLS, gMul]; apply Prod.ext <;> ring, hnr1, hnr2⟩,
          ⟨hpi1, ⟨gNorm (0, s), by rw [hpi1, hnorm_mul, hnr2]⟩⟩,
          hpi2, ⟨gAdd Qn (1, 0), hQ2⟩, ⟨gNorm (gAdd Qn (1, 0)), by rw [hQ2, hnorm_mul, hnr1]⟩⟩

end B60E_2

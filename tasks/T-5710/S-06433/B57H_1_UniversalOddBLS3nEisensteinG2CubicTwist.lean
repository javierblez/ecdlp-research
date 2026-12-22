import Mathlib.Tactic.Ring

namespace B57H_1

def eAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def eSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
def eMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2
def eTr (z : ℤ × ℤ) : ℤ := 2 * z.1 - z.2

def ePow (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => eMul (ePow z k) z

def eDvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = eMul d q

private theorem eNorm_mul (x y : ℤ × ℤ) : eNorm (eMul x y) = eNorm x * eNorm y := by
  unfold eNorm eMul; ring

private theorem ePow_int (c : ℤ) (k : ℕ) : ePow (c, 0) k = (c ^ k, 0) := by
  induction k with
  | zero => simp [ePow]
  | succ k ih => rw [ePow, ih]; unfold eMul; apply Prod.ext <;> ring

private theorem eDvd_pow_sub (d x y : ℤ × ℤ) (h : eDvd d (eSub x y)) :
    ∀ k : ℕ, eDvd d (eSub (ePow x k) (ePow y k)) := by
  obtain ⟨q, hq⟩ := h
  intro k
  induction k with
  | zero =>
      refine ⟨(0, 0), ?_⟩
      unfold ePow eSub eMul; apply Prod.ext <;> ring
  | succ k ih =>
      obtain ⟨qk, hqk⟩ := ih
      refine ⟨eAdd (eMul qk x) (eMul (ePow y k) q), ?_⟩
      have hid : eSub (eMul (ePow x k) x) (eMul (ePow y k) y) =
          eAdd (eMul (eSub (ePow x k) (ePow y k)) x) (eMul (ePow y k) (eSub x y)) := by
        unfold eAdd eSub eMul; apply Prod.ext <;> ring
      rw [ePow, ePow, hid, hqk, hq]
      unfold eAdd eMul; apply Prod.ext <;> ring

/-- Universal Odd `BLS-(3*n)` (`∀ s : ℤ, ∀ n : ℕ`, `u = 3*s + 1`) Eisenstein Frobenius `G_1`/`G_2`
    Eigen-Factorization & Universal `G_2` Cubic-Twist Order Divisibility `r ∣ #E'_cubic(F_{p^n})`. -/
theorem universal_odd_bls3n_eisenstein_g2_cubic_twist (s : ℤ) (n : ℕ) :
    let u : ℤ := 3 * s + 1
    let r : ℤ := u ^ (2 * n) + u ^ n + 1
    let rho1 : ℤ × ℤ := (u ^ n, -1)
    let rho2 : ℤ × ℤ := (u ^ n + 1, 1)
    let pi : ℤ × ℤ := eAdd (1, 0) (eMul (-s, 0) (eMul (1, 2) rho2))
    (eNorm pi = 3 * s ^ 2 * r + u ∧ eTr pi = u + 1) ∧
    (eMul rho1 rho2 = (r, 0) ∧ eNorm rho1 = r ∧ eNorm rho2 = r) ∧
    (eSub pi (1, 0) = eMul rho2 (eMul (-s, 0) (1, 2)) ∧ eNorm (eSub pi (1, 0)) = 3 * s ^ 2 * r) ∧
    (eSub pi (u, 0) = eMul rho1 (eMul (-s, 0) (1, 2))) ∧
    (eDvd rho1 (eSub (ePow pi n) (0, 1)) ∧ r ∣ eNorm (eSub (ePow pi n) (0, 1))) ∧
    (eDvd rho2 (eSub (ePow pi n) (1, 0)) ∧ r ∣ eNorm (eSub (ePow pi n) (1, 0))) := by
  dsimp only
  set u : ℤ := 3 * s + 1
  set r : ℤ := u ^ (2 * n) + u ^ n + 1
  set rho1 : ℤ × ℤ := (u ^ n, -1)
  set rho2 : ℤ × ℤ := (u ^ n + 1, 1)
  set pi : ℤ × ℤ := eAdd (1, 0) (eMul (-s, 0) (eMul (1, 2) rho2))
  have hr2 : u ^ (2 * n) = (u ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
  have hnorm_r1 : eNorm rho1 = r := by dsimp only [rho1, r, eNorm]; rw [hr2]; ring
  have hnorm_r2 : eNorm rho2 = r := by dsimp only [rho2, r, eNorm]; rw [hr2]; ring
  have hprod : eMul rho1 rho2 = (r, 0) := by
    dsimp only [rho1, rho2, r, eMul]; rw [hr2]; apply Prod.ext <;> ring
  have hpi1 : eSub pi (1, 0) = eMul rho2 (eMul (-s, 0) (1, 2)) := by
    dsimp only [pi, rho2, eSub, eAdd, eMul]; apply Prod.ext <;> ring
  have hpiu : eSub pi (u, 0) = eMul rho1 (eMul (-s, 0) (1, 2)) := by
    dsimp only [pi, rho1, rho2, u, eSub, eAdd, eMul]; apply Prod.ext <;> ring
  have hpnorm : eNorm pi = 3 * s ^ 2 * r + u := by
    dsimp only [pi, rho2, r, u, eNorm, eAdd, eMul]; rw [hr2]; ring
  have hptr : eTr pi = u + 1 := by
    dsimp only [pi, rho2, u, eTr, eAdd, eMul]; ring
  have hg1_ord : eNorm (eSub pi (1, 0)) = 3 * s ^ 2 * r := by
    rw [hpi1, eNorm_mul, hnorm_r2]; unfold eNorm eMul; ring
  have hdvd_g2 : eDvd rho1 (eSub (ePow pi n) (0, 1)) := by
    have hpow := eDvd_pow_sub rho1 pi (u, 0) ⟨eMul (-s, 0) (1, 2), hpiu⟩ n
    rw [ePow_int u n] at hpow
    obtain ⟨q, hq⟩ := hpow
    refine ⟨eAdd q (1, 0), ?_⟩
    have hstep : eSub (ePow pi n) (0, 1) = eAdd (eSub (ePow pi n) (u ^ n, 0)) rho1 := by
      dsimp only [rho1, eAdd, eSub]; apply Prod.ext <;> ring
    rw [hstep, hq]
    unfold eAdd eMul; apply Prod.ext <;> ring
  have hdvd_g1 : eDvd rho2 (eSub (ePow pi n) (1, 0)) := by
    have hpow := eDvd_pow_sub rho2 pi (1, 0) ⟨eMul (-s, 0) (1, 2), hpi1⟩ n
    rw [ePow_int 1 n, one_pow] at hpow
    exact hpow
  refine ⟨⟨hpnorm, hptr⟩, ⟨hprod, hnorm_r1, hnorm_r2⟩, ⟨hpi1, hg1_ord⟩, hpiu, ?_, ?_⟩
  · refine ⟨hdvd_g2, ?_⟩
    obtain ⟨q, hq⟩ := hdvd_g2
    exact ⟨eNorm q, by rw [hq, eNorm_mul, hnorm_r1]⟩
  · refine ⟨hdvd_g1, ?_⟩
    obtain ⟨q, hq⟩ := hdvd_g1
    exact ⟨eNorm q, by rw [hq, eNorm_mul, hnorm_r2]⟩

end B57H_1

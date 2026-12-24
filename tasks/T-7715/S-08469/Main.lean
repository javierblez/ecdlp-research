import Mathlib

open WeierstrassCurve

namespace ECDLP.SilvermanHeight

section Polynomials

variable {R : Type*} [CommRing R]

/-- `Delta0 = 4 a^3 + 27 b^2`. -/
def Delta0 (a b : R) : R := 4 * a ^ 3 + 27 * b ^ 2

/-- Homogeneous degree-4 doubling numerator `F(X,Z)`. -/
def dblF (a b X Z : R) : R :=
  X ^ 4 - 2 * a * X ^ 2 * Z ^ 2 - 8 * b * X * Z ^ 3 + a ^ 2 * Z ^ 4

/-- Homogeneous degree-4 doubling denominator `G(X,Z)`. -/
def dblG (a b X Z : R) : R :=
  4 * Z * (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3)

/-- First degree-3 Bezout cofactor `A1`. -/
def bezA1 (a X Z : R) : R := 12 * X ^ 2 * Z + 16 * a * Z ^ 3

/-- First degree-3 Bezout cofactor `B1`. -/
def bezB1 (a b X Z : R) : R := -3 * X ^ 3 + 5 * a * X * Z ^ 2 + 27 * b * Z ^ 3

/-- Second degree-3 Bezout cofactor `A2`. -/
def bezA2 (a b X Z : R) : R :=
  4 * (4 * X ^ 3 * a ^ 3 + 27 * X ^ 3 * b ^ 2 - X ^ 2 * Z * a ^ 2 * b
    + 3 * X * Z ^ 2 * a ^ 4 + 22 * X * Z ^ 2 * a * b ^ 2
    + 3 * Z ^ 3 * a ^ 3 * b + 24 * Z ^ 3 * b ^ 3)

/-- Second degree-3 Bezout cofactor `B2`. -/
def bezB2 (a b X Z : R) : R :=
  X ^ 3 * a ^ 2 * b + 5 * X ^ 2 * Z * a ^ 4 + 32 * X ^ 2 * Z * a * b ^ 2
    + 26 * X * Z ^ 2 * a ^ 3 * b + 192 * X * Z ^ 2 * b ^ 3
    - 3 * Z ^ 3 * a ^ 5 - 24 * Z ^ 3 * a ^ 2 * b ^ 2

theorem bezout_Z (a b X Z : R) :
    bezA1 a X Z * dblF a b X Z + bezB1 a b X Z * dblG a b X Z =
      4 * Delta0 a b * Z ^ 7 := by
  unfold bezA1 bezB1 dblF dblG Delta0
  ring

theorem bezout_X (a b X Z : R) :
    bezA2 a b X Z * dblF a b X Z + bezB2 a b X Z * dblG a b X Z =
      4 * Delta0 a b * X ^ 7 := by
  unfold bezA2 bezB2 dblF dblG Delta0
  ring

end Polynomials

section Doubling

/-- Generic short Weierstrass curve `y^2 = x^3 + a x + b`. -/
def shortCurve (R : Type*) [CommRing R] (a b : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

lemma shortCurve_negY {K : Type*} [Field K] (a b x y : K) :
    Affine.negY (shortCurve K a b) x y = -y := by
  simp [shortCurve, Affine.negY]

lemma shortCurve_addX_eq {K : Type*} [Field K] [DecidableEq K]
    (a b x1 x2 y1 y2 : K) (hx : x1 ≠ x2) :
    Affine.addX (shortCurve K a b) x1 x2
        (Affine.slope (shortCurve K a b) x1 x2 y1 y2) =
      ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2 := by
  rw [Affine.addX]
  have hsl : Affine.slope (shortCurve K a b) x1 x2 y1 y2 =
      (y2 - y1) / (x2 - x1) := by
    rw [Affine.slope_of_X_ne hx]
    field_simp [sub_ne_zero.mpr hx]
    ring
  rw [hsl]
  simp [shortCurve]

/-- Rational-coordinate doubling formula: for `x = p/q`, `y^2 = x^3 + a x + b`
and `2y ≠ 0`, the short-Weierstrass doubling x-coordinate equals
`F(p,q) / G(p,q)`. -/
theorem doubling_x_eq_F_div_G {K : Type*} [Field K] [DecidableEq K]
    (a b p q x y : K) (hq : q ≠ 0) (hx : x = p / q)
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) (h2y : (2 : K) * y ≠ 0) :
    Affine.addX (shortCurve K a b) x x
        (Affine.slope (shortCurve K a b) x x y y) =
      dblF a b p q / dblG a b p q := by
  have hy : y ≠ 0 := right_ne_zero_of_mul h2y
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    apply h2y
    rw [hz, zero_mul]
  have h4 : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have hne : y ≠ Affine.negY (shortCurve K a b) x y := by
    rw [shortCurve_negY]
    intro h
    apply hy
    have h2y' : (2 : K) * y = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2y').resolve_left h2
  have hslope : Affine.slope (shortCurve K a b) x x y y =
      (3 * x ^ 2 + a) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hne]
    have hden : y - Affine.negY (shortCurve K a b) x y = 2 * y := by
      rw [shortCurve_negY]; ring
    rw [hden]
    simp [shortCurve]
  have hxform : Affine.addX (shortCurve K a b) x x
      (Affine.slope (shortCurve K a b) x x y y) =
      ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x := by
    rw [hslope]
    simp [Affine.addX, shortCurve]
    ring
  rw [hxform]
  have hpoly : p ^ 3 + a * p * q ^ 2 + b * q ^ 3 = q ^ 3 * y ^ 2 := by
    have hy2 : y ^ 2 = (p / q) ^ 3 + a * (p / q) + b := by rw [hcurve, hx]
    rw [hy2]
    field_simp [hq]
  have hG_eq : dblG a b p q = 4 * q ^ 4 * y ^ 2 := by
    unfold dblG
    rw [hpoly]
    ring
  have hG : dblG a b p q ≠ 0 := by
    rw [hG_eq]
    exact mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 4 hq)) (pow_ne_zero 2 hy)
  rw [hG_eq]
  rw [hx]
  unfold dblF
  have hy2' : y ^ 2 = (p ^ 3 + a * p * q ^ 2 + b * q ^ 3) / q ^ 3 := by
    field_simp [hq]
    linear_combination -hpoly
  field_simp [hq, hy, h2, h4]
  rw [hy2']
  field_simp [hq]
  ring

end Doubling

section GcdBound

theorem gcd_dbl_dvd (a b p q : ℤ) (hcop : Int.gcd p q = 1) :
    Int.gcd (dblF a b p q) (dblG a b p q) ∣ (4 * Delta0 a b).natAbs := by
  let f := dblF a b p q
  let g := dblG a b p q
  let d := Int.gcd f g
  let M : ℤ := 4 * Delta0 a b
  have hd_f : (d : ℤ) ∣ f := Int.gcd_dvd_left f g
  have hd_g : (d : ℤ) ∣ g := Int.gcd_dvd_right f g
  have hBezZ := bezout_Z a b p q
  have hBezX := bezout_X a b p q
  have hdq : (d : ℤ) ∣ M * q ^ 7 := by
    have hsum : (d : ℤ) ∣ bezA1 a p q * f + bezB1 a b p q * g :=
      dvd_add (dvd_mul_of_dvd_right hd_f _) (dvd_mul_of_dvd_right hd_g _)
    have heq : bezA1 a p q * f + bezB1 a b p q * g = M * q ^ 7 := by
      simpa [f, g, M, Delta0] using hBezZ
    rwa [heq] at hsum
  have hdp : (d : ℤ) ∣ M * p ^ 7 := by
    have hsum : (d : ℤ) ∣ bezA2 a b p q * f + bezB2 a b p q * g :=
      dvd_add (dvd_mul_of_dvd_right hd_f _) (dvd_mul_of_dvd_right hd_g _)
    have heq : bezA2 a b p q * f + bezB2 a b p q * g = M * p ^ 7 := by
      simpa [f, g, M, Delta0] using hBezX
    rwa [heq] at hsum
  have hdqN : d ∣ (M * q ^ 7).natAbs := by
    rw [← Int.ofNat_dvd]
    exact Int.dvd_natAbs.mpr hdq
  have hdpN : d ∣ (M * p ^ 7).natAbs := by
    rw [← Int.ofNat_dvd]
    exact Int.dvd_natAbs.mpr hdp
  have hcopN : Nat.Coprime q.natAbs p.natAbs := by
    have h' : Nat.gcd q.natAbs p.natAbs = 1 := by
      rw [Nat.gcd_comm]
      simpa [Int.gcd_eq_natAbs] using hcop
    exact Nat.coprime_iff_gcd_eq_one.mpr h'
  have hgcd_pow : Nat.gcd (q.natAbs ^ 7) (p.natAbs ^ 7) = 1 := by
    exact Nat.coprime_iff_gcd_eq_one.mp (hcopN.pow 7 7)
  have hMgcd : Nat.gcd (M * q ^ 7).natAbs (M * p ^ 7).natAbs = M.natAbs := by
    have hMq : (M * q ^ 7).natAbs = M.natAbs * q.natAbs ^ 7 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
    have hMp : (M * p ^ 7).natAbs = M.natAbs * p.natAbs ^ 7 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
    rw [hMq, hMp, Nat.gcd_mul_left, hgcd_pow, Nat.mul_one]
  have hd_gcd : d ∣ Nat.gcd (M * q ^ 7).natAbs (M * p ^ 7).natAbs :=
    Nat.dvd_gcd hdqN hdpN
  rw [hMgcd] at hd_gcd
  simpa [d, M, Delta0] using hd_gcd

end GcdBound

section Height

lemma term_le_pow (c a b p q L H : ℝ) (hc : 0 ≤ c) (ha : |a| ≤ L) (hb : |b| ≤ L)
    (hp : |p| ≤ H) (hq : |q| ≤ H) (hL : 1 ≤ L) (hH : 1 ≤ H)
    (i j k l d : ℕ) (hij : i + j ≤ 5) (hkl : k + l ≤ d) :
    |c * a ^ i * b ^ j * p ^ k * q ^ l| ≤ c * L ^ 5 * H ^ d := by
  have hab : |a| ^ i * |b| ^ j ≤ L ^ 5 := by
    calc
      |a| ^ i * |b| ^ j ≤ L ^ i * L ^ j := by
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg a) ha i)
          (pow_le_pow_left₀ (abs_nonneg b) hb j)
          (pow_nonneg (abs_nonneg b) j) (pow_nonneg (by linarith) i)
      _ = L ^ (i + j) := by rw [← pow_add]
      _ ≤ L ^ 5 := pow_le_pow_right₀ hL (by omega)
  have hpq : |p| ^ k * |q| ^ l ≤ H ^ d := by
    calc
      |p| ^ k * |q| ^ l ≤ H ^ k * H ^ l := by
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg p) hp k)
          (pow_le_pow_left₀ (abs_nonneg q) hq l)
          (pow_nonneg (abs_nonneg q) l) (pow_nonneg (by linarith) k)
      _ = H ^ (k + l) := by rw [← pow_add]
      _ ≤ H ^ d := pow_le_pow_right₀ hH (by omega)
  have hc' : |c| = c := abs_of_nonneg hc
  rw [abs_mul, abs_mul, abs_mul, abs_mul, hc', abs_pow, abs_pow, abs_pow, abs_pow]
  have hA : 0 ≤ |a| ^ i := pow_nonneg (abs_nonneg a) i
  have hB : 0 ≤ |b| ^ j := pow_nonneg (abs_nonneg b) j
  have hP : 0 ≤ |p| ^ k := pow_nonneg (abs_nonneg p) k
  have hQ : 0 ≤ |q| ^ l := pow_nonneg (abs_nonneg q) l
  have hL5 : 0 ≤ L ^ 5 := pow_nonneg (by linarith) 5
  have hHd : 0 ≤ H ^ d := pow_nonneg (by linarith) d
  calc
    c * |a| ^ i * |b| ^ j * |p| ^ k * |q| ^ l
        = c * (|a| ^ i * |b| ^ j) * (|p| ^ k * |q| ^ l) := by ring
    _ ≤ c * L ^ 5 * H ^ d := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hab hc) hpq
        (mul_nonneg hP hQ) (mul_nonneg hc hL5)

noncomputable def height (p q : ℤ) : ℝ := max |(p : ℝ)| |(q : ℝ)|

noncomputable def heightL (a b : ℤ) : ℝ := 1 + |(a : ℝ)| + |(b : ℝ)|

noncomputable def dblHeight (a b p q : ℤ) : ℝ :=
  max |((dblF a b p q : ℤ) : ℝ)| |((dblG a b p q : ℤ) : ℝ)| /
    (Int.gcd (dblF a b p q) (dblG a b p q) : ℝ)

noncomputable def C_up (a b : ℤ) : ℝ := 12 * (heightL a b) ^ 5

noncomputable def C_low (a b : ℤ) : ℝ := 1401 * (heightL a b) ^ 5

lemma cast_dblF (a b p q : ℤ) :
    ((dblF a b p q : ℤ) : ℝ) = dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) := by
  unfold dblF
  push_cast
  ring

lemma cast_dblG (a b p q : ℤ) :
    ((dblG a b p q : ℤ) : ℝ) = dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) := by
  unfold dblG
  push_cast
  ring

lemma cast_bezA2 (a b p q : ℤ) :
    ((bezA2 a b p q : ℤ) : ℝ) = bezA2 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) := by
  unfold bezA2
  push_cast
  ring

lemma cast_bezB2 (a b p q : ℤ) :
    ((bezB2 a b p q : ℤ) : ℝ) = bezB2 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) := by
  unfold bezB2
  push_cast
  ring

lemma cast_Delta0 (a b : ℤ) :
    ((Delta0 a b : ℤ) : ℝ) = Delta0 (a : ℝ) (b : ℝ) := by
  unfold Delta0
  push_cast
  ring

lemma heightL_ge_one (a b : ℤ) : 1 ≤ heightL a b := by
  unfold heightL
  have := abs_nonneg (a : ℝ)
  have := abs_nonneg (b : ℝ)
  linarith

lemma heightL_nonneg (a b : ℤ) : 0 ≤ heightL a b :=
  le_trans (by norm_num) (heightL_ge_one a b)

lemma abs_cast_a_le_heightL (a b : ℤ) : |(a : ℝ)| ≤ heightL a b := by
  unfold heightL
  have := abs_nonneg (b : ℝ)
  linarith

lemma abs_cast_b_le_heightL (a b : ℤ) : |(b : ℝ)| ≤ heightL a b := by
  unfold heightL
  have := abs_nonneg (a : ℝ)
  linarith

lemma abs_p_le_height (p q : ℤ) : |(p : ℝ)| ≤ height p q := le_max_left _ _

lemma abs_q_le_height (p q : ℤ) : |(q : ℝ)| ≤ height p q := le_max_right _ _

lemma dblF_bound (a b p q : ℤ) (hH : 1 ≤ height p q) :
    |dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| ≤ 12 * (heightL a b) ^ 5 * (height p q) ^ 4 := by
  set L := heightL a b
  set H := height p q
  have ha : |(a : ℝ)| ≤ L := abs_cast_a_le_heightL a b
  have hb : |(b : ℝ)| ≤ L := abs_cast_b_le_heightL a b
  have hp : |(p : ℝ)| ≤ H := abs_p_le_height p q
  have hq : |(q : ℝ)| ≤ H := abs_q_le_height p q
  have hL : 1 ≤ L := heightL_ge_one a b
  unfold dblF
  have h1 : |(p : ℝ) ^ 4| ≤ L ^ 5 * H ^ 4 := by
    have := term_le_pow 1 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 0 4 0 4 (by norm_num) (by norm_num)
    simpa using this
  have h2 : |2 * (a : ℝ) * (p : ℝ) ^ 2 * (q : ℝ) ^ 2| ≤ 2 * L ^ 5 * H ^ 4 := by
    have := term_le_pow 2 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 1 0 2 2 4 (by norm_num) (by norm_num)
    simpa [mul_assoc] using this
  have h3 : |8 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 3| ≤ 8 * L ^ 5 * H ^ 4 := by
    have := term_le_pow 8 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 1 1 3 4 (by norm_num) (by norm_num)
    simpa [mul_assoc] using this
  have h4 : |(a : ℝ) ^ 2 * (q : ℝ) ^ 4| ≤ 1 * L ^ 5 * H ^ 4 := by
    have := term_le_pow 1 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 2 0 0 4 4 (by norm_num) (by norm_num)
    simpa using this
  calc
    |(p : ℝ) ^ 4 - 2 * (a : ℝ) * (p : ℝ) ^ 2 * (q : ℝ) ^ 2
        - 8 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 3 + (a : ℝ) ^ 2 * (q : ℝ) ^ 4|
        ≤ |(p : ℝ) ^ 4 - 2 * (a : ℝ) * (p : ℝ) ^ 2 * (q : ℝ) ^ 2|
            + |8 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 3| + |(a : ℝ) ^ 2 * (q : ℝ) ^ 4| := by
          have h := abs_add_le ((p : ℝ) ^ 4 - 2 * (a : ℝ) * (p : ℝ) ^ 2 * (q : ℝ) ^ 2
            - 8 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 3) ((a : ℝ) ^ 2 * (q : ℝ) ^ 4)
          have h' := abs_sub ((p : ℝ) ^ 4 - 2 * (a : ℝ) * (p : ℝ) ^ 2 * (q : ℝ) ^ 2)
            (8 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 3)
          linarith
    _ ≤ (|(p : ℝ) ^ 4| + |2 * (a : ℝ) * (p : ℝ) ^ 2 * (q : ℝ) ^ 2|)
          + |8 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 3| + |(a : ℝ) ^ 2 * (q : ℝ) ^ 4| := by
          have h := abs_sub ((p : ℝ) ^ 4) (2 * (a : ℝ) * (p : ℝ) ^ 2 * (q : ℝ) ^ 2)
          linarith
    _ ≤ 12 * L ^ 5 * H ^ 4 := by
          nlinarith [h1, h2, h3, h4, pow_nonneg (by linarith : 0 ≤ L) 5,
            pow_nonneg (by linarith : 0 ≤ H) 4]

lemma dblG_bound (a b p q : ℤ) (hH : 1 ≤ height p q) :
    |dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| ≤ 12 * (heightL a b) ^ 5 * (height p q) ^ 4 := by
  set L := heightL a b
  set H := height p q
  have ha : |(a : ℝ)| ≤ L := abs_cast_a_le_heightL a b
  have hb : |(b : ℝ)| ≤ L := abs_cast_b_le_heightL a b
  have hp : |(p : ℝ)| ≤ H := abs_p_le_height p q
  have hq : |(q : ℝ)| ≤ H := abs_q_le_height p q
  have hL : 1 ≤ L := heightL_ge_one a b
  unfold dblG
  rw [show 4 * (q : ℝ) * ((p : ℝ) ^ 3 + (a : ℝ) * (p : ℝ) * (q : ℝ) ^ 2 + (b : ℝ) * (q : ℝ) ^ 3) =
      4 * (p : ℝ) ^ 3 * (q : ℝ) + 4 * (a : ℝ) * (p : ℝ) * (q : ℝ) ^ 3
        + 4 * (b : ℝ) * (q : ℝ) ^ 4 by ring]
  have h1 : |4 * (p : ℝ) ^ 3 * (q : ℝ)| ≤ 4 * L ^ 5 * H ^ 4 := by
    have := term_le_pow 4 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 0 3 1 4 (by norm_num) (by norm_num)
    simpa [mul_assoc] using this
  have h2 : |4 * (a : ℝ) * (p : ℝ) * (q : ℝ) ^ 3| ≤ 4 * L ^ 5 * H ^ 4 := by
    have := term_le_pow 4 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 1 0 1 3 4 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h3 : |4 * (b : ℝ) * (q : ℝ) ^ 4| ≤ 4 * L ^ 5 * H ^ 4 := by
    have := term_le_pow 4 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 1 0 4 4 (by norm_num) (by norm_num)
    simpa [mul_assoc] using this
  calc
    |4 * (p : ℝ) ^ 3 * (q : ℝ) + 4 * (a : ℝ) * (p : ℝ) * (q : ℝ) ^ 3 + 4 * (b : ℝ) * (q : ℝ) ^ 4|
        ≤ |4 * (p : ℝ) ^ 3 * (q : ℝ) + 4 * (a : ℝ) * (p : ℝ) * (q : ℝ) ^ 3|
            + |4 * (b : ℝ) * (q : ℝ) ^ 4| := abs_add_le _ _
    _ ≤ |4 * (p : ℝ) ^ 3 * (q : ℝ)| + |4 * (a : ℝ) * (p : ℝ) * (q : ℝ) ^ 3|
          + |4 * (b : ℝ) * (q : ℝ) ^ 4| := by
          have := abs_add_le (4 * (p : ℝ) ^ 3 * (q : ℝ)) (4 * (a : ℝ) * (p : ℝ) * (q : ℝ) ^ 3)
          linarith
    _ ≤ 12 * L ^ 5 * H ^ 4 := by nlinarith [h1, h2, h3]

lemma bezA2_bound (a b p q : ℤ) (hH : 1 ≤ height p q) :
    |bezA2 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| ≤ 700 * (heightL a b) ^ 5 * (height p q) ^ 3 := by
  set L := heightL a b
  set H := height p q
  have ha : |(a : ℝ)| ≤ L := abs_cast_a_le_heightL a b
  have hb : |(b : ℝ)| ≤ L := abs_cast_b_le_heightL a b
  have hp : |(p : ℝ)| ≤ H := abs_p_le_height p q
  have hq : |(q : ℝ)| ≤ H := abs_q_le_height p q
  have hL : 1 ≤ L := heightL_ge_one a b
  unfold bezA2
  rw [show 4 * (4 * (p : ℝ) ^ 3 * (a : ℝ) ^ 3 + 27 * (p : ℝ) ^ 3 * (b : ℝ) ^ 2
      - (p : ℝ) ^ 2 * (q : ℝ) * (a : ℝ) ^ 2 * (b : ℝ)
      + 3 * (p : ℝ) * (q : ℝ) ^ 2 * (a : ℝ) ^ 4
      + 22 * (p : ℝ) * (q : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) ^ 2
      + 3 * (q : ℝ) ^ 3 * (a : ℝ) ^ 3 * (b : ℝ)
      + 24 * (q : ℝ) ^ 3 * (b : ℝ) ^ 3) =
      16 * (a : ℝ) ^ 3 * (p : ℝ) ^ 3 + 108 * (b : ℝ) ^ 2 * (p : ℝ) ^ 3
        + (-(4 * (a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 2 * (q : ℝ)))
        + 12 * (a : ℝ) ^ 4 * (p : ℝ) * (q : ℝ) ^ 2
        + 88 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) * (q : ℝ) ^ 2
        + 12 * (a : ℝ) ^ 3 * (b : ℝ) * (q : ℝ) ^ 3
        + 96 * (b : ℝ) ^ 3 * (q : ℝ) ^ 3 by ring]
  have h1 : |16 * (a : ℝ) ^ 3 * (p : ℝ) ^ 3| ≤ 16 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 16 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 3 0 3 0 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h2 : |108 * (b : ℝ) ^ 2 * (p : ℝ) ^ 3| ≤ 108 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 108 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 2 3 0 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h3 : |-(4 * (a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 2 * (q : ℝ))| ≤ 4 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 4 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 2 1 2 1 3 (by norm_num) (by norm_num)
    rw [abs_neg]
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h4 : |12 * (a : ℝ) ^ 4 * (p : ℝ) * (q : ℝ) ^ 2| ≤ 12 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 12 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 4 0 1 2 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h5 : |88 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) * (q : ℝ) ^ 2| ≤ 88 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 88 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 1 2 1 2 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h6 : |12 * (a : ℝ) ^ 3 * (b : ℝ) * (q : ℝ) ^ 3| ≤ 12 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 12 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 3 1 0 3 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h7 : |96 * (b : ℝ) ^ 3 * (q : ℝ) ^ 3| ≤ 96 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 96 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 3 0 3 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have hL5 : 0 ≤ L ^ 5 := pow_nonneg (by linarith) 5
  have hH3 : 0 ≤ H ^ 3 := pow_nonneg (by linarith) 3
  have hsum : 16 + 108 + 4 + 12 + 88 + 12 + 96 = 336 := by norm_num
  have t1' := abs_add_le (16 * (a : ℝ) ^ 3 * (p : ℝ) ^ 3
      + 108 * (b : ℝ) ^ 2 * (p : ℝ) ^ 3
      + -(4 * (a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 2 * (q : ℝ))
      + 12 * (a : ℝ) ^ 4 * (p : ℝ) * (q : ℝ) ^ 2
      + 88 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) * (q : ℝ) ^ 2
      + 12 * (a : ℝ) ^ 3 * (b : ℝ) * (q : ℝ) ^ 3)
      (96 * (b : ℝ) ^ 3 * (q : ℝ) ^ 3)
  have t2 := abs_add_le (16 * (a : ℝ) ^ 3 * (p : ℝ) ^ 3
      + 108 * (b : ℝ) ^ 2 * (p : ℝ) ^ 3
      + -(4 * (a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 2 * (q : ℝ))
      + 12 * (a : ℝ) ^ 4 * (p : ℝ) * (q : ℝ) ^ 2
      + 88 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) * (q : ℝ) ^ 2)
      (12 * (a : ℝ) ^ 3 * (b : ℝ) * (q : ℝ) ^ 3)
  have t3 := abs_add_le (16 * (a : ℝ) ^ 3 * (p : ℝ) ^ 3
      + 108 * (b : ℝ) ^ 2 * (p : ℝ) ^ 3
      + -(4 * (a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 2 * (q : ℝ))
      + 12 * (a : ℝ) ^ 4 * (p : ℝ) * (q : ℝ) ^ 2)
      (88 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) * (q : ℝ) ^ 2)
  have t4 := abs_add_le (16 * (a : ℝ) ^ 3 * (p : ℝ) ^ 3
      + 108 * (b : ℝ) ^ 2 * (p : ℝ) ^ 3
      + -(4 * (a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 2 * (q : ℝ)))
      (12 * (a : ℝ) ^ 4 * (p : ℝ) * (q : ℝ) ^ 2)
  have t5 := abs_add_le (16 * (a : ℝ) ^ 3 * (p : ℝ) ^ 3
      + 108 * (b : ℝ) ^ 2 * (p : ℝ) ^ 3)
      (-(4 * (a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 2 * (q : ℝ)))
  have t6 := abs_add_le (16 * (a : ℝ) ^ 3 * (p : ℝ) ^ 3)
      (108 * (b : ℝ) ^ 2 * (p : ℝ) ^ 3)
  nlinarith [t1', t2, t3, t4, t5, t6, h1, h2, h3, h4, h5, h6, h7, hsum, hL5, hH3]

lemma bezB2_bound (a b p q : ℤ) (hH : 1 ≤ height p q) :
    |bezB2 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| ≤ 700 * (heightL a b) ^ 5 * (height p q) ^ 3 := by
  set L := heightL a b
  set H := height p q
  have ha : |(a : ℝ)| ≤ L := abs_cast_a_le_heightL a b
  have hb : |(b : ℝ)| ≤ L := abs_cast_b_le_heightL a b
  have hp : |(p : ℝ)| ≤ H := abs_p_le_height p q
  have hq : |(q : ℝ)| ≤ H := abs_q_le_height p q
  have hL : 1 ≤ L := heightL_ge_one a b
  unfold bezB2
  rw [show (p : ℝ) ^ 3 * (a : ℝ) ^ 2 * (b : ℝ)
      + 5 * (p : ℝ) ^ 2 * (q : ℝ) * (a : ℝ) ^ 4
      + 32 * (p : ℝ) ^ 2 * (q : ℝ) * (a : ℝ) * (b : ℝ) ^ 2
      + 26 * (p : ℝ) * (q : ℝ) ^ 2 * (a : ℝ) ^ 3 * (b : ℝ)
      + 192 * (p : ℝ) * (q : ℝ) ^ 2 * (b : ℝ) ^ 3
      - 3 * (q : ℝ) ^ 3 * (a : ℝ) ^ 5
      - 24 * (q : ℝ) ^ 3 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 =
      ((a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 3)
      + (5 * (a : ℝ) ^ 4 * (p : ℝ) ^ 2 * (q : ℝ))
      + (32 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) ^ 2 * (q : ℝ))
      + (26 * (a : ℝ) ^ 3 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 2)
      + (192 * (b : ℝ) ^ 3 * (p : ℝ) * (q : ℝ) ^ 2)
      + (-(3 * (a : ℝ) ^ 5 * (q : ℝ) ^ 3))
      + (-(24 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * (q : ℝ) ^ 3)) by ring]
  have h1 : |(a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 3| ≤ 1 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 1 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 2 1 3 0 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h2 : |5 * (a : ℝ) ^ 4 * (p : ℝ) ^ 2 * (q : ℝ)| ≤ 5 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 5 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 4 0 2 1 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h3 : |32 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) ^ 2 * (q : ℝ)| ≤ 32 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 32 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 1 2 2 1 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h4 : |26 * (a : ℝ) ^ 3 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 2| ≤ 26 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 26 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 3 1 1 2 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h5 : |192 * (b : ℝ) ^ 3 * (p : ℝ) * (q : ℝ) ^ 2| ≤ 192 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 192 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 3 1 2 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h6 : |-(3 * (a : ℝ) ^ 5 * (q : ℝ) ^ 3)| ≤ 3 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 3 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 5 0 0 3 3 (by norm_num) (by norm_num)
    rw [abs_neg]
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h7 : |-(24 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * (q : ℝ) ^ 3)| ≤ 24 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 24 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 2 2 0 3 3 (by norm_num) (by norm_num)
    rw [abs_neg]
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have hL5 : 0 ≤ L ^ 5 := pow_nonneg (by linarith) 5
  have hH3 : 0 ≤ H ^ 3 := pow_nonneg (by linarith) 3
  have hsum : 1 + 5 + 32 + 26 + 192 + 3 + 24 = 283 := by norm_num
  have t1 := abs_add_le ((a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 3
      + 5 * (a : ℝ) ^ 4 * (p : ℝ) ^ 2 * (q : ℝ)
      + 32 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) ^ 2 * (q : ℝ)
      + 26 * (a : ℝ) ^ 3 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 2
      + 192 * (b : ℝ) ^ 3 * (p : ℝ) * (q : ℝ) ^ 2
      + -(3 * (a : ℝ) ^ 5 * (q : ℝ) ^ 3))
      (-(24 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * (q : ℝ) ^ 3))
  have t2 := abs_add_le ((a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 3
      + 5 * (a : ℝ) ^ 4 * (p : ℝ) ^ 2 * (q : ℝ)
      + 32 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) ^ 2 * (q : ℝ)
      + 26 * (a : ℝ) ^ 3 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 2
      + 192 * (b : ℝ) ^ 3 * (p : ℝ) * (q : ℝ) ^ 2)
      (-(3 * (a : ℝ) ^ 5 * (q : ℝ) ^ 3))
  have t3 := abs_add_le ((a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 3
      + 5 * (a : ℝ) ^ 4 * (p : ℝ) ^ 2 * (q : ℝ)
      + 32 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) ^ 2 * (q : ℝ)
      + 26 * (a : ℝ) ^ 3 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 2)
      (192 * (b : ℝ) ^ 3 * (p : ℝ) * (q : ℝ) ^ 2)
  have t4 := abs_add_le ((a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 3
      + 5 * (a : ℝ) ^ 4 * (p : ℝ) ^ 2 * (q : ℝ)
      + 32 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) ^ 2 * (q : ℝ))
      (26 * (a : ℝ) ^ 3 * (b : ℝ) * (p : ℝ) * (q : ℝ) ^ 2)
  have t5 := abs_add_le ((a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 3
      + 5 * (a : ℝ) ^ 4 * (p : ℝ) ^ 2 * (q : ℝ))
      (32 * (a : ℝ) * (b : ℝ) ^ 2 * (p : ℝ) ^ 2 * (q : ℝ))
  have t6 := abs_add_le ((a : ℝ) ^ 2 * (b : ℝ) * (p : ℝ) ^ 3)
      (5 * (a : ℝ) ^ 4 * (p : ℝ) ^ 2 * (q : ℝ))
  nlinarith [t1, t2, t3, t4, t5, t6, h1, h2, h3, h4, h5, h6, h7, hsum, hL5, hH3]

lemma height_ge_one_of_gcd_eq_one {p q : ℤ} (hcop : Int.gcd p q = 1) :
    1 ≤ height p q := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hp, hq⟩
    subst hp
    subst hq
    simp [Int.gcd] at hcop
  rcases hne with hp | hq
  · have h1 : (1 : ℤ) ≤ |p| := Int.one_le_abs hp
    have h1R : (1 : ℝ) ≤ |(p : ℝ)| := by
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|p| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using hcast
    exact le_trans h1R (abs_p_le_height p q)
  · have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
    have h1R : (1 : ℝ) ≤ |(q : ℝ)| := by
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|q| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using hcast
    exact le_trans h1R (abs_q_le_height p q)

lemma dblF_or_dblG_ne_zero {a b p q : ℤ} (hDelta : Delta0 a b ≠ 0)
    (hcop : Int.gcd p q = 1) :
    dblF a b p q ≠ 0 ∨ dblG a b p q ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨hf, hg⟩
  have hM : (4 : ℤ) * Delta0 a b ≠ 0 := mul_ne_zero (by norm_num) hDelta
  have hBezX := bezout_X a b p q
  rw [hf, hg] at hBezX
  simp only [mul_zero, add_zero] at hBezX
  have hp7 : p ^ 7 = 0 := (mul_eq_zero.mp hBezX.symm).resolve_left hM
  have hp : p = 0 := eq_zero_of_pow_eq_zero hp7
  have hBezZ := bezout_Z a b p q
  rw [hf, hg] at hBezZ
  simp only [mul_zero, add_zero] at hBezZ
  have hq7 : q ^ 7 = 0 := (mul_eq_zero.mp hBezZ.symm).resolve_left hM
  have hq : q = 0 := eq_zero_of_pow_eq_zero hq7
  rw [hp, hq] at hcop
  norm_num [Int.gcd] at hcop

lemma gcd_dbl_pos {a b p q : ℤ} (hDelta : Delta0 a b ≠ 0)
    (hcop : Int.gcd p q = 1) :
    0 < Int.gcd (dblF a b p q) (dblG a b p q) := by
  have hne := dblF_or_dblG_ne_zero hDelta hcop
  rw [Int.gcd_eq_natAbs]
  rcases hne with hf | hg
  · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hf)
  · rw [Nat.gcd_comm]
    exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hg)

lemma cast_bezout_X (a b p q : ℤ) :
    bezA2 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) * dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)
        + bezB2 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) * dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) =
      4 * Delta0 (a : ℝ) (b : ℝ) * (p : ℝ) ^ 7 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (bezout_X a b p q)
  push_cast at h
  rwa [cast_bezA2, cast_bezB2, cast_dblF, cast_dblG, cast_Delta0] at h

lemma cast_bezout_Z (a b p q : ℤ) :
    bezA1 (a : ℝ) (p : ℝ) (q : ℝ) * dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)
        + bezB1 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) * dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) =
      4 * Delta0 (a : ℝ) (b : ℝ) * (q : ℝ) ^ 7 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (bezout_Z a b p q)
  push_cast at h
  -- casts of A1/B1 definitions
  have hA1 : ((bezA1 a p q : ℤ) : ℝ) = bezA1 (a : ℝ) (p : ℝ) (q : ℝ) := by
    unfold bezA1; push_cast; ring
  have hB1 : ((bezB1 a b p q : ℤ) : ℝ) = bezB1 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) := by
    unfold bezB1; push_cast; ring
  rwa [hA1, hB1, cast_dblF, cast_dblG, cast_Delta0] at h

lemma bezA1_bound (a b p q : ℤ) (hH : 1 ≤ height p q) :
    |bezA1 (a : ℝ) (p : ℝ) (q : ℝ)| ≤ 700 * (heightL a b) ^ 5 * (height p q) ^ 3 := by
  set L := heightL a b
  set H := height p q
  have ha : |(a : ℝ)| ≤ L := abs_cast_a_le_heightL a b
  have hb : |(b : ℝ)| ≤ L := abs_cast_b_le_heightL a b
  have hp : |(p : ℝ)| ≤ H := abs_p_le_height p q
  have hq : |(q : ℝ)| ≤ H := abs_q_le_height p q
  have hL : 1 ≤ L := heightL_ge_one a b
  unfold bezA1
  rw [show 12 * (p : ℝ) ^ 2 * (q : ℝ) + 16 * (a : ℝ) * (q : ℝ) ^ 3 =
      12 * (a ^ 0 * b ^ 0 * p ^ 2 * q ^ 1) + 16 * (a ^ 1 * b ^ 0 * p ^ 0 * q ^ 3) by ring]
  have h1 : |12 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (p : ℝ) ^ 2 * (q : ℝ) ^ 1)| ≤
      12 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 12 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 0 2 1 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h2 : |16 * ((a : ℝ) ^ 1 * (b : ℝ) ^ 0 * (p : ℝ) ^ 0 * (q : ℝ) ^ 3)| ≤
      16 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 16 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 1 0 0 3 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  calc
    |12 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (p : ℝ) ^ 2 * (q : ℝ) ^ 1)
        + 16 * ((a : ℝ) ^ 1 * (b : ℝ) ^ 0 * (p : ℝ) ^ 0 * (q : ℝ) ^ 3)|
        ≤ |12 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (p : ℝ) ^ 2 * (q : ℝ) ^ 1)|
          + |16 * ((a : ℝ) ^ 1 * (b : ℝ) ^ 0 * (p : ℝ) ^ 0 * (q : ℝ) ^ 3)| := abs_add_le _ _
    _ ≤ 700 * L ^ 5 * H ^ 3 := by
      have hL5 : 0 ≤ L ^ 5 := pow_nonneg (by linarith) 5
      have hH3 : 0 ≤ H ^ 3 := pow_nonneg (by linarith) 3
      nlinarith [h1, h2, hL5, hH3]

lemma bezB1_bound (a b p q : ℤ) (hH : 1 ≤ height p q) :
    |bezB1 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| ≤ 700 * (heightL a b) ^ 5 * (height p q) ^ 3 := by
  set L := heightL a b
  set H := height p q
  have ha : |(a : ℝ)| ≤ L := abs_cast_a_le_heightL a b
  have hb : |(b : ℝ)| ≤ L := abs_cast_b_le_heightL a b
  have hp : |(p : ℝ)| ≤ H := abs_p_le_height p q
  have hq : |(q : ℝ)| ≤ H := abs_q_le_height p q
  have hL : 1 ≤ L := heightL_ge_one a b
  unfold bezB1
  rw [show -3 * (p : ℝ) ^ 3 + 5 * (a : ℝ) * (p : ℝ) * (q : ℝ) ^ 2
      + 27 * (b : ℝ) * (q : ℝ) ^ 3 =
      (-(3 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (p : ℝ) ^ 3 * (q : ℝ) ^ 0)))
      + 5 * ((a : ℝ) ^ 1 * (b : ℝ) ^ 0 * (p : ℝ) ^ 1 * (q : ℝ) ^ 2)
      + 27 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 1 * (p : ℝ) ^ 0 * (q : ℝ) ^ 3) by ring]
  have h1 : |-(3 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (p : ℝ) ^ 3 * (q : ℝ) ^ 0))| ≤
      3 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 3 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 0 3 0 3 (by norm_num) (by norm_num)
    rw [abs_neg]
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h2 : |5 * ((a : ℝ) ^ 1 * (b : ℝ) ^ 0 * (p : ℝ) ^ 1 * (q : ℝ) ^ 2)| ≤
      5 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 5 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 1 0 1 2 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have h3 : |27 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 1 * (p : ℝ) ^ 0 * (q : ℝ) ^ 3)| ≤
      27 * L ^ 5 * H ^ 3 := by
    have := term_le_pow 27 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) L H (by norm_num) ha hb hp hq hL hH 0 1 0 3 3 (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  calc
    |-(3 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (p : ℝ) ^ 3 * (q : ℝ) ^ 0))
        + 5 * ((a : ℝ) ^ 1 * (b : ℝ) ^ 0 * (p : ℝ) ^ 1 * (q : ℝ) ^ 2)
        + 27 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 1 * (p : ℝ) ^ 0 * (q : ℝ) ^ 3)|
        ≤ |-(3 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (p : ℝ) ^ 3 * (q : ℝ) ^ 0))|
          + |5 * ((a : ℝ) ^ 1 * (b : ℝ) ^ 0 * (p : ℝ) ^ 1 * (q : ℝ) ^ 2)|
          + |27 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 1 * (p : ℝ) ^ 0 * (q : ℝ) ^ 3)| := by
            have t1 := abs_add_le (-(3 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (p : ℝ) ^ 3 * (q : ℝ) ^ 0))
              + 5 * ((a : ℝ) ^ 1 * (b : ℝ) ^ 0 * (p : ℝ) ^ 1 * (q : ℝ) ^ 2))
              (27 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 1 * (p : ℝ) ^ 0 * (q : ℝ) ^ 3))
            have t2 := abs_add_le (-(3 * ((a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (p : ℝ) ^ 3 * (q : ℝ) ^ 0)))
              (5 * ((a : ℝ) ^ 1 * (b : ℝ) ^ 0 * (p : ℝ) ^ 1 * (q : ℝ) ^ 2))
            linarith
    _ ≤ 700 * L ^ 5 * H ^ 3 := by
      have hL5 : 0 ≤ L ^ 5 := pow_nonneg (by linarith) 5
      have hH3 : 0 ≤ H ^ 3 := pow_nonneg (by linarith) 3
      nlinarith [h1, h2, h3, hL5, hH3]

lemma bezout_abs_bound_general (a b p q r : ℤ) (A B : ℝ)
    (hDelta : Delta0 a b ≠ 0)
    (hH1 : 1 ≤ height p q) (hr : height p q = |(r : ℝ)|)
    (hAb : |A| ≤ 700 * (heightL a b) ^ 5 * (height p q) ^ 3)
    (hBb : |B| ≤ 700 * (heightL a b) ^ 5 * (height p q) ^ 3)
    (hbez : A * dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)
        + B * dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ) =
      4 * Delta0 (a : ℝ) (b : ℝ) * (r : ℝ) ^ 7) :
    4 * |Delta0 (a : ℝ) (b : ℝ)| * (height p q) ^ 4 ≤
      1400 * (heightL a b) ^ 5 *
        max |dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
          |dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| := by
  set L := heightL a b
  set H := height p q
  set M := max |dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
    |dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
  set D := |Delta0 (a : ℝ) (b : ℝ)|
  have hL1 : 1 ≤ L := heightL_ge_one a b
  have hL5pos : 0 < L ^ 5 := pow_pos (lt_of_lt_of_le zero_lt_one hL1) 5
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hH3pos : 0 < H ^ 3 := pow_pos hHpos 3
  have hDeltaR : Delta0 (a : ℝ) (b : ℝ) ≠ 0 := by
    have hc : ((Delta0 a b : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDelta
    rwa [cast_Delta0] at hc
  have hDpos : 0 < D := abs_pos.mpr hDeltaR
  have hMnonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hF_le : |dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| ≤ M := le_max_left _ _
  have hG_le : |dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| ≤ M := le_max_right _ _
  have hAB : |A| + |B| ≤ 1400 * L ^ 5 * H ^ 3 := by
    linarith
  have hprod : |A * dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)
        + B * dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| ≤
      (|A| + |B|) * M := by
    calc
      |A * dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)
          + B * dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
          ≤ |A * dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
            + |B * dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| := abs_add_le _ _
      _ = |A| * |dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
          + |B| * |dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ |A| * M + |B| * M := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hF_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hG_le (abs_nonneg _))
      _ = (|A| + |B|) * M := by ring
  have hprod2 : (|A| + |B|) * M ≤ 1400 * L ^ 5 * H ^ 3 * M := by
    exact mul_le_mul_of_nonneg_right hAB hMnonneg
  have hleft_eq :
      |4 * Delta0 (a : ℝ) (b : ℝ) * (r : ℝ) ^ 7| = 4 * D * H ^ 7 := by
    rw [abs_mul, abs_mul, abs_pow, hr]
    have h4 : |(4 : ℝ)| = 4 := by norm_num
    rw [h4]
  have hbig : 4 * D * H ^ 7 ≤ 1400 * L ^ 5 * H ^ 3 * M := by
    have := hprod
    rw [hbez, hleft_eq] at this
    exact le_trans this hprod2
  have hbig' : (4 * D * H ^ 4) * H ^ 3 ≤ (1400 * L ^ 5 * M) * H ^ 3 := by
    have h1 : 4 * D * H ^ 7 = (4 * D * H ^ 4) * H ^ 3 := by ring
    have h2 : 1400 * L ^ 5 * H ^ 3 * M = (1400 * L ^ 5 * M) * H ^ 3 := by ring
    rwa [h1, h2] at hbig
  exact le_of_mul_le_mul_right hbig' hH3pos

theorem dblHeight_le_C_up (a b p q : ℤ) (hDelta : Delta0 a b ≠ 0)
    (hcop : Int.gcd p q = 1) :
    dblHeight a b p q ≤ C_up a b * (height p q) ^ 4 := by
  set L := heightL a b
  set H := height p q
  set M := max |dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
    |dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
  set g : ℝ := (Int.gcd (dblF a b p q) (dblG a b p q) : ℝ)
  have hH1 : 1 ≤ H := height_ge_one_of_gcd_eq_one hcop
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hgpos_nat := gcd_dbl_pos hDelta hcop
  have hgdef : g = (Int.gcd (dblF a b p q) (dblG a b p q) : ℝ) := rfl
  have hgpos : 0 < g := by
    rw [hgdef]
    exact_mod_cast hgpos_nat
  have hgge1 : 1 ≤ g := by
    rw [hgdef]
    have h1 : 1 ≤ Int.gcd (dblF a b p q) (dblG a b p q) := Nat.succ_le_of_lt hgpos_nat
    exact_mod_cast h1
  have hMle : M ≤ C_up a b * H ^ 4 := by
    apply max_le
    · exact dblF_bound a b p q hH1
    · exact dblG_bound a b p q hH1
  have hL1 : 1 ≤ L := heightL_ge_one a b
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hCpos : 0 < C_up a b := by
    unfold C_up
    exact mul_pos (by norm_num) (pow_pos hLpos 5)
  have hCnonneg : 0 ≤ C_up a b * H ^ 4 :=
    mul_nonneg (le_of_lt hCpos) (pow_nonneg (le_of_lt hHpos) 4)
  unfold dblHeight
  rw [cast_dblF, cast_dblG]
  change M / g ≤ C_up a b * H ^ 4
  rw [div_le_iff₀ hgpos]
  calc
    M ≤ C_up a b * H ^ 4 := hMle
    _ = C_up a b * H ^ 4 * 1 := by ring
    _ ≤ C_up a b * H ^ 4 * g := mul_le_mul_of_nonneg_left hgge1 hCnonneg

theorem height_four_le_C_low (a b p q : ℤ) (hDelta : Delta0 a b ≠ 0)
    (hcop : Int.gcd p q = 1) :
    (height p q) ^ 4 ≤ C_low a b * dblHeight a b p q := by
  set L := heightL a b
  set H := height p q
  set M := max |dblF (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
    |dblG (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)|
  set g : ℝ := (Int.gcd (dblF a b p q) (dblG a b p q) : ℝ)
  have hH1 : 1 ≤ H := height_ge_one_of_gcd_eq_one hcop
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hH4pos : 0 < H ^ 4 := pow_pos hHpos 4
  have hL1 : 1 ≤ L := heightL_ge_one a b
  have hL5pos : 0 < L ^ 5 := pow_pos (lt_of_lt_of_le zero_lt_one hL1) 5
  have hL5nonneg : 0 ≤ L ^ 5 := le_of_lt hL5pos
  have hgpos_nat := gcd_dbl_pos hDelta hcop
  have hgdef : g = (Int.gcd (dblF a b p q) (dblG a b p q) : ℝ) := rfl
  have hgpos : 0 < g := by
    rw [hgdef]
    exact_mod_cast hgpos_nat
  have hDeltaR : Delta0 (a : ℝ) (b : ℝ) ≠ 0 := by
    have hc : ((Delta0 a b : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDelta
    rwa [cast_Delta0] at hc
  have hDpos : 0 < |Delta0 (a : ℝ) (b : ℝ)| := abs_pos.mpr hDeltaR
  have hg_le : g ≤ 4 * |Delta0 (a : ℝ) (b : ℝ)| := by
    have hNposZ : 0 < (4 * Delta0 a b).natAbs :=
      Int.natAbs_pos.mpr (mul_ne_zero (by norm_num) hDelta)
    have hdiv := gcd_dbl_dvd a b p q hcop
    have hle_nat : Int.gcd (dblF a b p q) (dblG a b p q) ≤ (4 * Delta0 a b).natAbs :=
      Nat.le_of_dvd hNposZ hdiv
    have hle_real : g ≤ (((4 * Delta0 a b).natAbs : ℕ) : ℝ) := by
      rw [hgdef]
      exact_mod_cast hle_nat
    have hNcast : (((4 * Delta0 a b).natAbs : ℕ) : ℝ) =
        4 * |Delta0 (a : ℝ) (b : ℝ)| := by
      have hcast : (((4 * Delta0 a b).natAbs : ℕ) : ℝ) =
          |(((4 * Delta0 a b : ℤ) : ℝ))| := by
        simp [Int.cast_abs]
      rw [hcast]
      have h4R : (((4 * Delta0 a b : ℤ) : ℝ)) = 4 * ((Delta0 a b : ℤ) : ℝ) := by
        push_cast
        ring
      rw [h4R, abs_mul]
      have h4 : |(4 : ℝ)| = 4 := by norm_num
      rw [h4, cast_Delta0]
    rwa [hNcast] at hle_real
  have hM_lower : 4 * |Delta0 (a : ℝ) (b : ℝ)| * H ^ 4 ≤ 1400 * L ^ 5 * M := by
    have hBezX := cast_bezout_X a b p q
    have hBezZ := cast_bezout_Z a b p q
    rcases le_total |(p : ℝ)| |(q : ℝ)| with hpq | hqp
    · have hheight : H = |(q : ℝ)| := max_eq_right hpq
      exact bezout_abs_bound_general a b p q q
        (bezA1 (a : ℝ) (p : ℝ) (q : ℝ)) (bezB1 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ))
        hDelta hH1 hheight (bezA1_bound a b p q hH1) (bezB1_bound a b p q hH1) hBezZ
    · have hheight : H = |(p : ℝ)| := max_eq_left hqp
      exact bezout_abs_bound_general a b p q p
        (bezA2 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ)) (bezB2 (a : ℝ) (b : ℝ) (p : ℝ) (q : ℝ))
        hDelta hH1 hheight (bezA2_bound a b p q hH1) (bezB2_bound a b p q hH1) hBezX
  have hMpos : 0 < M := by
    by_contra hMle
    push Not at hMle
    have hRhs_nonpos : 1400 * L ^ 5 * M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hL5nonneg) hMle
    have hleftpos : 0 < 4 * |Delta0 (a : ℝ) (b : ℝ)| * H ^ 4 :=
      mul_pos (mul_pos (by norm_num) hDpos) hH4pos
    linarith
  have hcross : H ^ 4 * g ≤ C_low a b * M := by
    have hstep1 : H ^ 4 * g ≤ H ^ 4 * (4 * |Delta0 (a : ℝ) (b : ℝ)|) :=
      mul_le_mul_of_nonneg_left hg_le (le_of_lt hH4pos)
    have hstep1' : H ^ 4 * (4 * |Delta0 (a : ℝ) (b : ℝ)|) =
        4 * |Delta0 (a : ℝ) (b : ℝ)| * H ^ 4 := by ring
    have hstep3 : 1400 * L ^ 5 * M ≤ C_low a b * M := by
      unfold C_low
      have hcoef : 1400 * L ^ 5 ≤ 1401 * L ^ 5 := by nlinarith
      exact mul_le_mul_of_nonneg_right hcoef (le_of_lt hMpos)
    calc
      H ^ 4 * g ≤ 4 * |Delta0 (a : ℝ) (b : ℝ)| * H ^ 4 := by
        linarith [hstep1, hstep1']
      _ ≤ 1400 * L ^ 5 * M := hM_lower
      _ ≤ C_low a b * M := hstep3
  unfold dblHeight
  rw [cast_dblF, cast_dblG]
  change H ^ 4 ≤ C_low a b * (M / g)
  rw [← mul_div_assoc, le_div_iff₀ hgpos]
  exact hcross

theorem height_log_bound (a b p q : ℤ) (hDelta : Delta0 a b ≠ 0)
    (hcop : Int.gcd p q = 1) :
    |Real.log (dblHeight a b p q) - 4 * Real.log (height p q)| ≤
      Real.log (max (C_up a b) (C_low a b)) := by
  set H := height p q
  set H2 := dblHeight a b p q
  have hH1 : 1 ≤ H := height_ge_one_of_gcd_eq_one hcop
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hLpos : 0 < heightL a b := lt_of_lt_of_le zero_lt_one (heightL_ge_one a b)
  have hCup_pos : 0 < C_up a b := by
    unfold C_up
    exact mul_pos (by norm_num) (pow_pos hLpos 5)
  have hClow_pos : 0 < C_low a b := by
    unfold C_low
    exact mul_pos (by norm_num) (pow_pos hLpos 5)
  have hup := dblHeight_le_C_up a b p q hDelta hcop
  have hlow := height_four_le_C_low a b p q hDelta hcop
  have hH2pos : 0 < H2 := by
    by_contra hle
    push Not at hle
    have hH4pos : 0 < H ^ 4 := pow_pos hHpos 4
    have hneg : C_low a b * H2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hClow_pos) hle
    linarith
  have hlog_low : Real.log (H ^ 4) ≤ Real.log (C_low a b * H2) :=
    Real.log_le_log (pow_pos hHpos 4) hlow
  have hlog_up : Real.log H2 ≤ Real.log (C_up a b * H ^ 4) :=
    Real.log_le_log hH2pos hup
  have hlog_pow4 : Real.log (H ^ 4) = 4 * Real.log H := by
    rw [Real.log_pow]
    norm_num
  rw [hlog_pow4, Real.log_mul (ne_of_gt hClow_pos) (ne_of_gt hH2pos)] at hlog_low
  rw [Real.log_mul (ne_of_gt hCup_pos) (ne_of_gt (pow_pos hHpos 4)),
    Real.log_pow] at hlog_up
  norm_num at hlog_up
  have hcup_le : Real.log (C_up a b) ≤ Real.log (max (C_up a b) (C_low a b)) :=
    Real.log_le_log hCup_pos (le_max_left _ _)
  have hclow_le : Real.log (C_low a b) ≤ Real.log (max (C_up a b) (C_low a b)) :=
    Real.log_le_log hClow_pos (le_max_right _ _)
  rw [abs_le]
  constructor <;> linarith

end Height

end ECDLP.SilvermanHeight

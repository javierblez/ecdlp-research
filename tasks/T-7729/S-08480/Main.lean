import Mathlib

namespace ECDLP.SilvermanParallelogram

section VietaField

theorem vieta_sum {F : Type*} [Field F] [DecidableEq F]
    (a b x1 y1 x2 y2 : F)
    (hP : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hQ : y2 ^ 2 = x2 ^ 3 + a * x2 + b) (hx : x1 ≠ x2) :
    (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) +
      (((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) =
      2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) / (x1 - x2) ^ 2 := by
  have hD : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hx1eq : x1 - x2 = -(x2 - x1) := by ring
  rw [hx1eq]
  field_simp [hD]
  linear_combination 2 * hP + 2 * hQ

theorem vieta_prod {F : Type*} [Field F] [DecidableEq F]
    (a b x1 y1 x2 y2 : F)
    (hP : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hQ : y2 ^ 2 = x2 ^ 3 + a * x2 + b) (hx : x1 ≠ x2) :
    (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) *
      (((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2) =
      ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) / (x1 - x2) ^ 2 := by
  have hD : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hx1eq : x1 - x2 = -(x2 - x1) := by ring
  rw [hx1eq]
  field_simp [hD]
  ring_nf
  grind

end VietaField

section Homogeneous

variable {R : Type*} [CommRing R]

/-- Homogeneous biquadratic forms `W0, W1, W2` for the sum-difference Vieta
identities. -/
def W0 (X1 Z1 X2 Z2 : R) : R := (X1 * Z2 - X2 * Z1) ^ 2

def W1 (a b X1 Z1 X2 Z2 : R) : R :=
  2 * ((X1 * Z2 + X2 * Z1) * (X1 * X2 + a * Z1 * Z2) + 2 * b * Z1 ^ 2 * Z2 ^ 2)

def W2 (a b X1 Z1 X2 Z2 : R) : R :=
  (X1 * X2 - a * Z1 * Z2) ^ 2 - 4 * b * Z1 * Z2 * (X1 * Z2 + X2 * Z1)

end Homogeneous

section HomogeneousField

theorem W0_ne_zero_of_ne {F : Type*} [Field F] [DecidableEq F]
    (X1 Z1 X2 Z2 : F) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hx : X1 / Z1 ≠ X2 / Z2) : W0 X1 Z1 X2 Z2 ≠ 0 := by
  intro h0
  unfold W0 at h0
  have hsq : X1 * Z2 - X2 * Z1 = 0 := sq_eq_zero_iff.mp h0
  have h' : X1 * Z2 = X2 * Z1 := by linear_combination hsq
  apply hx
  field_simp [hZ1, hZ2]
  linear_combination h'

theorem x3_add_x4_eq_W1_div_W0 {F : Type*} [Field F] [DecidableEq F]
    (a b X1 Z1 X2 Z2 y1 y2 : F)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hP : y1 ^ 2 = (X1 / Z1) ^ 3 + a * (X1 / Z1) + b)
    (hQ : y2 ^ 2 = (X2 / Z2) ^ 3 + a * (X2 / Z2) + b)
    (hx : X1 / Z1 ≠ X2 / Z2) :
    let x1 := X1 / Z1
    let x2 := X2 / Z2
    let x3 := ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    let x4 := ((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    x3 + x4 = W1 a b X1 Z1 X2 Z2 / W0 X1 Z1 X2 Z2 := by
  intro x1 x2 x3 x4
  have hsum := vieta_sum a b x1 y1 x2 y2 hP hQ hx
  have hW0 : W0 X1 Z1 X2 Z2 ≠ 0 := W0_ne_zero_of_ne X1 Z1 X2 Z2 hZ1 hZ2 hx
  have hratio : W1 a b X1 Z1 X2 Z2 / W0 X1 Z1 X2 Z2 =
      2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) / (x1 - x2) ^ 2 := by
    dsimp [x1, x2]
    unfold W1 W0
    have hxnum : X1 * Z2 - X2 * Z1 ≠ 0 := by
      intro h0
      apply hx
      field_simp [hZ1, hZ2]
      linear_combination h0
    field_simp [hZ1, hZ2, hxnum]
  dsimp [x3, x4]
  rw [hsum, hratio]

theorem x3_mul_x4_eq_W2_div_W0 {F : Type*} [Field F] [DecidableEq F]
    (a b X1 Z1 X2 Z2 y1 y2 : F)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hP : y1 ^ 2 = (X1 / Z1) ^ 3 + a * (X1 / Z1) + b)
    (hQ : y2 ^ 2 = (X2 / Z2) ^ 3 + a * (X2 / Z2) + b)
    (hx : X1 / Z1 ≠ X2 / Z2) :
    let x1 := X1 / Z1
    let x2 := X2 / Z2
    let x3 := ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    let x4 := ((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2
    x3 * x4 = W2 a b X1 Z1 X2 Z2 / W0 X1 Z1 X2 Z2 := by
  intro x1 x2 x3 x4
  have hprod := vieta_prod a b x1 y1 x2 y2 hP hQ hx
  have hW0 : W0 X1 Z1 X2 Z2 ≠ 0 := W0_ne_zero_of_ne X1 Z1 X2 Z2 hZ1 hZ2 hx
  have hratio : W2 a b X1 Z1 X2 Z2 / W0 X1 Z1 X2 Z2 =
      ((x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)) / (x1 - x2) ^ 2 := by
    dsimp [x1, x2]
    unfold W2 W0
    have hxnum : X1 * Z2 - X2 * Z1 ≠ 0 := by
      intro h0
      apply hx
      field_simp [hZ1, hZ2]
      linear_combination h0
    field_simp [hZ1, hZ2, hxnum]
  dsimp [x3, x4]
  rw [hprod, hratio]

end HomogeneousField

section GaussVieta

/-- Three-argument integer gcd used for the Gauss-primitive Vieta lemma. -/
def tripleGcd (x y z : ℤ) : ℕ :=
  Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs

lemma gauss_primitive_gcd {r3 s3 r4 s4 : ℤ}
    (h3 : Int.gcd r3 s3 = 1) (h4 : Int.gcd r4 s4 = 1) :
    tripleGcd (s3 * s4) (r3 * s4 + r4 * s3) (r3 * r4) = 1 := by
  unfold tripleGcd
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hpdvd
  have : Fact p.Prime := ⟨hp⟩
  have hd1 : p ∣ Nat.gcd (s3 * s4).natAbs (r3 * s4 + r4 * s3).natAbs :=
    Nat.dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
  have hd2 : p ∣ (r3 * r4).natAbs :=
    Nat.dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
  have hA : p ∣ (s3 * s4).natAbs := Nat.dvd_trans hd1 (Nat.gcd_dvd_left _ _)
  have hB : p ∣ (r3 * s4 + r4 * s3).natAbs := Nat.dvd_trans hd1 (Nat.gcd_dvd_right _ _)
  have hA' : p ∣ s3.natAbs * s4.natAbs := by simpa [Int.natAbs_mul] using hA
  have hC' : p ∣ r3.natAbs * r4.natAbs := by simpa [Int.natAbs_mul] using hd2
  have hAz : (s3 : ZMod p) * (s4 : ZMod p) = 0 := by
    have hpi : ((p : ℤ) ∣ s3 * s4) := Int.natCast_dvd.mpr hA
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (s3 * s4) p).mpr hpi
    simpa [Int.cast_mul] using hz
  have hBz : (r3 : ZMod p) * (s4 : ZMod p) + (r4 : ZMod p) * (s3 : ZMod p) = 0 := by
    have hpi : ((p : ℤ) ∣ r3 * s4 + r4 * s3) := Int.natCast_dvd.mpr hB
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (r3 * s4 + r4 * s3) p).mpr hpi
    simpa [Int.cast_add, Int.cast_mul] using hz
  have hCz : (r3 : ZMod p) * (r4 : ZMod p) = 0 := by
    have hpi : ((p : ℤ) ∣ r3 * r4) := Int.natCast_dvd.mpr hd2
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (r3 * r4) p).mpr hpi
    simpa [Int.cast_mul] using hz
  have hnot_both : ∀ {r s : ℤ}, Int.gcd r s = 1 →
      ¬ ((r : ZMod p) = 0 ∧ (s : ZMod p) = 0) := by
    intro r s hcop hboth
    rcases hboth with ⟨hr, hs⟩
    have hpr : (p : ℤ) ∣ r := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp hr
    have hps : (p : ℤ) ∣ s := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp hs
    have hprN : p ∣ r.natAbs := Int.natCast_dvd.mp hpr
    have hpsN : p ∣ s.natAbs := Int.natCast_dvd.mp hps
    have hpg : p ∣ Nat.gcd r.natAbs s.natAbs := Nat.dvd_gcd hprN hpsN
    have hg1 : Nat.gcd r.natAbs s.natAbs = 1 := by
      simpa [Int.gcd_eq_natAbs] using hcop
    rw [hg1] at hpg
    exact hp.ne_one (Nat.dvd_one.mp hpg)
  rcases mul_eq_zero.mp hAz with hs3z | hs4z
  · have hr3nz : (r3 : ZMod p) ≠ 0 := by
      intro hr3z
      exact hnot_both h3 ⟨hr3z, hs3z⟩
    rcases mul_eq_zero.mp hCz with hr3z | hr4z
    · exact hr3nz hr3z
    · have hprod : (r3 : ZMod p) * (s4 : ZMod p) = 0 := by
        have := hBz
        rw [hr4z, hs3z] at this
        simpa using this
      have hs4z : (s4 : ZMod p) = 0 := (mul_eq_zero.mp hprod).resolve_left hr3nz
      exact hnot_both h4 ⟨hr4z, hs4z⟩
  · have hr4nz : (r4 : ZMod p) ≠ 0 := by
      intro hr4z
      exact hnot_both h4 ⟨hr4z, hs4z⟩
    rcases mul_eq_zero.mp hCz with hr3z | hr4z
    · have hprod : (r4 : ZMod p) * (s3 : ZMod p) = 0 := by
        have := hBz
        rw [hr3z, hs4z] at this
        simpa using this
      have hs3z : (s3 : ZMod p) = 0 := (mul_eq_zero.mp hprod).resolve_left hr4nz
      exact hnot_both h3 ⟨hr3z, hs3z⟩
    · exact hr4nz hr4z

/-- Vieta multiplicative height lemma: if the three symmetric products are
bounded by `M ≥ 0`, then the product of the two coordinate heights is at most
`2*M`. -/
lemma vieta_height_lemma {r3 s3 r4 s4 : ℤ} {M : ℝ} (hM : 0 ≤ M)
    (h1 : |(s3 : ℝ) * (s4 : ℝ)| ≤ M)
    (h2 : |(r3 : ℝ) * (s4 : ℝ) + (r4 : ℝ) * (s3 : ℝ)| ≤ M)
    (h3 : |(r3 : ℝ) * (r4 : ℝ)| ≤ M) :
    max |(r3 : ℝ)| |(s3 : ℝ)| * max |(r4 : ℝ)| |(s4 : ℝ)| ≤ 2 * M := by
  have hmul_abs : ∀ a b : ℝ, |a * b| = |a| * |b| := abs_mul
  have hcross : ∀ X Y : ℝ, |X| * |Y| ≤ M ^ 2 → |X + Y| ≤ M → |X| ≤ 2 * M := by
    intro X Y hXY hsum
    by_contra hX
    push Not at hX
    have hY : M < |Y| := by
      have htri : |X| ≤ |X + Y| + |Y| := by
        have := abs_add_le (X + Y) (-Y)
        simpa using this
      linarith
    by_cases hM0 : M = 0
    · subst M
      have hXpos : 0 < |X| := by linarith [hX]
      have hYpos : 0 < |Y| := by linarith [hY]
      have hprod0 : 0 < |X| * |Y| := mul_pos hXpos hYpos
      nlinarith [hXY, hprod0]
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      have hXpos : 0 < |X| := lt_of_le_of_lt (mul_nonneg (by norm_num) hM) hX
      have hstep1 : (2 * M) * M < |X| * M := mul_lt_mul_of_pos_right hX hMpos
      have hstep2 : |X| * M < |X| * |Y| := mul_lt_mul_of_pos_left hY hXpos
      have hXY2 : M ^ 2 < |X| * |Y| := by nlinarith [hstep1, hstep2, hMpos]
      linarith
  have hprod_le : |(s3 : ℝ)| * |(s4 : ℝ)| ≤ M := by
    simpa [abs_mul] using h1
  have hmix : |(r3 : ℝ) * (s4 : ℝ)| ≤ 2 * M := by
    have hXY : |(r3 : ℝ) * (s4 : ℝ)| * |(r4 : ℝ) * (s3 : ℝ)| ≤ M ^ 2 := by
      have hprod_abs : |(r3 : ℝ) * (s4 : ℝ)| * |(r4 : ℝ) * (s3 : ℝ)| =
          |(r3 : ℝ) * (r4 : ℝ)| * |(s3 : ℝ) * (s4 : ℝ)| := by
        rw [← abs_mul, ← abs_mul]
        congr 1
        ring
      rw [hprod_abs]
      calc
        |(r3 : ℝ) * (r4 : ℝ)| * |(s3 : ℝ) * (s4 : ℝ)|
            ≤ M * |(s3 : ℝ) * (s4 : ℝ)| :=
              mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        _ ≤ M * M := mul_le_mul_of_nonneg_left h1 hM
        _ = M ^ 2 := by ring
    apply hcross ((r3 : ℝ) * (s4 : ℝ)) ((r4 : ℝ) * (s3 : ℝ)) hXY
    exact h2
  have hmix2 : |(r4 : ℝ) * (s3 : ℝ)| ≤ 2 * M := by
    have hXY : |(r4 : ℝ) * (s3 : ℝ)| * |(r3 : ℝ) * (s4 : ℝ)| ≤ M ^ 2 := by
      have hprod_abs : |(r4 : ℝ) * (s3 : ℝ)| * |(r3 : ℝ) * (s4 : ℝ)| =
          |(r3 : ℝ) * (r4 : ℝ)| * |(s3 : ℝ) * (s4 : ℝ)| := by
        rw [← abs_mul, ← abs_mul]
        congr 1
        ring
      rw [hprod_abs]
      calc
        |(r3 : ℝ) * (r4 : ℝ)| * |(s3 : ℝ) * (s4 : ℝ)|
            ≤ M * |(s3 : ℝ) * (s4 : ℝ)| :=
              mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        _ ≤ M * M := mul_le_mul_of_nonneg_left h1 hM
        _ = M ^ 2 := by ring
    apply hcross ((r4 : ℝ) * (s3 : ℝ)) ((r3 : ℝ) * (s4 : ℝ)) hXY
    rw [add_comm]
    exact h2
  have hr3r4 : |(r3 : ℝ)| * |(r4 : ℝ)| ≤ M := by
    simpa [abs_mul] using h3
  have hs4_abs : |(r3 : ℝ)| * |(s4 : ℝ)| ≤ 2 * M := by
    simpa [abs_mul] using hmix
  have hs3r4 : |(s3 : ℝ)| * |(r4 : ℝ)| ≤ 2 * M := by
    rw [mul_comm]
    simpa [abs_mul] using hmix2
  have hmax1 : max |(r3 : ℝ)| |(s3 : ℝ)| = |(r3 : ℝ)| ∨
      max |(r3 : ℝ)| |(s3 : ℝ)| = |(s3 : ℝ)| := by
    rcases le_total |(r3 : ℝ)| |(s3 : ℝ)| with h | h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  have hmax2 : max |(r4 : ℝ)| |(s4 : ℝ)| = |(r4 : ℝ)| ∨
      max |(r4 : ℝ)| |(s4 : ℝ)| = |(s4 : ℝ)| := by
    rcases le_total |(r4 : ℝ)| |(s4 : ℝ)| with h | h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  rcases hmax1 with h1' | h1' <;> rcases hmax2 with h2' | h2' <;>
    rw [h1', h2']
  · nlinarith [hr3r4, hM]
  · nlinarith [hs4_abs, hM]
  · nlinarith [hs3r4, hM]
  · nlinarith [hprod_le, hM]

end GaussVieta

section Height

noncomputable def height (p q : ℤ) : ℝ := max |(p : ℝ)| |(q : ℝ)|

noncomputable def heightL (a b : ℤ) : ℝ := 1 + |(a : ℝ)| + |(b : ℝ)|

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

lemma abs_X1_le_height (X1 Z1 : ℤ) : |(X1 : ℝ)| ≤ height X1 Z1 := le_max_left _ _
lemma abs_X2_le_height (X1 Z1 : ℤ) : |(X1 : ℝ)| ≤ height X1 Z1 := le_max_left _ _
lemma abs_Z1_le_height (X1 Z1 : ℤ) : |(Z1 : ℝ)| ≤ height X1 Z1 := le_max_right _ _
lemma abs_Z2_le_height (X1 Z1 : ℤ) : |(Z1 : ℝ)| ≤ height X1 Z1 := le_max_right _ _

lemma cast_W0 (X1 Z1 X2 Z2 : ℤ) :
    ((W0 X1 Z1 X2 Z2 : ℤ) : ℝ) = W0 (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ) := by
  unfold W0
  push_cast
  ring

lemma cast_W1 (a b X1 Z1 X2 Z2 : ℤ) :
    ((W1 a b X1 Z1 X2 Z2 : ℤ) : ℝ) =
      W1 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ) := by
  unfold W1
  push_cast
  ring

lemma cast_W2 (a b X1 Z1 X2 Z2 : ℤ) :
    ((W2 a b X1 Z1 X2 Z2 : ℤ) : ℝ) =
      W2 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ) := by
  unfold W2
  push_cast
  ring

lemma pair_monomial_le {X1 Z1 X2 Z2 H1 H2 : ℝ}
    (hX1 : |X1| ≤ H1) (hZ1 : |Z1| ≤ H1) (hX2 : |X2| ≤ H2) (hZ2 : |Z2| ≤ H2)
    (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2) (p q r s : ℕ) :
    |X1 ^ p * Z1 ^ q * X2 ^ r * Z2 ^ s| ≤ H1 ^ (p + q) * H2 ^ (r + s) := by
  have h1 : |X1| ^ p * |Z1| ^ q ≤ H1 ^ (p + q) := by
    calc
      |X1| ^ p * |Z1| ^ q ≤ H1 ^ p * H1 ^ q :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg X1) hX1 p)
          (pow_le_pow_left₀ (abs_nonneg Z1) hZ1 q)
          (pow_nonneg (abs_nonneg Z1) q) (pow_nonneg hH1 p)
      _ = H1 ^ (p + q) := by rw [← pow_add]
  have h2 : |X2| ^ r * |Z2| ^ s ≤ H2 ^ (r + s) := by
    calc
      |X2| ^ r * |Z2| ^ s ≤ H2 ^ r * H2 ^ s :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg X2) hX2 r)
          (pow_le_pow_left₀ (abs_nonneg Z2) hZ2 s)
          (pow_nonneg (abs_nonneg Z2) s) (pow_nonneg hH2 r)
      _ = H2 ^ (r + s) := by rw [← pow_add]
  calc
    |X1 ^ p * Z1 ^ q * X2 ^ r * Z2 ^ s|
        = (|X1| ^ p * |Z1| ^ q) * (|X2| ^ r * |Z2| ^ s) := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow]
          ring
    _ ≤ H1 ^ (p + q) * H2 ^ (r + s) := by
      exact mul_le_mul h1 h2 (mul_nonneg (pow_nonneg (abs_nonneg X2) r)
        (pow_nonneg (abs_nonneg Z2) s)) (pow_nonneg hH1 (p + q))

lemma ab_monomial_le {a b L : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) (hL : 1 ≤ L)
    (i j : ℕ) (hij : i + j ≤ 2) : |a| ^ i * |b| ^ j ≤ L ^ 2 := by
  have h1 : |a| ^ i * |b| ^ j ≤ L ^ (i + j) := by
    calc
      |a| ^ i * |b| ^ j ≤ L ^ i * L ^ j :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg a) ha i)
          (pow_le_pow_left₀ (abs_nonneg b) hb j)
          (pow_nonneg (abs_nonneg b) j) (pow_nonneg (by linarith) i)
      _ = L ^ (i + j) := by rw [← pow_add]
  exact h1.trans (pow_le_pow_right₀ hL hij)

lemma weighted_term_le (c a b X1 Z1 X2 Z2 L H1 H2 : ℝ)
    (hc : 0 ≤ c) (ha : |a| ≤ L) (hb : |b| ≤ L)
    (hX1 : |X1| ≤ H1) (hZ1 : |Z1| ≤ H1) (hX2 : |X2| ≤ H2) (hZ2 : |Z2| ≤ H2)
    (hL : 1 ≤ L) (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2)
    (i j p q r s : ℕ) (hij : i + j ≤ 2) (hpq : p + q = 2) (hrs : r + s = 2) :
    |c * a ^ i * b ^ j * X1 ^ p * Z1 ^ q * X2 ^ r * Z2 ^ s| ≤
      c * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
  have habel := ab_monomial_le ha hb hL i j hij
  have hp := pair_monomial_le hX1 hZ1 hX2 hZ2 hH1 hH2 p q r s
  rw [hpq, hrs] at hp
  have hp' : |X1| ^ p * |Z1| ^ q * (|X2| ^ r * |Z2| ^ s) ≤ H1 ^ 2 * H2 ^ 2 := by
    have hpeq : |X1| ^ p * |Z1| ^ q * (|X2| ^ r * |Z2| ^ s) =
        |X1 ^ p * Z1 ^ q * X2 ^ r * Z2 ^ s| := by
      rw [← abs_pow, ← abs_pow, ← abs_pow, ← abs_pow]
      simp [abs_mul, mul_assoc]
    rw [hpeq]
    exact hp
  have hc' : |c| = c := abs_of_nonneg hc
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    hc', abs_pow, abs_pow, abs_pow, abs_pow, abs_pow, abs_pow]
  have ha0 : 0 ≤ |a| ^ i := pow_nonneg (abs_nonneg a) i
  have hb0 : 0 ≤ |b| ^ j := pow_nonneg (abs_nonneg b) j
  have hX10 : 0 ≤ |X1| ^ p := pow_nonneg (abs_nonneg X1) p
  have hZ10 : 0 ≤ |Z1| ^ q := pow_nonneg (abs_nonneg Z1) q
  have hX20 : 0 ≤ |X2| ^ r := pow_nonneg (abs_nonneg X2) r
  have hZ20 : 0 ≤ |Z2| ^ s := pow_nonneg (abs_nonneg Z2) s
  have hL2 : 0 ≤ L ^ 2 := pow_nonneg (by linarith) 2
  have hH12 : 0 ≤ H1 ^ 2 := pow_nonneg hH1 2
  have hH22 : 0 ≤ H2 ^ 2 := pow_nonneg hH2 2
  calc
    c * |a| ^ i * |b| ^ j * |X1| ^ p * |Z1| ^ q * |X2| ^ r * |Z2| ^ s
        = c * (|a| ^ i * |b| ^ j) *
            ((|X1| ^ p * |Z1| ^ q) * (|X2| ^ r * |Z2| ^ s)) := by ring
    _ ≤ c * L ^ 2 * (H1 ^ 2 * H2 ^ 2) := by
      have hright_nonneg : 0 ≤ |X1| ^ p * |Z1| ^ q * (|X2| ^ r * |Z2| ^ s) :=
        mul_nonneg (mul_nonneg hX10 hZ10) (mul_nonneg hX20 hZ20)
      exact mul_le_mul (mul_le_mul_of_nonneg_left habel hc) hp'
        hright_nonneg (mul_nonneg hc hL2)
    _ = c * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by ring

lemma W0_bound (a b X1 Z1 X2 Z2 : ℤ) :
    |W0 (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)| ≤
      20 * (heightL a b) ^ 2 * (height X1 Z1) ^ 2 * (height X2 Z2) ^ 2 := by
  set L := heightL a b
  set H1 := height X1 Z1
  set H2 := height X2 Z2
  have hL : 1 ≤ L := heightL_ge_one a b
  have hH1 : 0 ≤ H1 := le_trans (abs_nonneg _) (abs_X1_le_height X1 Z1)
  have hH2 : 0 ≤ H2 := le_trans (abs_nonneg _) (abs_X2_le_height X2 Z2)
  have ha : |(a : ℝ)| ≤ L := abs_cast_a_le_heightL a b
  have hb : |(b : ℝ)| ≤ L := abs_cast_b_le_heightL a b
  have hx1 : |(X1 : ℝ)| ≤ H1 := abs_X1_le_height X1 Z1
  have hz1 : |(Z1 : ℝ)| ≤ H1 := abs_Z1_le_height X1 Z1
  have hx2 : |(X2 : ℝ)| ≤ H2 := abs_X1_le_height X2 Z2
  have hz2 : |(Z2 : ℝ)| ≤ H2 := abs_Z2_le_height X2 Z2
  unfold W0
  rw [show ((X1 : ℝ) * (Z2 : ℝ) - (X2 : ℝ) * (Z1 : ℝ)) ^ 2 =
      (X1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2 - 2 * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)
        + (X2 : ℝ) ^ 2 * (Z1 : ℝ) ^ 2 by ring]
  have h1 : |1 * (a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (X1 : ℝ) ^ 2 * (Z1 : ℝ) ^ 0
      * (X2 : ℝ) ^ 0 * (Z2 : ℝ) ^ 2| ≤ 1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 :=
    weighted_term_le 1 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
      L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 0 0 2 0 0 2
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : |2 * (a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (X1 : ℝ) ^ 1 * (Z1 : ℝ) ^ 1
      * (X2 : ℝ) ^ 1 * (Z2 : ℝ) ^ 1| ≤ 2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 :=
    weighted_term_le 2 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
      L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 0 0 1 1 1 1
      (by norm_num) (by norm_num) (by norm_num)
  have h3 : |1 * (a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (X1 : ℝ) ^ 0 * (Z1 : ℝ) ^ 2
      * (X2 : ℝ) ^ 2 * (Z2 : ℝ) ^ 0| ≤ 1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 :=
    weighted_term_le 1 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
      L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 0 0 0 2 2 0
      (by norm_num) (by norm_num) (by norm_num)
  have h1' : |(X1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2| ≤ 1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    simpa using h1
  have h2' : |2 * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)| ≤
      2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    have := h2
    -- reorder product
    have heq : 2 * (a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (X1 : ℝ) ^ 1 * (Z1 : ℝ) ^ 1
        * (X2 : ℝ) ^ 1 * (Z2 : ℝ) ^ 1 =
        2 * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) := by ring
    rw [heq] at this
    exact this
  have h3' : |(X2 : ℝ) ^ 2 * (Z1 : ℝ) ^ 2| ≤ 1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    have := h3
    have heq : 1 * (a : ℝ) ^ 0 * (b : ℝ) ^ 0 * (X1 : ℝ) ^ 0 * (Z1 : ℝ) ^ 2
        * (X2 : ℝ) ^ 2 * (Z2 : ℝ) ^ 0 = (X2 : ℝ) ^ 2 * (Z1 : ℝ) ^ 2 := by ring
    rw [heq] at this
    exact this
  have t1 := abs_add_le ((X1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2
      - 2 * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ))
      ((X2 : ℝ) ^ 2 * (Z1 : ℝ) ^ 2)
  have t2 := abs_sub ((X1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2)
    (2 * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ))
  have hL2 : 0 ≤ L ^ 2 := pow_nonneg (by linarith) 2
  have hH12 : 0 ≤ H1 ^ 2 := pow_nonneg hH1 2
  have hH22 : 0 ≤ H2 ^ 2 := pow_nonneg hH2 2
  set M : ℝ := L ^ 2 * H1 ^ 2 * H2 ^ 2 with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have h1M : |(X1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2| ≤ M := by
    have hrhs : 1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = M := by rw [hMdef]; ring
    rw [hrhs] at h1'
    exact h1'
  have h2M : |2 * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)| ≤ 2 * M := by
    have hrhs : 2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 2 * M := by rw [hMdef]; ring
    rw [hrhs] at h2'
    simpa [abs_mul] using h2'
  have h3M : |(X2 : ℝ) ^ 2 * (Z1 : ℝ) ^ 2| ≤ M := by
    have hrhs : 1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = M := by rw [hMdef]; ring
    rw [hrhs] at h3'
    exact h3'
  have hgoal : |(X1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2
      - 2 * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)
      + (X2 : ℝ) ^ 2 * (Z1 : ℝ) ^ 2| ≤ 20 * M := by
    linarith [t1, t2, h1M, h2M, h3M, hM0]
  have htarget : 20 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 20 * M := by
    rw [hMdef]
    ring
  rw [htarget]
  exact hgoal

lemma W1_bound (a b X1 Z1 X2 Z2 : ℤ) :
    |W1 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)| ≤
      20 * (heightL a b) ^ 2 * (height X1 Z1) ^ 2 * (height X2 Z2) ^ 2 := by
  set L := heightL a b
  set H1 := height X1 Z1
  set H2 := height X2 Z2
  have hL : 1 ≤ L := heightL_ge_one a b
  have hH1 : 0 ≤ H1 := le_trans (abs_nonneg _) (abs_X1_le_height X1 Z1)
  have hH2 : 0 ≤ H2 := le_trans (abs_nonneg _) (abs_X2_le_height X2 Z2)
  have ha : |(a : ℝ)| ≤ L := abs_cast_a_le_heightL a b
  have hb : |(b : ℝ)| ≤ L := abs_cast_b_le_heightL a b
  have hx1 : |(X1 : ℝ)| ≤ H1 := abs_X1_le_height X1 Z1
  have hz1 : |(Z1 : ℝ)| ≤ H1 := abs_Z1_le_height X1 Z1
  have hx2 : |(X2 : ℝ)| ≤ H2 := abs_X2_le_height X2 Z2
  have hz2 : |(Z2 : ℝ)| ≤ H2 := abs_Z2_le_height X2 Z2
  unfold W1
  rw [show 2 * (((X1 : ℝ) * (Z2 : ℝ) + (X2 : ℝ) * (Z1 : ℝ))
        * ((X1 : ℝ) * (X2 : ℝ) + (a : ℝ) * (Z1 : ℝ) * (Z2 : ℝ))
        + 2 * (b : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2) =
      2 * (X1 : ℝ) ^ 2 * (X2 : ℝ) * (Z2 : ℝ)
        + 2 * (a : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2
        + 2 * (X1 : ℝ) * (X2 : ℝ) ^ 2 * (Z1 : ℝ)
        + 2 * (a : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ)
        + 4 * (b : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2 by ring]
  have h1r := weighted_term_le 2 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 0 0 2 0 1 1
    (by norm_num) (by norm_num) (by norm_num)
  have h2r := weighted_term_le 2 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 1 0 1 1 0 2
    (by norm_num) (by norm_num) (by norm_num)
  have h3r := weighted_term_le 2 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 0 0 1 1 2 0
    (by norm_num) (by norm_num) (by norm_num)
  have h4r := weighted_term_le 2 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 1 0 0 2 1 1
    (by norm_num) (by norm_num) (by norm_num)
  have h5r := weighted_term_le 4 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 0 1 0 2 0 2
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : |2 * (X1 : ℝ) ^ 2 * (X2 : ℝ) * (Z2 : ℝ)| ≤
      2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h1r using 2; ring)
  have h2 : |2 * (a : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2| ≤
      2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h2r using 2; ring)
  have h3 : |2 * (X1 : ℝ) * (X2 : ℝ) ^ 2 * (Z1 : ℝ)| ≤
      2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h3r using 2; ring)
  have h4 : |2 * (a : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ)| ≤
      2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h4r using 2; ring)
  have h5 : |4 * (b : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2| ≤
      4 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h5r using 2; ring)
  set M : ℝ := L ^ 2 * H1 ^ 2 * H2 ^ 2 with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have h1M : |2 * (X1 : ℝ) ^ 2 * (X2 : ℝ) * (Z2 : ℝ)| ≤ 2 * M := by
    have hrhs : 2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 2 * M := by rw [hMdef]; ring
    rw [hrhs] at h1; exact h1
  have h2M : |2 * (a : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2| ≤ 2 * M := by
    have hrhs : 2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 2 * M := by rw [hMdef]; ring
    rw [hrhs] at h2; exact h2
  have h3M : |2 * (X1 : ℝ) * (X2 : ℝ) ^ 2 * (Z1 : ℝ)| ≤ 2 * M := by
    have hrhs : 2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 2 * M := by rw [hMdef]; ring
    rw [hrhs] at h3; exact h3
  have h4M : |2 * (a : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ)| ≤ 2 * M := by
    have hrhs : 2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 2 * M := by rw [hMdef]; ring
    rw [hrhs] at h4; exact h4
  have h5M : |4 * (b : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2| ≤ 4 * M := by
    have hrhs : 4 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 4 * M := by rw [hMdef]; ring
    rw [hrhs] at h5; exact h5
  have t1 := abs_add_le (2 * (X1 : ℝ) ^ 2 * (X2 : ℝ) * (Z2 : ℝ)
      + 2 * (a : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2
      + 2 * (X1 : ℝ) * (X2 : ℝ) ^ 2 * (Z1 : ℝ)
      + 2 * (a : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ))
      (4 * (b : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2)
  have t2 := abs_add_le (2 * (X1 : ℝ) ^ 2 * (X2 : ℝ) * (Z2 : ℝ)
      + 2 * (a : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2
      + 2 * (X1 : ℝ) * (X2 : ℝ) ^ 2 * (Z1 : ℝ))
      (2 * (a : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ))
  have t3 := abs_add_le (2 * (X1 : ℝ) ^ 2 * (X2 : ℝ) * (Z2 : ℝ)
      + 2 * (a : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2)
      (2 * (X1 : ℝ) * (X2 : ℝ) ^ 2 * (Z1 : ℝ))
  have t4 := abs_add_le (2 * (X1 : ℝ) ^ 2 * (X2 : ℝ) * (Z2 : ℝ))
      (2 * (a : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2)
  have hgoal : |2 * (X1 : ℝ) ^ 2 * (X2 : ℝ) * (Z2 : ℝ)
      + 2 * (a : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2
      + 2 * (X1 : ℝ) * (X2 : ℝ) ^ 2 * (Z1 : ℝ)
      + 2 * (a : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ)
      + 4 * (b : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2| ≤ 20 * M := by
    linarith [t1, t2, t3, t4, h1M, h2M, h3M, h4M, h5M, hM0]
  have htarget : 20 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 20 * M := by
    rw [hMdef]; ring
  rw [htarget]
  exact hgoal

lemma W2_bound (a b X1 Z1 X2 Z2 : ℤ) :
    |W2 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)| ≤
      20 * (heightL a b) ^ 2 * (height X1 Z1) ^ 2 * (height X2 Z2) ^ 2 := by
  set L := heightL a b
  set H1 := height X1 Z1
  set H2 := height X2 Z2
  have hL : 1 ≤ L := heightL_ge_one a b
  have hH1 : 0 ≤ H1 := le_trans (abs_nonneg _) (abs_X1_le_height X1 Z1)
  have hH2 : 0 ≤ H2 := le_trans (abs_nonneg _) (abs_X2_le_height X2 Z2)
  have ha : |(a : ℝ)| ≤ L := abs_cast_a_le_heightL a b
  have hb : |(b : ℝ)| ≤ L := abs_cast_b_le_heightL a b
  have hx1 : |(X1 : ℝ)| ≤ H1 := abs_X1_le_height X1 Z1
  have hz1 : |(Z1 : ℝ)| ≤ H1 := abs_Z1_le_height X1 Z1
  have hx2 : |(X2 : ℝ)| ≤ H2 := abs_X2_le_height X2 Z2
  have hz2 : |(Z2 : ℝ)| ≤ H2 := abs_Z2_le_height X2 Z2
  unfold W2
  rw [show ((X1 : ℝ) * (X2 : ℝ) - (a : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)) ^ 2
      - 4 * (b : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)
        * ((X1 : ℝ) * (Z2 : ℝ) + (X2 : ℝ) * (Z1 : ℝ)) =
      (X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2
        - 2 * (a : ℝ) * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)
        + (a : ℝ) ^ 2 * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2
        - 4 * (b : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2
        - 4 * (b : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) by ring]
  have h1r := weighted_term_le 1 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 0 0 2 0 2 0
    (by norm_num) (by norm_num) (by norm_num)
  have h2r := weighted_term_le 2 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 1 0 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num)
  have h3r := weighted_term_le 1 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 2 0 0 2 0 2
    (by norm_num) (by norm_num) (by norm_num)
  have h4r := weighted_term_le 4 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 0 1 1 1 0 2
    (by norm_num) (by norm_num) (by norm_num)
  have h5r := weighted_term_le 4 (a : ℝ) (b : ℝ) (X1 : ℝ) (Z1 : ℝ) (X2 : ℝ) (Z2 : ℝ)
    L H1 H2 (by norm_num) ha hb hx1 hz1 hx2 hz2 hL hH1 hH2 0 1 0 2 1 1
    (by norm_num) (by norm_num) (by norm_num)
  have h1 : |(X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2| ≤
      1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h1r using 2; ring)
  have h2 : |2 * (a : ℝ) * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)| ≤
      2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h2r using 2; ring)
  have h3 : |(a : ℝ) ^ 2 * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2| ≤
      1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h3r using 2; ring)
  have h4 : |4 * (b : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2| ≤
      4 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h4r using 2; ring)
  have h5 : |4 * (b : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ)| ≤
      4 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    (convert h5r using 2; ring)
  set M : ℝ := L ^ 2 * H1 ^ 2 * H2 ^ 2 with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have h1M : |(X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2| ≤ M := by
    have hrhs : 1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = M := by rw [hMdef]; ring
    rw [hrhs] at h1; exact h1
  have h2M : |2 * (a : ℝ) * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)| ≤ 2 * M := by
    have hrhs : 2 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 2 * M := by rw [hMdef]; ring
    rw [hrhs] at h2; exact h2
  have h3M : |(a : ℝ) ^ 2 * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2| ≤ M := by
    have hrhs : 1 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = M := by rw [hMdef]; ring
    rw [hrhs] at h3; exact h3
  have h4M : |4 * (b : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2| ≤ 4 * M := by
    have hrhs : 4 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 4 * M := by rw [hMdef]; ring
    rw [hrhs] at h4; exact h4
  have h5M : |4 * (b : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ)| ≤ 4 * M := by
    have hrhs : 4 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 4 * M := by rw [hMdef]; ring
    rw [hrhs] at h5; exact h5
  have t1 := abs_sub ((X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2
      - 2 * (a : ℝ) * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)
      + (a : ℝ) ^ 2 * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2
      - 4 * (b : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2)
      (4 * (b : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ))
  have t2 := abs_sub ((X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2
      - 2 * (a : ℝ) * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)
      + (a : ℝ) ^ 2 * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2)
      (4 * (b : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2)
  have t3 := abs_add_le ((X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2
      - 2 * (a : ℝ) * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ))
      ((a : ℝ) ^ 2 * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2)
  have t4 := abs_sub ((X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2)
      (2 * (a : ℝ) * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ))
  have hgoal : |(X1 : ℝ) ^ 2 * (X2 : ℝ) ^ 2
      - 2 * (a : ℝ) * (X1 : ℝ) * (X2 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ)
      + (a : ℝ) ^ 2 * (Z1 : ℝ) ^ 2 * (Z2 : ℝ) ^ 2
      - 4 * (b : ℝ) * (X1 : ℝ) * (Z1 : ℝ) * (Z2 : ℝ) ^ 2
      - 4 * (b : ℝ) * (X2 : ℝ) * (Z1 : ℝ) ^ 2 * (Z2 : ℝ)| ≤ 20 * M := by
    linarith [t1, t2, t3, t4, h1M, h2M, h3M, h4M, h5M, hM0]
  have htarget : 20 * L ^ 2 * H1 ^ 2 * H2 ^ 2 = 20 * M := by
    rw [hMdef]; ring
  rw [htarget]
  exact hgoal

/-- Primitive proportional-triple bound: if `u` is primitive, `v0 ≠ 0`, and
`u` is proportional to `v` in the first two cross ratios, then each
coordinate of `u` is bounded in absolute value by the corresponding coordinate
of `v`. -/
lemma primitive_proportional_bounds {u0 u1 u2 v0 v1 v2 : ℤ}
    (hcop : tripleGcd u0 u1 u2 = 1) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0)
    (h01 : u0 * v1 = u1 * v0) (h02 : u0 * v2 = u2 * v0) :
    |(u0 : ℝ)| ≤ |(v0 : ℝ)| ∧ |(u1 : ℝ)| ≤ |(v1 : ℝ)| ∧ |(u2 : ℝ)| ≤ |(v2 : ℝ)| := by
  have hcop2 : Int.gcd (Int.gcd u0 u1 : ℤ) u2 = 1 := by
    simpa [Int.gcd_eq_natAbs, tripleGcd] using hcop
  let d1 : ℕ := Int.gcd u0 u1
  have hbez1 := Int.gcd_eq_gcd_ab u0 u1
  have hbez2 := Int.gcd_eq_gcd_ab ((d1 : ℤ)) u2
  have hd1eq : (d1 : ℤ) = u0 * (Int.gcdA u0 u1) + u1 * (Int.gcdB u0 u1) := by
    simpa [d1] using hbez1
  have hbez2' : (1 : ℤ) = (d1 : ℤ) * Int.gcdA (d1 : ℤ) u2 + u2 * Int.gcdB (d1 : ℤ) u2 := by
    have := hbez2
    rw [show Int.gcd (d1 : ℤ) u2 = 1 from hcop2] at this
    simpa using this
  let A : ℤ := Int.gcdA (d1 : ℤ) u2
  let B : ℤ := Int.gcdB (d1 : ℤ) u2
  have hbez : u0 * (A * Int.gcdA u0 u1) + u1 * (A * Int.gcdB u0 u1) + u2 * B = 1 := by
    calc
      u0 * (A * Int.gcdA u0 u1) + u1 * (A * Int.gcdB u0 u1) + u2 * B
          = (u0 * Int.gcdA u0 u1 + u1 * Int.gcdB u0 u1) * A + u2 * B := by ring
      _ = (d1 : ℤ) * A + u2 * B := by rw [← hd1eq]
      _ = 1 := by linarith [hbez2']
  have hdvd : u0 ∣ v0 := by
    refine ⟨(A * Int.gcdA u0 u1) * v0 + (A * Int.gcdB u0 u1) * v1 + B * v2, ?_⟩
    have hmul := congrArg (fun z : ℤ => z * v0) hbez
    rw [one_mul] at hmul
    calc
      v0 = (u0 * (A * Int.gcdA u0 u1) + u1 * (A * Int.gcdB u0 u1) + u2 * B) * v0 := by
        rw [hbez]
        ring
      _ = u0 * ((A * Int.gcdA u0 u1) * v0 + (A * Int.gcdB u0 u1) * v1 + B * v2) := by
        linear_combination - (A * Int.gcdB u0 u1) * h01 - B * h02
  rcases hdvd with ⟨t, ht : v0 = u0 * t⟩
  have hv1 : v1 = u1 * t := by
    have h : u0 * v1 = u0 * (u1 * t) := by
      rw [h01, ht]
      ring
    exact mul_left_cancel₀ hu0 h
  have hv2 : v2 = u2 * t := by
    have h : u0 * v2 = u0 * (u2 * t) := by
      rw [h02, ht]
      ring
    exact mul_left_cancel₀ hu0 h
  have htne : t ≠ 0 := by
    intro h0
    apply hv0
    rw [ht, h0]
    ring
  have ht_abs : (1 : ℝ) ≤ |(t : ℝ)| := by
    have hz := Int.one_le_abs htne
    have hzR : (1 : ℝ) ≤ ((|t| : ℤ) : ℝ) := by exact_mod_cast hz
    simpa [Int.cast_abs] using hzR
  have hbound : ∀ ui vi : ℤ, vi = ui * t → |(ui : ℝ)| ≤ |(vi : ℝ)| := by
    intro ui vi hvi
    rw [hvi]
    push_cast
    rw [abs_mul]
    calc
      |(ui : ℝ)| = |(ui : ℝ)| * 1 := by ring
      _ ≤ |(ui : ℝ)| * |(t : ℝ)| :=
        mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
  exact ⟨hbound u0 v0 ht, hbound u1 v1 hv1, hbound u2 v2 hv2⟩

lemma height_nonneg (p q : ℤ) : 0 ≤ height p q :=
  le_trans (abs_nonneg (p : ℝ)) (le_max_left _ _)

lemma height_ge_one_of_s_ne_zero (p q : ℤ) (hq : q ≠ 0) : 1 ≤ height p q := by
  have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
  have hqabsR : (1 : ℝ) ≤ |(q : ℝ)| := by
    have hzR : (1 : ℝ) ≤ ((|q| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using hzR
  exact le_trans hqabsR (le_max_right _ _)

lemma vieta_parallelogram_height
    (a b X1 Z1 X2 Z2 r3 s3 r4 s4 : ℤ)
    (_hZ1 : Z1 ≠ 0) (_hZ2 : Z2 ≠ 0)
    (hcop3 : Int.gcd r3 s3 = 1) (hcop4 : Int.gcd r4 s4 = 1)
    (hs3 : s3 ≠ 0) (hs4 : s4 ≠ 0)
    (hW0 : W0 X1 Z1 X2 Z2 ≠ 0)
    (h01 : (s3 * s4) * W1 a b X1 Z1 X2 Z2 =
           (r3 * s4 + r4 * s3) * W0 X1 Z1 X2 Z2)
    (h02 : (s3 * s4) * W2 a b X1 Z1 X2 Z2 =
           (r3 * r4) * W0 X1 Z1 X2 Z2) :
    height r3 s3 * height r4 s4 ≤
      40 * (heightL a b) ^ 2 * (height X1 Z1) ^ 2 * (height X2 Z2) ^ 2 := by
  set L := heightL a b
  set H1 := height X1 Z1
  set H2 := height X2 Z2
  have hg : tripleGcd (s3 * s4) (r3 * s4 + r4 * s3) (r3 * r4) = 1 :=
    gauss_primitive_gcd hcop3 hcop4
  have hu0 : s3 * s4 ≠ 0 := mul_ne_zero hs3 hs4
  have hpp := primitive_proportional_bounds
    (u0 := s3 * s4) (u1 := r3 * s4 + r4 * s3) (u2 := r3 * r4)
    (v0 := W0 X1 Z1 X2 Z2) (v1 := W1 a b X1 Z1 X2 Z2)
    (v2 := W2 a b X1 Z1 X2 Z2) hg hu0 hW0 h01 h02
  obtain ⟨hb0, hb1, hb2⟩ := hpp
  have hL : 1 ≤ L := heightL_ge_one a b
  have hH1 : 0 ≤ H1 := height_nonneg X1 Z1
  have hH2 : 0 ≤ H2 := height_nonneg X2 Z2
  have hW0b : |((W0 X1 Z1 X2 Z2 : ℤ) : ℝ)| ≤ 20 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    rw [cast_W0]
    exact W0_bound a b X1 Z1 X2 Z2
  have hW1b : |((W1 a b X1 Z1 X2 Z2 : ℤ) : ℝ)| ≤ 20 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    rw [cast_W1]
    exact W1_bound a b X1 Z1 X2 Z2
  have hW2b : |((W2 a b X1 Z1 X2 Z2 : ℤ) : ℝ)| ≤ 20 * L ^ 2 * H1 ^ 2 * H2 ^ 2 := by
    rw [cast_W2]
    exact W2_bound a b X1 Z1 X2 Z2
  set M : ℝ := 20 * L ^ 2 * H1 ^ 2 * H2 ^ 2 with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have h1M : |((s3 * s4 : ℤ) : ℝ)| ≤ M := le_trans hb0 hW0b
  have h2M : |((r3 * s4 + r4 * s3 : ℤ) : ℝ)| ≤ M := le_trans hb1 hW1b
  have h3M : |((r3 * r4 : ℤ) : ℝ)| ≤ M := le_trans hb2 hW2b
  have h1' : |(s3 : ℝ) * (s4 : ℝ)| ≤ M := by
    simpa [Int.cast_mul] using h1M
  have h2' : |(r3 : ℝ) * (s4 : ℝ) + (r4 : ℝ) * (s3 : ℝ)| ≤ M := by
    simpa [Int.cast_add, Int.cast_mul] using h2M
  have h3' : |(r3 : ℝ) * (r4 : ℝ)| ≤ M := by
    simpa [Int.cast_mul] using h3M
  have hle := vieta_height_lemma (r3 := r3) (s3 := s3) (r4 := r4) (s4 := s4)
    (M := M) hM0 h1' h2' h3'
  have htarget : 2 * M = 40 * (heightL a b) ^ 2 * (height X1 Z1) ^ 2 * (height X2 Z2) ^ 2 := by
    rw [hMdef]
    dsimp only [L, H1, H2]
    ring
  rw [← htarget]
  exact hle

lemma cast_W0_Q (X1 Z1 X2 Z2 : ℤ) :
    ((W0 X1 Z1 X2 Z2 : ℤ) : ℚ) =
      W0 (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) := by
  unfold W0
  push_cast
  ring

lemma cast_W1_Q (a b X1 Z1 X2 Z2 : ℤ) :
    ((W1 a b X1 Z1 X2 Z2 : ℤ) : ℚ) =
      W1 (a : ℚ) (b : ℚ) (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) := by
  unfold W1
  push_cast
  ring

lemma cast_W2_Q (a b X1 Z1 X2 Z2 : ℤ) :
    ((W2 a b X1 Z1 X2 Z2 : ℤ) : ℚ) =
      W2 (a : ℚ) (b : ℚ) (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) := by
  unfold W2
  push_cast
  ring

lemma vieta_parallelogram_log
    (a b X1 Z1 X2 Z2 r3 s3 r4 s4 : ℤ)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hcop3 : Int.gcd r3 s3 = 1) (hcop4 : Int.gcd r4 s4 = 1)
    (hs3 : s3 ≠ 0) (hs4 : s4 ≠ 0)
    (hW0 : W0 X1 Z1 X2 Z2 ≠ 0)
    (h01 : (s3 * s4) * W1 a b X1 Z1 X2 Z2 =
           (r3 * s4 + r4 * s3) * W0 X1 Z1 X2 Z2)
    (h02 : (s3 * s4) * W2 a b X1 Z1 X2 Z2 =
           (r3 * r4) * W0 X1 Z1 X2 Z2) :
    Real.log (height r3 s3) + Real.log (height r4 s4) ≤
      2 * Real.log (height X1 Z1) + 2 * Real.log (height X2 Z2) +
        Real.log (40 * (heightL a b) ^ 2) := by
  have hmult := vieta_parallelogram_height a b X1 Z1 X2 Z2 r3 s3 r4 s4
    hZ1 hZ2 hcop3 hcop4 hs3 hs4 hW0 h01 h02
  have hHr1 : 1 ≤ height r3 s3 := height_ge_one_of_s_ne_zero r3 s3 hs3
  have hHs1 : 1 ≤ height r4 s4 := height_ge_one_of_s_ne_zero r4 s4 hs4
  have hH11 : 1 ≤ height X1 Z1 := height_ge_one_of_s_ne_zero X1 Z1 hZ1
  have hH21 : 1 ≤ height X2 Z2 := height_ge_one_of_s_ne_zero X2 Z2 hZ2
  have hL1 : 1 ≤ heightL a b := heightL_ge_one a b
  have hHrpos : 0 < height r3 s3 := lt_of_lt_of_le zero_lt_one hHr1
  have hHspos : 0 < height r4 s4 := lt_of_lt_of_le zero_lt_one hHs1
  have hH1pos : 0 < height X1 Z1 := lt_of_lt_of_le zero_lt_one hH11
  have hH2pos : 0 < height X2 Z2 := lt_of_lt_of_le zero_lt_one hH21
  have hLpos : 0 < heightL a b := lt_of_lt_of_le zero_lt_one hL1
  have hCpos : 0 < 40 * (heightL a b) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hLpos 2)
  have hH12pos : 0 < (height X1 Z1) ^ 2 := pow_pos hH1pos 2
  have hH22pos : 0 < (height X2 Z2) ^ 2 := pow_pos hH2pos 2
  have hlog := Real.log_le_log (mul_pos hHrpos hHspos) hmult
  rw [Real.log_mul (ne_of_gt hHrpos) (ne_of_gt hHspos)] at hlog
  have hrhs : Real.log (40 * (heightL a b) ^ 2 * (height X1 Z1) ^ 2
        * (height X2 Z2) ^ 2) =
      Real.log (40 * (heightL a b) ^ 2) + 2 * Real.log (height X1 Z1)
        + 2 * Real.log (height X2 Z2) := by
    rw [Real.log_mul (ne_of_gt (mul_pos hCpos hH12pos)) (ne_of_gt hH22pos)]
    rw [Real.log_mul (ne_of_gt hCpos) (ne_of_gt hH12pos)]
    rw [Real.log_pow, Real.log_pow]
    norm_num
  rw [hrhs] at hlog
  linarith [hlog]

/-- End-to-end rational-point version: for rational points on a short
Weierstrass curve with integer coefficients and distinct `x`-coordinates, the
reduced coordinate pairs of `x(P+Q)` and `x(P-Q)` satisfy both the explicit
multiplicative and logarithmic naive-height parallelogram upper bounds. -/
theorem vieta_parallelogram_from_rat_points
    (a b X1 Z1 X2 Z2 : ℤ) (y1 y2 x3 x4 : ℚ)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0)
    (hP : y1 ^ 2 = ((X1 : ℚ) / (Z1 : ℚ)) ^ 3
        + (a : ℚ) * ((X1 : ℚ) / (Z1 : ℚ)) + (b : ℚ))
    (hQ : y2 ^ 2 = ((X2 : ℚ) / (Z2 : ℚ)) ^ 3
        + (a : ℚ) * ((X2 : ℚ) / (Z2 : ℚ)) + (b : ℚ))
    (hx : ((X1 : ℚ) / (Z1 : ℚ)) ≠ ((X2 : ℚ) / (Z2 : ℚ)))
    (hx3 : x3 = ((y2 - y1) / (((X2 : ℚ) / (Z2 : ℚ))
          - ((X1 : ℚ) / (Z1 : ℚ)))) ^ 2
        - ((X1 : ℚ) / (Z1 : ℚ)) - ((X2 : ℚ) / (Z2 : ℚ)))
    (hx4 : x4 = ((-y2 - y1) / (((X2 : ℚ) / (Z2 : ℚ))
          - ((X1 : ℚ) / (Z1 : ℚ)))) ^ 2
        - ((X1 : ℚ) / (Z1 : ℚ)) - ((X2 : ℚ) / (Z2 : ℚ))) :
    ∃ r3 s3 r4 s4 : ℤ,
      Int.gcd r3 s3 = 1 ∧ Int.gcd r4 s4 = 1 ∧
      s3 ≠ 0 ∧ s4 ≠ 0 ∧
      x3 = (r3 : ℚ) / (s3 : ℚ) ∧ x4 = (r4 : ℚ) / (s4 : ℚ) ∧
      height r3 s3 * height r4 s4 ≤
        40 * (heightL a b) ^ 2 * (height X1 Z1) ^ 2 * (height X2 Z2) ^ 2 ∧
      Real.log (height r3 s3) + Real.log (height r4 s4) ≤
        2 * Real.log (height X1 Z1) + 2 * Real.log (height X2 Z2) +
          Real.log (40 * (heightL a b) ^ 2) := by
  let r3 : ℤ := x3.num
  let s3 : ℤ := (x3.den : ℤ)
  let r4 : ℤ := x4.num
  let s4 : ℤ := (x4.den : ℤ)
  refine ⟨r3, s3, r4, s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [r3, s3]
    rw [Int.gcd_eq_natAbs]
    have hred := Nat.coprime_iff_gcd_eq_one.mp (Rat.reduced x3)
    simpa using hred
  · dsimp [r4, s4]
    rw [Int.gcd_eq_natAbs]
    have hred := Nat.coprime_iff_gcd_eq_one.mp (Rat.reduced x4)
    simpa using hred
  · dsimp [s3]
    exact_mod_cast Rat.den_ne_zero x3
  · dsimp [s4]
    exact_mod_cast Rat.den_ne_zero x4
  · dsimp [r3, s3]
    rw [eq_comm]
    push_cast
    exact Rat.num_div_den x3
  · dsimp [r4, s4]
    rw [eq_comm]
    push_cast
    exact Rat.num_div_den x4
  · -- multiplicative height bound
    have hs3int : s3 ≠ 0 := by
      dsimp [s3]
      exact_mod_cast Rat.den_ne_zero x3
    have hs4int : s4 ≠ 0 := by
      dsimp [s4]
      exact_mod_cast Rat.den_ne_zero x4
    have hZ1Q : (Z1 : ℚ) ≠ 0 := by exact_mod_cast hZ1
    have hZ2Q : (Z2 : ℚ) ≠ 0 := by exact_mod_cast hZ2
    have hW0q : W0 (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) ≠ 0 :=
      W0_ne_zero_of_ne (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) hZ1Q hZ2Q hx
    have hW0int : W0 X1 Z1 X2 Z2 ≠ 0 := by
      intro h0
      apply hW0q
      have hc := congrArg (fun z : ℤ => (z : ℚ)) h0
      simpa [cast_W0_Q] using hc
    have hsum_field := x3_add_x4_eq_W1_div_W0 (F := ℚ)
      (a : ℚ) (b : ℚ) (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) y1 y2
      hZ1Q hZ2Q hP hQ hx
    have hprod_field := x3_mul_x4_eq_W2_div_W0 (F := ℚ)
      (a : ℚ) (b : ℚ) (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) y1 y2
      hZ1Q hZ2Q hP hQ hx
    dsimp only at hsum_field hprod_field
    rw [← hx3, ← hx4] at hsum_field hprod_field
    let u0 : ℤ := s3 * s4
    let u1 : ℤ := r3 * s4 + r4 * s3
    let u2 : ℤ := r3 * r4
    let v0 : ℤ := W0 X1 Z1 X2 Z2
    let v1 : ℤ := W1 a b X1 Z1 X2 Z2
    let v2 : ℤ := W2 a b X1 Z1 X2 Z2
    have hden3Q : (x3.den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero x3
    have hden4Q : (x4.den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero x4
    have hx3div : (x3.num : ℚ) / (x3.den : ℚ) = x3 := Rat.num_div_den x3
    have hx4div : (x4.num : ℚ) / (x4.den : ℚ) = x4 := Rat.num_div_den x4
    have hu1u0 : ((u1 : ℤ) : ℚ) / ((u0 : ℤ) : ℚ) =
        (x3.num : ℚ) / (x3.den : ℚ) + (x4.num : ℚ) / (x4.den : ℚ) := by
      dsimp [u0, u1, r3, s3, r4, s4]
      push_cast
      field_simp [hden3Q, hden4Q]
    have hu2u0 : ((u2 : ℤ) : ℚ) / ((u0 : ℤ) : ℚ) =
        ((x3.num : ℚ) / (x3.den : ℚ)) * ((x4.num : ℚ) / (x4.den : ℚ)) := by
      dsimp [u0, u2, r3, s3, r4, s4]
      push_cast
      field_simp [hden3Q, hden4Q]
    have hsum_rat : ((u1 : ℤ) : ℚ) / ((u0 : ℤ) : ℚ) =
        ((v1 : ℤ) : ℚ) / ((v0 : ℤ) : ℚ) := by
      rw [hu1u0, hx3div, hx4div]
      dsimp [v0, v1]
      rw [cast_W1_Q, cast_W0_Q]
      exact hsum_field
    have hprod_rat : ((u2 : ℤ) : ℚ) / ((u0 : ℤ) : ℚ) =
        ((v2 : ℤ) : ℚ) / ((v0 : ℤ) : ℚ) := by
      rw [hu2u0, hx3div, hx4div]
      dsimp [v0, v2]
      rw [cast_W2_Q, cast_W0_Q]
      exact hprod_field
    have hu0Q : ((u0 : ℤ) : ℚ) ≠ 0 := by
      dsimp [u0]
      push_cast
      exact mul_ne_zero hden3Q hden4Q
    have hv0Q : ((v0 : ℤ) : ℚ) ≠ 0 := by
      dsimp [v0]
      rw [cast_W0_Q]
      exact hW0q
    have h01 : u0 * v1 = u1 * v0 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      have hclear := hu0Q
      have hvclear := hv0Q
      field_simp [hu0Q, hv0Q] at hsum_rat
      linarith [hsum_rat]
    have h02 : u0 * v2 = u2 * v0 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      field_simp [hu0Q, hv0Q] at hprod_rat
      linarith [hprod_rat]
    exact vieta_parallelogram_height a b X1 Z1 X2 Z2 r3 s3 r4 s4
      hZ1 hZ2 (by
        dsimp [r3, s3]
        rw [Int.gcd_eq_natAbs]
        have hred := Nat.coprime_iff_gcd_eq_one.mp (Rat.reduced x3)
        simpa using hred)
      (by
        dsimp [r4, s4]
        rw [Int.gcd_eq_natAbs]
        have hred := Nat.coprime_iff_gcd_eq_one.mp (Rat.reduced x4)
        simpa using hred)
      hs3int hs4int hW0int
      (by simpa [u0, u1, v0, v1] using h01)
      (by simpa [u0, u2, v0, v2] using h02)
  · -- logarithmic height bound
    have hs3int : s3 ≠ 0 := by
      dsimp [s3]
      exact_mod_cast Rat.den_ne_zero x3
    have hs4int : s4 ≠ 0 := by
      dsimp [s4]
      exact_mod_cast Rat.den_ne_zero x4
    have hZ1Q : (Z1 : ℚ) ≠ 0 := by exact_mod_cast hZ1
    have hZ2Q : (Z2 : ℚ) ≠ 0 := by exact_mod_cast hZ2
    have hW0q : W0 (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) ≠ 0 :=
      W0_ne_zero_of_ne (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) hZ1Q hZ2Q hx
    have hW0int : W0 X1 Z1 X2 Z2 ≠ 0 := by
      intro h0
      apply hW0q
      have hc := congrArg (fun z : ℤ => (z : ℚ)) h0
      simpa [cast_W0_Q] using hc
    have hsum_field := x3_add_x4_eq_W1_div_W0 (F := ℚ)
      (a : ℚ) (b : ℚ) (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) y1 y2
      hZ1Q hZ2Q hP hQ hx
    have hprod_field := x3_mul_x4_eq_W2_div_W0 (F := ℚ)
      (a : ℚ) (b : ℚ) (X1 : ℚ) (Z1 : ℚ) (X2 : ℚ) (Z2 : ℚ) y1 y2
      hZ1Q hZ2Q hP hQ hx
    dsimp only at hsum_field hprod_field
    rw [← hx3, ← hx4] at hsum_field hprod_field
    let u0 : ℤ := s3 * s4
    let u1 : ℤ := r3 * s4 + r4 * s3
    let u2 : ℤ := r3 * r4
    let v0 : ℤ := W0 X1 Z1 X2 Z2
    let v1 : ℤ := W1 a b X1 Z1 X2 Z2
    let v2 : ℤ := W2 a b X1 Z1 X2 Z2
    have hden3Q : (x3.den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero x3
    have hden4Q : (x4.den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero x4
    have hx3div : (x3.num : ℚ) / (x3.den : ℚ) = x3 := Rat.num_div_den x3
    have hx4div : (x4.num : ℚ) / (x4.den : ℚ) = x4 := Rat.num_div_den x4
    have hu1u0 : ((u1 : ℤ) : ℚ) / ((u0 : ℤ) : ℚ) =
        (x3.num : ℚ) / (x3.den : ℚ) + (x4.num : ℚ) / (x4.den : ℚ) := by
      dsimp [u0, u1, r3, s3, r4, s4]
      push_cast
      field_simp [hden3Q, hden4Q]
    have hu2u0 : ((u2 : ℤ) : ℚ) / ((u0 : ℤ) : ℚ) =
        ((x3.num : ℚ) / (x3.den : ℚ)) * ((x4.num : ℚ) / (x4.den : ℚ)) := by
      dsimp [u0, u2, r3, s3, r4, s4]
      push_cast
      field_simp [hden3Q, hden4Q]
    have hsum_rat : ((u1 : ℤ) : ℚ) / ((u0 : ℤ) : ℚ) =
        ((v1 : ℤ) : ℚ) / ((v0 : ℤ) : ℚ) := by
      rw [hu1u0, hx3div, hx4div]
      dsimp [v0, v1]
      rw [cast_W1_Q, cast_W0_Q]
      exact hsum_field
    have hprod_rat : ((u2 : ℤ) : ℚ) / ((u0 : ℤ) : ℚ) =
        ((v2 : ℤ) : ℚ) / ((v0 : ℤ) : ℚ) := by
      rw [hu2u0, hx3div, hx4div]
      dsimp [v0, v2]
      rw [cast_W2_Q, cast_W0_Q]
      exact hprod_field
    have hu0Q : ((u0 : ℤ) : ℚ) ≠ 0 := by
      dsimp [u0]
      push_cast
      exact mul_ne_zero hden3Q hden4Q
    have hv0Q : ((v0 : ℤ) : ℚ) ≠ 0 := by
      dsimp [v0]
      rw [cast_W0_Q]
      exact hW0q
    have h01 : u0 * v1 = u1 * v0 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      field_simp [hu0Q, hv0Q] at hsum_rat
      linarith [hsum_rat]
    have h02 : u0 * v2 = u2 * v0 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      field_simp [hu0Q, hv0Q] at hprod_rat
      linarith [hprod_rat]
    exact vieta_parallelogram_log a b X1 Z1 X2 Z2 r3 s3 r4 s4
      hZ1 hZ2 (by
        dsimp [r3, s3]
        rw [Int.gcd_eq_natAbs]
        have hred := Nat.coprime_iff_gcd_eq_one.mp (Rat.reduced x3)
        simpa using hred)
      (by
        dsimp [r4, s4]
        rw [Int.gcd_eq_natAbs]
        have hred := Nat.coprime_iff_gcd_eq_one.mp (Rat.reduced x4)
        simpa using hred)
      hs3int hs4int hW0int
      (by simpa [u0, u1, v0, v1] using h01)
      (by simpa [u0, u2, v0, v2] using h02)

end Height

end ECDLP.SilvermanParallelogram

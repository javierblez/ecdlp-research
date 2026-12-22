import Mathlib.Tactic.Ring

namespace B70H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r33 (u : ℤ) : ℤ :=
  u ^ 20 - u ^ 19 + u ^ 17 - u ^ 16 + u ^ 14 - u ^ 13 + u ^ 11 - u ^ 10 + u ^ 9 -
    u ^ 7 + u ^ 6 - u ^ 4 + u ^ 3 - u + 1

def R22 (u : ℤ) : ℤ :=
  u ^ 22 + u ^ 11 + 1

def p3_33 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R22 u + 3 * u

def pi3_33 (u : ℤ) : ℤ × ℤ :=
  (u ^ 12 - u ^ 11 + 2 * u + 1, 2 * u ^ 12 - 2 * u ^ 11 + u - 1)

def ePow11 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x5 := eMul x4 x
  let x10 := eMul x5 x5
  eMul x10 x

/-- Universal `BLS33` (`k = 33, j = 0, D = 3`, `r_33(u) = Φ_33(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^11}` Cubic-Twist Divisibility Theorem. -/
theorem universal_bls33_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_33 u) = 3 * p3_33 u ∧
    2 * (pi3_33 u).1 - (pi3_33 u).2 = 3 * (u + 1) ∧
    p3_33 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 + u + 1) * r33 u ∧
    (r33 u ∣ (u ^ 22 + u ^ 11 + 1) ∧ r33 u ∣ (u ^ 33 - 1)) ∧
    r33 u ∣ eNorm ((ePow11 (pi3_33 u)).1 - 177147, (ePow11 (pi3_33 u)).2) ∧
    r33 u ∣ eNorm ((ePow11 (pi3_33 u)).1 + 177147, (ePow11 (pi3_33 u)).2 + 177147) := by
  have hR22_eq : R22 u = (u ^ 2 + u + 1) * r33 u := by unfold R22 r33; ring
  have hdivR : r33 u ∣ R22 u := ⟨u ^ 2 + u + 1, by rw [hR22_eq]; ring⟩
  have hnorm : eNorm (pi3_33 u) = 3 * p3_33 u := by unfold eNorm pi3_33 p3_33 R22; ring
  have htr : 2 * (pi3_33 u).1 - (pi3_33 u).2 = 3 * (u + 1) := by unfold pi3_33; ring
  have hg1 : p3_33 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 + u + 1) * r33 u := by
    unfold p3_33; rw [hR22_eq]; ring
  have hphi22 : r33 u ∣ (u ^ 22 + u ^ 11 + 1) := hdivR
  have hphi33 : r33 u ∣ (u ^ 33 - 1) :=
    dvd_trans hdivR ⟨u ^ 11 - 1, by unfold R22; ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R22 u ∣ (x.1 - x'.1) → R22 u ∣ (x.2 - x'.2) →
      R22 u ∣ (y.1 - y'.1) → R22 u ∣ (y.2 - y'.2) →
      R22 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R22 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R22 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R22 u * k1 := by rw [h1]
    have hb : b = b' + R22 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R22 u * k2 := by rw [h2]
    have hc : c = c' + R22 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R22 u * k3 := by rw [h3]
    have hd : d = d' + R22 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R22 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R22 u * k1 * k3 - (b' * k4 + k2 * d' + R22 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R22 u * k1 * k4 + (b' * k3 + k2 * c' + R22 u * k2 * k3) -
             (b' * k4 + k2 * d' + R22 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R22 u ∣ (x.1 - x'.1) → R22 u ∣ (x.2 - x'.2) → R22 u ∣ eNorm x' → R22 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R22 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R22 u * k1 := by rw [h1]
    have hb : b = b' + R22 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R22 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R22 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R22 u * k1) ^ 2 - (a' + R22 u * k1) * (b' + R22 u * k2) + (b' + R22 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R22 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R22 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R22 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R22 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_33 u
  set r2 : ℤ × ℤ := (3 * u ^ 13 - 3 * u ^ 11 + 6 * u ^ 2 + 3, 6 * u ^ 13 - 6 * u ^ 11 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (27 * u ^ 15 - 27 * u ^ 11 + 54 * u ^ 4 + 27, 54 * u ^ 15 - 54 * u ^ 11 + 27 * u ^ 4 - 27)
  set r5 : ℤ × ℤ := (81 * u ^ 16 - 81 * u ^ 11 + 162 * u ^ 5 + 81, 162 * u ^ 16 - 162 * u ^ 11 + 81 * u ^ 5 - 81)
  set r10 : ℤ × ℤ := (19683 * u ^ 21 - 19683 * u ^ 11 + 39366 * u ^ 10 + 19683,
                      39366 * u ^ 21 - 39366 * u ^ 11 + 19683 * u ^ 10 - 19683)
  set r11 : ℤ × ℤ := (0, -177147 * u ^ 11 - 177147)
  have h2a : R22 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_33 r2 R22; ring⟩
  have h2b : R22 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_33 r2 R22; ring⟩
  have h4a_aux : R22 u ∣ ((eMul r2 r2).1 - r4.1) :=
    ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 R22; ring⟩
  have h4b_aux : R22 u ∣ ((eMul r2 r2).2 - r4.2) :=
    ⟨0, by unfold eMul r2 r4 R22; ring⟩
  have h4_mul := hcong_mul (eMul p1 p1) (eMul p1 p1) r2 r2 h2a h2b h2a h2b
  have h4a : R22 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).1 - r4.1) := by
    have := Int.dvd_add h4_mul.1 h4a_aux; simpa [sub_add_sub_cancel] using this
  have h4b : R22 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).2 - r4.2) := by
    have := Int.dvd_add h4_mul.2 h4b_aux; simpa [sub_add_sub_cancel] using this
  have h5a_aux : R22 u ∣ ((eMul r4 p1).1 - r5.1) :=
    ⟨-81 * u ^ 5 + 81 * u ^ 4 + 81 * u - 81, by unfold eMul r4 p1 pi3_33 r5 R22; ring⟩
  have h5b_aux : R22 u ∣ ((eMul r4 p1).2 - r5.2) :=
    ⟨0, by unfold eMul r4 p1 pi3_33 r5 R22; ring⟩
  have h5_mul := hcong_mul (eMul (eMul p1 p1) (eMul p1 p1)) p1 r4 p1 h4a h4b (by simp) (by simp)
  have h5a : R22 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1).1 - r5.1) := by
    have := Int.dvd_add h5_mul.1 h5a_aux; simpa [sub_add_sub_cancel] using this
  have h5b : R22 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1).2 - r5.2) := by
    have := Int.dvd_add h5_mul.2 h5b_aux; simpa [sub_add_sub_cancel] using this
  have h10a_aux : R22 u ∣ ((eMul r5 r5).1 - r10.1) :=
    ⟨-19683 * u ^ 10 + 39366 * u ^ 5 - 19683, by unfold eMul r5 r10 R22; ring⟩
  have h10b_aux : R22 u ∣ ((eMul r5 r5).2 - r10.2) :=
    ⟨0, by unfold eMul r5 r10 R22; ring⟩
  have h10_mul := hcong_mul
    (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1)
    (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1) r5 r5 h5a h5b h5a h5b
  have h10a : R22 u ∣ ((eMul (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1)
      (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1)).1 - r10.1) := by
    have := Int.dvd_add h10_mul.1 h10a_aux; simpa [sub_add_sub_cancel] using this
  have h10b : R22 u ∣ ((eMul (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1)
      (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1)).2 - r10.2) := by
    have := Int.dvd_add h10_mul.2 h10b_aux; simpa [sub_add_sub_cancel] using this
  have h11a_aux : R22 u ∣ ((eMul r10 p1).1 - r11.1) :=
    ⟨-59049 * u ^ 11 + 59049 * u ^ 10 + 59049 * u, by unfold eMul r10 p1 pi3_33 r11 R22; ring⟩
  have h11b_aux : R22 u ∣ ((eMul r10 p1).2 - r11.2) :=
    ⟨118098, by unfold eMul r10 p1 pi3_33 r11 R22; ring⟩
  have h11_mul := hcong_mul
    (eMul (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1) (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1))
    p1 r10 p1 h10a h10b (by simp) (by simp)
  have h11a : R22 u ∣ ((ePow11 p1).1 - r11.1) := by
    unfold ePow11; dsimp only
    have := Int.dvd_add h11_mul.1 h11a_aux; simpa [sub_add_sub_cancel] using this
  have h11b : R22 u ∣ ((ePow11 p1).2 - r11.2) := by
    unfold ePow11; dsimp only
    have := Int.dvd_add h11_mul.2 h11b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1_R : R22 u ∣ eNorm ((ePow11 p1).1 - 177147, (ePow11 p1).2) := by
    refine hcong_norm ((ePow11 p1).1 - 177147, (ePow11 p1).2) (r11.1 - 177147, r11.2) (by simpa using h11a) h11b ?_
    exact ⟨31381059609, by unfold eNorm r11 R22; ring⟩
  have hg2_w2_R : R22 u ∣ eNorm ((ePow11 p1).1 + 177147, (ePow11 p1).2 + 177147) := by
    refine hcong_norm ((ePow11 p1).1 + 177147, (ePow11 p1).2 + 177147) (r11.1 + 177147, r11.2 + 177147)
      (by simpa using h11a) (by simpa using h11b) ?_
    exact ⟨31381059609, by unfold eNorm r11 R22; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi22, hphi33⟩, dvd_trans hdivR hg2_1_R, dvd_trans hdivR hg2_w2_R⟩

end B70H_2

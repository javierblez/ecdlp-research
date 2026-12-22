import Mathlib.Tactic.Ring

namespace B75H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r102 (u : ℤ) : ℤ :=
  u ^ 32 + u ^ 31 - u ^ 29 - u ^ 28 + u ^ 26 + u ^ 25 - u ^ 23 - u ^ 22 +
  u ^ 20 + u ^ 19 - u ^ 17 - u ^ 16 - u ^ 15 + u ^ 13 + u ^ 12 - u ^ 10 -
  u ^ 9 + u ^ 7 + u ^ 6 - u ^ 4 - u ^ 3 + u + 1

def R34 (u : ℤ) : ℤ :=
  u ^ 34 - u ^ 17 + 1

def p3_102 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R34 u + 3 * u

def pi3_102 (u : ℤ) : ℤ × ℤ :=
  (u ^ 18 - u ^ 17 + u + 2, 2 * u ^ 18 - 2 * u ^ 17 - u + 1)

def ePow17 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x8 := eMul x4 x4
  let x16 := eMul x8 x8
  eMul x16 x

/-- Universal `BLS102` (`k = 102, j = 0, D = 3`, `r_102(u) = Φ_102(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^17}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls102_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_102 u) = 3 * p3_102 u ∧
    2 * (pi3_102 u).1 - (pi3_102 u).2 = 3 * (u + 1) ∧
    p3_102 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r102 u ∧
    (r102 u ∣ (u ^ 51 + 1) ∧ r102 u ∣ (u ^ 102 - 1)) ∧
    r102 u ∣ eNorm ((ePow17 (pi3_102 u)).1 - 129140163, (ePow17 (pi3_102 u)).2) ∧
    r102 u ∣ eNorm ((ePow17 (pi3_102 u)).1, (ePow17 (pi3_102 u)).2 + 129140163) := by
  have hR34_eq : R34 u = (u ^ 2 - u + 1) * r102 u := by unfold R34 r102; ring
  have hdivR : r102 u ∣ R34 u := ⟨u ^ 2 - u + 1, by rw [hR34_eq]; ring⟩
  have hnorm : eNorm (pi3_102 u) = 3 * p3_102 u := by unfold eNorm pi3_102 p3_102 R34; ring
  have htr : 2 * (pi3_102 u).1 - (pi3_102 u).2 = 3 * (u + 1) := by unfold pi3_102; ring
  have hg1 : p3_102 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r102 u := by
    unfold p3_102; rw [hR34_eq]; ring
  have hphi51 : r102 u ∣ (u ^ 51 + 1) := dvd_trans hdivR ⟨u ^ 17 + 1, by unfold R34; ring⟩
  have hphi102 : r102 u ∣ (u ^ 102 - 1) := dvd_trans hphi51 ⟨u ^ 51 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R34 u ∣ (x.1 - x'.1) → R34 u ∣ (x.2 - x'.2) →
      R34 u ∣ (y.1 - y'.1) → R34 u ∣ (y.2 - y'.2) →
      R34 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R34 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R34 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R34 u * k1 := by rw [h1]
    have hb : b = b' + R34 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R34 u * k2 := by rw [h2]
    have hc : c = c' + R34 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R34 u * k3 := by rw [h3]
    have hd : d = d' + R34 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R34 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R34 u * k1 * k3 - (b' * k4 + k2 * d' + R34 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R34 u * k1 * k4 + (b' * k3 + k2 * c' + R34 u * k2 * k3) -
             (b' * k4 + k2 * d' + R34 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R34 u ∣ (x.1 - x'.1) → R34 u ∣ (x.2 - x'.2) → R34 u ∣ eNorm x' → R34 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R34 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R34 u * k1 := by rw [h1]
    have hb : b = b' + R34 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R34 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R34 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R34 u * k1) ^ 2 - (a' + R34 u * k1) * (b' + R34 u * k2) + (b' + R34 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R34 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R34 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R34 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R34 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_102 u
  set r2 : ℤ × ℤ := (3 * u ^ 19 - 3 * u ^ 17 + 3 * u ^ 2 + 6, 6 * u ^ 19 - 6 * u ^ 17 - 3 * u ^ 2 + 3)
  set r4 : ℤ × ℤ := (27 * u ^ 21 - 27 * u ^ 17 + 27 * u ^ 4 + 54, 54 * u ^ 21 - 54 * u ^ 17 - 27 * u ^ 4 + 27)
  set r8 : ℤ × ℤ := (2187 * u ^ 25 - 2187 * u ^ 17 + 2187 * u ^ 8 + 4374,
                     4374 * u ^ 25 - 4374 * u ^ 17 - 2187 * u ^ 8 + 2187)
  set r16 : ℤ × ℤ := (14348907 * u ^ 33 - 14348907 * u ^ 17 + 14348907 * u ^ 16 + 28697814,
                      28697814 * u ^ 33 - 28697814 * u ^ 17 - 14348907 * u ^ 16 + 14348907)
  set r17 : ℤ × ℤ := (43046721 * u ^ 17 + 43046721, -43046721 * u ^ 17 - 43046721)
  have h2a : R34 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_102 r2 R34; ring⟩
  have h2b : R34 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_102 r2 R34; ring⟩
  have h4a_aux : R34 u ∣ ((eMul r2 r2).1 - r4.1) :=
    ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 R34; ring⟩
  have h4b_aux : R34 u ∣ ((eMul r2 r2).2 - r4.2) :=
    ⟨0, by unfold eMul r2 r4 R34; ring⟩
  have h4_mul := hcong_mul (eMul p1 p1) (eMul p1 p1) r2 r2 h2a h2b h2a h2b
  have h4a : R34 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).1 - r4.1) := by
    have := Int.dvd_add h4_mul.1 h4a_aux; simpa [sub_add_sub_cancel] using this
  have h4b : R34 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).2 - r4.2) := by
    have := Int.dvd_add h4_mul.2 h4b_aux; simpa [sub_add_sub_cancel] using this
  have h8a_aux : R34 u ∣ ((eMul r4 r4).1 - r8.1) :=
    ⟨-2187 * u ^ 8 + 4374 * u ^ 4 - 2187, by unfold eMul r4 r8 R34; ring⟩
  have h8b_aux : R34 u ∣ ((eMul r4 r4).2 - r8.2) :=
    ⟨0, by unfold eMul r4 r8 R34; ring⟩
  have h8_mul := hcong_mul
    (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1)) r4 r4 h4a h4b h4a h4b
  have h8a : R34 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1))).1 - r8.1) := by
    have := Int.dvd_add h8_mul.1 h8a_aux; simpa [sub_add_sub_cancel] using this
  have h8b : R34 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1))).2 - r8.2) := by
    have := Int.dvd_add h8_mul.2 h8b_aux; simpa [sub_add_sub_cancel] using this
  have h16a_aux : R34 u ∣ ((eMul r8 r8).1 - r16.1) :=
    ⟨-14348907 * u ^ 16 + 28697814 * u ^ 8 - 14348907, by unfold eMul r8 r16 R34; ring⟩
  have h16b_aux : R34 u ∣ ((eMul r8 r8).2 - r16.2) :=
    ⟨0, by unfold eMul r8 r16 R34; ring⟩
  have h16_mul := hcong_mul
    (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1)))
    (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1))) r8 r8 h8a h8b h8a h8b
  have h16a : R34 u ∣ ((eMul (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1)))
                             (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1)))).1 - r16.1) := by
    have := Int.dvd_add h16_mul.1 h16a_aux; simpa [sub_add_sub_cancel] using this
  have h16b : R34 u ∣ ((eMul (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1)))
                             (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1)))).2 - r16.2) := by
    have := Int.dvd_add h16_mul.2 h16b_aux; simpa [sub_add_sub_cancel] using this
  have h17a_aux : R34 u ∣ ((eMul r16 p1).1 - r17.1) :=
    ⟨-43046721 * u ^ 17 + 43046721 * u ^ 16 + 43046721 * u, by unfold eMul r16 p1 pi3_102 r17 R34; ring⟩
  have h17b_aux : R34 u ∣ ((eMul r16 p1).2 - r17.2) :=
    ⟨86093442, by unfold eMul r16 p1 pi3_102 r17 R34; ring⟩
  have h17_mul := hcong_mul
    (eMul (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1)))
          (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1))))
    p1 r16 p1 h16a h16b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h17a : R34 u ∣ ((ePow17 p1).1 - r17.1) := by
    unfold ePow17; dsimp only
    have := Int.dvd_add h17_mul.1 h17a_aux; simpa [sub_add_sub_cancel] using this
  have h17b : R34 u ∣ ((ePow17 p1).2 - r17.2) := by
    unfold ePow17; dsimp only
    have := Int.dvd_add h17_mul.2 h17b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r102 u ∣ eNorm ((ePow17 p1).1 - 129140163, (ePow17 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow17 p1).1 - 129140163, (ePow17 p1).2) (r17.1 - 129140163, r17.2) (by simpa using h17a) h17b ?_
    exact ⟨5559060566555523, by unfold eNorm r17 R34; ring⟩
  have hg2_mw : r102 u ∣ eNorm ((ePow17 p1).1, (ePow17 p1).2 + 129140163) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow17 p1).1, (ePow17 p1).2 + 129140163) (r17.1, r17.2 + 129140163) h17a (by simpa using h17b) ?_
    exact ⟨5559060566555523, by unfold eNorm r17 R34; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi51, hphi102⟩, hg2_1, hg2_mw⟩

end B75H_2

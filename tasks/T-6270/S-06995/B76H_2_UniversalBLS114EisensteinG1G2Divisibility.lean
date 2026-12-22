import Mathlib.Tactic.Ring

namespace B76H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r114 (u : ℤ) : ℤ :=
  u ^ 36 + u ^ 35 - u ^ 33 - u ^ 32 + u ^ 30 + u ^ 29 - u ^ 27 - u ^ 26 +
  u ^ 24 + u ^ 23 - u ^ 21 - u ^ 20 + u ^ 18 - u ^ 16 - u ^ 15 + u ^ 13 +
  u ^ 12 - u ^ 10 - u ^ 9 + u ^ 7 + u ^ 6 - u ^ 4 - u ^ 3 + u + 1

def R38 (u : ℤ) : ℤ :=
  u ^ 38 - u ^ 19 + 1

def p3_114 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R38 u + 3 * u

def pi3_114 (u : ℤ) : ℤ × ℤ :=
  (u ^ 20 - u ^ 19 + u + 2, 2 * u ^ 20 - 2 * u ^ 19 - u + 1)

def ePow19 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x8 := eMul x4 x4
  let x16 := eMul x8 x8
  let x18 := eMul x16 x2
  eMul x18 x

/-- Universal `BLS114` (`k = 114, j = 0, D = 3`, `r_114(u) = Φ_114(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^19}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls114_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_114 u) = 3 * p3_114 u ∧
    2 * (pi3_114 u).1 - (pi3_114 u).2 = 3 * (u + 1) ∧
    p3_114 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r114 u ∧
    (r114 u ∣ (u ^ 57 + 1) ∧ r114 u ∣ (u ^ 114 - 1)) ∧
    r114 u ∣ eNorm ((ePow19 (pi3_114 u)).1 - 1162261467, (ePow19 (pi3_114 u)).2) ∧
    r114 u ∣ eNorm ((ePow19 (pi3_114 u)).1, (ePow19 (pi3_114 u)).2 + 1162261467) := by
  have hR38_eq : R38 u = (u ^ 2 - u + 1) * r114 u := by unfold R38 r114; ring
  have hdivR : r114 u ∣ R38 u := ⟨u ^ 2 - u + 1, by rw [hR38_eq]; ring⟩
  have hnorm : eNorm (pi3_114 u) = 3 * p3_114 u := by unfold eNorm pi3_114 p3_114 R38; ring
  have htr : 2 * (pi3_114 u).1 - (pi3_114 u).2 = 3 * (u + 1) := by unfold pi3_114; ring
  have hg1 : p3_114 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r114 u := by
    unfold p3_114; rw [hR38_eq]; ring
  have hphi57 : r114 u ∣ (u ^ 57 + 1) := dvd_trans hdivR ⟨u ^ 19 + 1, by unfold R38; ring⟩
  have hphi114 : r114 u ∣ (u ^ 114 - 1) := dvd_trans hphi57 ⟨u ^ 57 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R38 u ∣ (x.1 - x'.1) → R38 u ∣ (x.2 - x'.2) →
      R38 u ∣ (y.1 - y'.1) → R38 u ∣ (y.2 - y'.2) →
      R38 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R38 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R38 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R38 u * k1 := by rw [h1]
    have hb : b = b' + R38 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R38 u * k2 := by rw [h2]
    have hc : c = c' + R38 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R38 u * k3 := by rw [h3]
    have hd : d = d' + R38 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R38 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R38 u * k1 * k3 - (b' * k4 + k2 * d' + R38 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R38 u * k1 * k4 + (b' * k3 + k2 * c' + R38 u * k2 * k3) -
             (b' * k4 + k2 * d' + R38 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R38 u ∣ (x.1 - x'.1) → R38 u ∣ (x.2 - x'.2) → R38 u ∣ eNorm x' → R38 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R38 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R38 u * k1 := by rw [h1]
    have hb : b = b' + R38 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R38 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R38 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R38 u * k1) ^ 2 - (a' + R38 u * k1) * (b' + R38 u * k2) + (b' + R38 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R38 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R38 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R38 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R38 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_114 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x8 := eMul x4 x4
  set x16 := eMul x8 x8
  set x18 := eMul x16 x2
  set r2 : ℤ × ℤ := (3 * u ^ 21 - 3 * u ^ 19 + 3 * u ^ 2 + 6, 6 * u ^ 21 - 6 * u ^ 19 - 3 * u ^ 2 + 3)
  set r4 : ℤ × ℤ := (27 * u ^ 23 - 27 * u ^ 19 + 27 * u ^ 4 + 54, 54 * u ^ 23 - 54 * u ^ 19 - 27 * u ^ 4 + 27)
  set r8 : ℤ × ℤ := (2187 * u ^ 27 - 2187 * u ^ 19 + 2187 * u ^ 8 + 4374,
                     4374 * u ^ 27 - 4374 * u ^ 19 - 2187 * u ^ 8 + 2187)
  set r16 : ℤ × ℤ := (14348907 * u ^ 35 - 14348907 * u ^ 19 + 14348907 * u ^ 16 + 28697814,
                      28697814 * u ^ 35 - 28697814 * u ^ 19 - 14348907 * u ^ 16 + 14348907)
  set r18 : ℤ × ℤ := (129140163 * u ^ 37 - 129140163 * u ^ 19 + 129140163 * u ^ 18 + 258280326,
                      258280326 * u ^ 37 - 258280326 * u ^ 19 - 129140163 * u ^ 18 + 129140163)
  set r19 : ℤ × ℤ := (387420489 * u ^ 19 + 387420489, -387420489 * u ^ 19 - 387420489)
  have h2a : R38 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_114 r2 R38; ring⟩
  have h2b : R38 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_114 r2 R38; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R38 u ∣ (x4.1 - r4.1) := by
    have haux : R38 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 R38; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R38 u ∣ (x4.2 - r4.2) := by
    have haux : R38 u ∣ ((eMul r2 r2).2 - r4.2) :=
      ⟨0, by unfold eMul r2 r4 R38; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h8_mul := hcong_mul x4 x4 r4 r4 h4a h4b h4a h4b
  have h8a : R38 u ∣ (x8.1 - r8.1) := by
    have haux : R38 u ∣ ((eMul r4 r4).1 - r8.1) :=
      ⟨-2187 * u ^ 8 + 4374 * u ^ 4 - 2187, by unfold eMul r4 r8 R38; ring⟩
    have := Int.dvd_add h8_mul.1 haux; simpa [x8, sub_add_sub_cancel] using this
  have h8b : R38 u ∣ (x8.2 - r8.2) := by
    have haux : R38 u ∣ ((eMul r4 r4).2 - r8.2) :=
      ⟨0, by unfold eMul r4 r8 R38; ring⟩
    have := Int.dvd_add h8_mul.2 haux; simpa [x8, sub_add_sub_cancel] using this
  have h16_mul := hcong_mul x8 x8 r8 r8 h8a h8b h8a h8b
  have h16a : R38 u ∣ (x16.1 - r16.1) := by
    have haux : R38 u ∣ ((eMul r8 r8).1 - r16.1) :=
      ⟨-14348907 * u ^ 16 + 28697814 * u ^ 8 - 14348907, by unfold eMul r8 r16 R38; ring⟩
    have := Int.dvd_add h16_mul.1 haux; simpa [x16, sub_add_sub_cancel] using this
  have h16b : R38 u ∣ (x16.2 - r16.2) := by
    have haux : R38 u ∣ ((eMul r8 r8).2 - r16.2) :=
      ⟨0, by unfold eMul r8 r16 R38; ring⟩
    have := Int.dvd_add h16_mul.2 haux; simpa [x16, sub_add_sub_cancel] using this
  have h18_mul := hcong_mul x16 x2 r16 r2 h16a h16b h2a h2b
  have h18a : R38 u ∣ (x18.1 - r18.1) := by
    have haux : R38 u ∣ ((eMul r16 r2).1 - r18.1) :=
      ⟨-129140163 * u ^ 18 + 129140163 * u ^ 16 + 129140163 * u ^ 2 - 129140163,
       by unfold eMul r16 r2 r18 R38; ring⟩
    have := Int.dvd_add h18_mul.1 haux; simpa [x18, sub_add_sub_cancel] using this
  have h18b : R38 u ∣ (x18.2 - r18.2) := by
    have haux : R38 u ∣ ((eMul r16 r2).2 - r18.2) :=
      ⟨0, by unfold eMul r16 r2 r18 R38; ring⟩
    have := Int.dvd_add h18_mul.2 haux; simpa [x18, sub_add_sub_cancel] using this
  have h19_mul := hcong_mul x18 p1 r18 p1 h18a h18b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h19a : R38 u ∣ ((ePow19 p1).1 - r19.1) := by
    have haux : R38 u ∣ ((eMul r18 p1).1 - r19.1) :=
      ⟨-387420489 * u ^ 19 + 387420489 * u ^ 18 + 387420489 * u,
       by unfold eMul r18 p1 pi3_114 r19 R38; ring⟩
    have heq : ePow19 p1 = eMul x18 p1 := rfl
    rw [heq]; have := Int.dvd_add h19_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have h19b : R38 u ∣ ((ePow19 p1).2 - r19.2) := by
    have haux : R38 u ∣ ((eMul r18 p1).2 - r19.2) :=
      ⟨774840978, by unfold eMul r18 p1 pi3_114 r19 R38; ring⟩
    have heq : ePow19 p1 = eMul x18 p1 := rfl
    rw [heq]; have := Int.dvd_add h19_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r114 u ∣ eNorm ((ePow19 p1).1 - 1162261467, (ePow19 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow19 p1).1 - 1162261467, (ePow19 p1).2) (r19.1 - 1162261467, r19.2) (by simpa using h19a) h19b ?_
    exact ⟨450283905890997363, by unfold eNorm r19 R38; ring⟩
  have hg2_mw : r114 u ∣ eNorm ((ePow19 p1).1, (ePow19 p1).2 + 1162261467) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow19 p1).1, (ePow19 p1).2 + 1162261467) (r19.1, r19.2 + 1162261467) h19a (by simpa using h19b) ?_
    exact ⟨450283905890997363, by unfold eNorm r19 R38; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi57, hphi114⟩, hg2_1, hg2_mw⟩

end B76H_2

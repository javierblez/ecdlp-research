import Mathlib.Tactic.Ring

namespace B79H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r138 (u : ℤ) : ℤ :=
  u ^ 44 + u ^ 43 - u ^ 41 - u ^ 40 + u ^ 38 + u ^ 37 - u ^ 35 - u ^ 34 + u ^ 32 + u ^ 31 - u ^ 29 - u ^ 28 + u ^ 26 + u ^ 25 - u ^ 23 - u ^ 22 - u ^ 21 + u ^ 19 + u ^ 18 - u ^ 16 - u ^ 15 + u ^ 13 + u ^ 12 - u ^ 10 - u ^ 9 + u ^ 7 + u ^ 6 - u ^ 4 - u ^ 3 + u + 1

def R46 (u : ℤ) : ℤ :=
  u ^ 46 - u ^ 23 + 1

def p3_138 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R46 u + 3 * u

def pi3_138 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 24 + u ^ 23 + 2 * u + 1, -2 * u ^ 24 + 2 * u ^ 23 + u - 1)

def ePow23 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x5 := eMul x4 x
  let x10 := eMul x5 x5
  let x11 := eMul x10 x
  let x22 := eMul x11 x11
  eMul x22 x

/-- Universal `BLS138` (`k = 138, j = 0, D = 3`, `r_138(u) = Φ_138(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^23}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls138_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_138 u) = 3 * p3_138 u ∧
    2 * (pi3_138 u).1 - (pi3_138 u).2 = 3 * (u + 1) ∧
    p3_138 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r138 u ∧
    (r138 u ∣ (u ^ 69 + 1) ∧ r138 u ∣ (u ^ 138 - 1)) ∧
    r138 u ∣ eNorm ((ePow23 (pi3_138 u)).1 - 94143178827, (ePow23 (pi3_138 u)).2) ∧
    r138 u ∣ eNorm ((ePow23 (pi3_138 u)).1 - 94143178827, (ePow23 (pi3_138 u)).2 - 94143178827) := by
  have hR_eq : R46 u = (u ^ 2 - u + 1) * r138 u := by unfold R46 r138; ring
  have hdivR : r138 u ∣ R46 u := ⟨u ^ 2 - u + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_138 u) = 3 * p3_138 u := by unfold eNorm pi3_138 p3_138 R46; ring
  have htr : 2 * (pi3_138 u).1 - (pi3_138 u).2 = 3 * (u + 1) := by unfold pi3_138; ring
  have hg1 : p3_138 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r138 u := by
    unfold p3_138; rw [hR_eq]; ring
  have hphi_mid : r138 u ∣ (u ^ 69 + 1) := dvd_trans hdivR ⟨u ^ 23 + 1, by unfold R46; ring⟩
  have hphi_k : r138 u ∣ (u ^ 138 - 1) := dvd_trans hphi_mid ⟨u ^ 69 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R46 u ∣ (x.1 - x'.1) → R46 u ∣ (x.2 - x'.2) →
      R46 u ∣ (y.1 - y'.1) → R46 u ∣ (y.2 - y'.2) →
      R46 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R46 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R46 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R46 u * k1 := by rw [h1]
    have hb : b = b' + R46 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R46 u * k2 := by rw [h2]
    have hc : c = c' + R46 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R46 u * k3 := by rw [h3]
    have hd : d = d' + R46 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R46 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R46 u * k1 * k3 - (b' * k4 + k2 * d' + R46 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R46 u * k1 * k4 + (b' * k3 + k2 * c' + R46 u * k2 * k3) -
             (b' * k4 + k2 * d' + R46 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R46 u ∣ (x.1 - x'.1) → R46 u ∣ (x.2 - x'.2) → R46 u ∣ eNorm x' → R46 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R46 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R46 u * k1 := by rw [h1]
    have hb : b = b' + R46 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R46 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R46 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R46 u * k1) ^ 2 - (a' + R46 u * k1) * (b' + R46 u * k2) + (b' + R46 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R46 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R46 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R46 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R46 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_138 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x5 := eMul x4 p1
  set x10 := eMul x5 x5
  set x11 := eMul x10 p1
  set x22 := eMul x11 x11
  set r2 : ℤ × ℤ := (-3 * u ^ 25 + 3 * u ^ 23 + 6 * u ^ 2 + 3, -6 * u ^ 25 + 6 * u ^ 23 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (-27 * u ^ 27 + 27 * u ^ 23 + 54 * u ^ 4 + 27, -54 * u ^ 27 + 54 * u ^ 23 + 27 * u ^ 4 - 27)
  set r5 : ℤ × ℤ := (-81 * u ^ 28 + 81 * u ^ 23 + 162 * u ^ 5 + 81, -162 * u ^ 28 + 162 * u ^ 23 + 81 * u ^ 5 - 81)
  set r10 : ℤ × ℤ := (-19683 * u ^ 33 + 19683 * u ^ 23 + 39366 * u ^ 10 + 19683, -39366 * u ^ 33 + 39366 * u ^ 23 + 19683 * u ^ 10 - 19683)
  set r11 : ℤ × ℤ := (-59049 * u ^ 34 + 59049 * u ^ 23 + 118098 * u ^ 11 + 59049, -118098 * u ^ 34 + 118098 * u ^ 23 + 59049 * u ^ 11 - 59049)
  set r22 : ℤ × ℤ := (-10460353203 * u ^ 45 + 10460353203 * u ^ 23 + 20920706406 * u ^ 22 + 10460353203, -20920706406 * u ^ 45 + 20920706406 * u ^ 23 + 10460353203 * u ^ 22 - 10460353203)
  set r23 : ℤ × ℤ := (62762119218 * u ^ 23 + 62762119218, 31381059609 * u ^ 23 + 31381059609)
  have h2a : R46 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_138 r2 R46; ring⟩
  have h2b : R46 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_138 r2 R46; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R46 u ∣ (x4.1 - r4.1) := by
    have haux : R46 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold R46 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R46 u ∣ (x4.2 - r4.2) := by
    have haux : R46 u ∣ ((eMul r2 r2).2 - r4.2) :=
      ⟨0, by unfold R46 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h5_mul := hcong_mul x4 p1 r4 p1 h4a h4b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h5a : R46 u ∣ (x5.1 - r5.1) := by
    have haux : R46 u ∣ ((eMul r4 p1).1 - r5.1) :=
      ⟨-81 * u ^ 5 + 81 * u ^ 4 + 81 * u - 81, by unfold eMul p1 pi3_138 R46 r4 r5; ring⟩
    have := Int.dvd_add h5_mul.1 haux; simpa [x5, sub_add_sub_cancel] using this
  have h5b : R46 u ∣ (x5.2 - r5.2) := by
    have haux : R46 u ∣ ((eMul r4 p1).2 - r5.2) :=
      ⟨0, by unfold eMul p1 pi3_138 R46 r4 r5; ring⟩
    have := Int.dvd_add h5_mul.2 haux; simpa [x5, sub_add_sub_cancel] using this
  have h10_mul := hcong_mul x5 x5 r5 r5 h5a h5b h5a h5b
  have h10a : R46 u ∣ (x10.1 - r10.1) := by
    have haux : R46 u ∣ ((eMul r5 r5).1 - r10.1) :=
      ⟨-19683 * u ^ 10 + 39366 * u ^ 5 - 19683, by unfold R46 eMul r10 r5; ring⟩
    have := Int.dvd_add h10_mul.1 haux; simpa [x10, sub_add_sub_cancel] using this
  have h10b : R46 u ∣ (x10.2 - r10.2) := by
    have haux : R46 u ∣ ((eMul r5 r5).2 - r10.2) :=
      ⟨0, by unfold R46 eMul r10 r5; ring⟩
    have := Int.dvd_add h10_mul.2 haux; simpa [x10, sub_add_sub_cancel] using this
  have h11_mul := hcong_mul x10 p1 r10 p1 h10a h10b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h11a : R46 u ∣ (x11.1 - r11.1) := by
    have haux : R46 u ∣ ((eMul r10 p1).1 - r11.1) :=
      ⟨-59049 * u ^ 11 + 59049 * u ^ 10 + 59049 * u - 59049, by unfold eMul p1 pi3_138 R46 r10 r11; ring⟩
    have := Int.dvd_add h11_mul.1 haux; simpa [x11, sub_add_sub_cancel] using this
  have h11b : R46 u ∣ (x11.2 - r11.2) := by
    have haux : R46 u ∣ ((eMul r10 p1).2 - r11.2) :=
      ⟨0, by unfold eMul p1 pi3_138 R46 r10 r11; ring⟩
    have := Int.dvd_add h11_mul.2 haux; simpa [x11, sub_add_sub_cancel] using this
  have h22_mul := hcong_mul x11 x11 r11 r11 h11a h11b h11a h11b
  have h22a : R46 u ∣ (x22.1 - r22.1) := by
    have haux : R46 u ∣ ((eMul r11 r11).1 - r22.1) :=
      ⟨-10460353203 * u ^ 22 + 20920706406 * u ^ 11 - 10460353203, by unfold R46 eMul r11 r22; ring⟩
    have := Int.dvd_add h22_mul.1 haux; simpa [x22, sub_add_sub_cancel] using this
  have h22b : R46 u ∣ (x22.2 - r22.2) := by
    have haux : R46 u ∣ ((eMul r11 r11).2 - r22.2) :=
      ⟨0, by unfold R46 eMul r11 r22; ring⟩
    have := Int.dvd_add h22_mul.2 haux; simpa [x22, sub_add_sub_cancel] using this
  have h23_mul := hcong_mul x22 p1 r22 p1 h22a h22b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R46 u ∣ ((ePow23 p1).1 - r23.1) := by
    have haux : R46 u ∣ ((eMul r22 p1).1 - r23.1) :=
      ⟨-31381059609 * u ^ 23 + 31381059609 * u ^ 22 + 31381059609 * u - 62762119218, by unfold eMul p1 pi3_138 R46 r22 r23; ring⟩
    have heq : ePow23 p1 = eMul x22 p1 := rfl
    rw [heq]; have := Int.dvd_add h23_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R46 u ∣ ((ePow23 p1).2 - r23.2) := by
    have haux : R46 u ∣ ((eMul r22 p1).2 - r23.2) :=
      ⟨-62762119218, by unfold eMul p1 pi3_138 R46 r22 r23; ring⟩
    have heq : ePow23 p1 = eMul x22 p1 := rfl
    rw [heq]; have := Int.dvd_add h23_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r138 u ∣ eNorm ((ePow23 p1).1 - 94143178827, (ePow23 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow23 p1).1 - 94143178827, (ePow23 p1).2) (r23.1 - 94143178827, r23.2) (by simpa using hma) hmb ?_
    exact ⟨2954312706550833698643, by unfold eNorm r23 R46; ring⟩
  have hg2_2 : r138 u ∣ eNorm ((ePow23 (p1)).1 - 94143178827, (ePow23 (p1)).2 - 94143178827) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow23 (p1)).1 - 94143178827, (ePow23 (p1)).2 - 94143178827) (r23.1 - 94143178827, r23.2 - 94143178827) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨2954312706550833698643, by unfold eNorm r23 R46; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B79H_2

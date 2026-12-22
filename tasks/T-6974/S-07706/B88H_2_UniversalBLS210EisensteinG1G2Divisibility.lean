import Mathlib.Tactic.Ring

namespace B88H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r210 (u : ℤ) : ℤ :=
  u ^ 48 - u ^ 47 + u ^ 46 + u ^ 43 - u ^ 42 + 2 * u ^ 41 - u ^ 40 + u ^ 39 + u ^ 36 - u ^ 35 + u ^ 34 - u ^ 33 + u ^ 32 - u ^ 31 - u ^ 28 - u ^ 26 - u ^ 24 - u ^ 22 - u ^ 20 - u ^ 17 + u ^ 16 - u ^ 15 + u ^ 14 - u ^ 13 + u ^ 12 + u ^ 9 - u ^ 8 + 2 * u ^ 7 - u ^ 6 + u ^ 5 + u ^ 2 - u + 1

def R70 (u : ℤ) : ℤ :=
  u ^ 70 - u ^ 35 + 1

def p3_210 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R70 u + 3 * u

def pi3_210 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 36 + u ^ 35 + 2 * u + 1, -2 * u ^ 36 + 2 * u ^ 35 + u - 1)

def ePow35 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x8 := eMul x4 x4
  let x16 := eMul x8 x8
  let x17 := eMul x16 x
  let x34 := eMul x17 x17
  eMul x34 x

/-- Universal `BLS210` (`k = 210, j = 0, D = 3`, `r_210(u) = Φ_210(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^35}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls210_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_210 u) = 3 * p3_210 u ∧
    2 * (pi3_210 u).1 - (pi3_210 u).2 = 3 * (u + 1) ∧
    p3_210 u - 3 * u = (u - 1) ^ 2 * (u ^ 22 + u ^ 21 - u ^ 19 - u ^ 18 - u ^ 17 + u ^ 12 + u ^ 11 + u ^ 10 - u ^ 5 - u ^ 4 - u ^ 3 + u + 1) * r210 u ∧
    (r210 u ∣ (u ^ 105 + 1) ∧ r210 u ∣ (u ^ 210 - 1)) ∧
    r210 u ∣ eNorm ((ePow35 (pi3_210 u)).1 - 50031545098999707, (ePow35 (pi3_210 u)).2) ∧
    r210 u ∣ eNorm ((ePow35 (pi3_210 u)).1 - 50031545098999707, (ePow35 (pi3_210 u)).2 - 50031545098999707) := by
  have hR_eq : R70 u = (u ^ 22 + u ^ 21 - u ^ 19 - u ^ 18 - u ^ 17 + u ^ 12 + u ^ 11 + u ^ 10 - u ^ 5 - u ^ 4 - u ^ 3 + u + 1) * r210 u := by unfold R70 r210; ring
  have hdivR : r210 u ∣ R70 u := ⟨u ^ 22 + u ^ 21 - u ^ 19 - u ^ 18 - u ^ 17 + u ^ 12 + u ^ 11 + u ^ 10 - u ^ 5 - u ^ 4 - u ^ 3 + u + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_210 u) = 3 * p3_210 u := by unfold eNorm pi3_210 p3_210 R70; ring
  have htr : 2 * (pi3_210 u).1 - (pi3_210 u).2 = 3 * (u + 1) := by unfold pi3_210; ring
  have hg1 : p3_210 u - 3 * u = (u - 1) ^ 2 * (u ^ 22 + u ^ 21 - u ^ 19 - u ^ 18 - u ^ 17 + u ^ 12 + u ^ 11 + u ^ 10 - u ^ 5 - u ^ 4 - u ^ 3 + u + 1) * r210 u := by
    unfold p3_210; rw [hR_eq]; ring
  have hphi_mid : r210 u ∣ (u ^ 105 + 1) := dvd_trans hdivR ⟨u ^ 35 + 1, by unfold R70; ring⟩
  have hphi_k : r210 u ∣ (u ^ 210 - 1) := dvd_trans hphi_mid ⟨u ^ 105 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R70 u ∣ (x.1 - x'.1) → R70 u ∣ (x.2 - x'.2) →
      R70 u ∣ (y.1 - y'.1) → R70 u ∣ (y.2 - y'.2) →
      R70 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R70 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R70 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R70 u * k1 := by rw [h1]
    have hb : b = b' + R70 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R70 u * k2 := by rw [h2]
    have hc : c = c' + R70 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R70 u * k3 := by rw [h3]
    have hd : d = d' + R70 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R70 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R70 u * k1 * k3 - (b' * k4 + k2 * d' + R70 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R70 u * k1 * k4 + (b' * k3 + k2 * c' + R70 u * k2 * k3) -
             (b' * k4 + k2 * d' + R70 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R70 u ∣ (x.1 - x'.1) → R70 u ∣ (x.2 - x'.2) → R70 u ∣ eNorm x' → R70 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R70 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R70 u * k1 := by rw [h1]
    have hb : b = b' + R70 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R70 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R70 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R70 u * k1) ^ 2 - (a' + R70 u * k1) * (b' + R70 u * k2) + (b' + R70 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R70 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R70 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R70 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R70 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_210 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x8 := eMul x4 x4
  set x16 := eMul x8 x8
  set x17 := eMul x16 p1
  set x34 := eMul x17 x17
  set r2 : ℤ × ℤ := (-3 * u ^ 37 + 3 * u ^ 35 + 6 * u ^ 2 + 3, -6 * u ^ 37 + 6 * u ^ 35 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (-27 * u ^ 39 + 27 * u ^ 35 + 54 * u ^ 4 + 27, -54 * u ^ 39 + 54 * u ^ 35 + 27 * u ^ 4 - 27)
  set r8 : ℤ × ℤ := (-2187 * u ^ 43 + 2187 * u ^ 35 + 4374 * u ^ 8 + 2187, -4374 * u ^ 43 + 4374 * u ^ 35 + 2187 * u ^ 8 - 2187)
  set r16 : ℤ × ℤ := (-14348907 * u ^ 51 + 14348907 * u ^ 35 + 28697814 * u ^ 16 + 14348907, -28697814 * u ^ 51 + 28697814 * u ^ 35 + 14348907 * u ^ 16 - 14348907)
  set r17 : ℤ × ℤ := (-43046721 * u ^ 52 + 43046721 * u ^ 35 + 86093442 * u ^ 17 + 43046721, -86093442 * u ^ 52 + 86093442 * u ^ 35 + 43046721 * u ^ 17 - 43046721)
  set r34 : ℤ × ℤ := (-5559060566555523 * u ^ 69 + 5559060566555523 * u ^ 35 + 11118121133111046 * u ^ 34 + 5559060566555523, -11118121133111046 * u ^ 69 + 11118121133111046 * u ^ 35 + 5559060566555523 * u ^ 34 - 5559060566555523)
  set r35 : ℤ × ℤ := (33354363399333138 * u ^ 35 + 33354363399333138, 16677181699666569 * u ^ 35 + 16677181699666569)
  have h2a : R70 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_210 r2 R70; ring⟩
  have h2b : R70 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_210 r2 R70; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R70 u ∣ (x4.1 - r4.1) := by
    have haux : R70 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold R70 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R70 u ∣ (x4.2 - r4.2) := by
    have haux : R70 u ∣ ((eMul r2 r2).2 - r4.2) :=
      ⟨0, by unfold R70 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h8_mul := hcong_mul x4 x4 r4 r4 h4a h4b h4a h4b
  have h8a : R70 u ∣ (x8.1 - r8.1) := by
    have haux : R70 u ∣ ((eMul r4 r4).1 - r8.1) :=
      ⟨-2187 * u ^ 8 + 4374 * u ^ 4 - 2187, by unfold R70 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.1 haux; simpa [x8, sub_add_sub_cancel] using this
  have h8b : R70 u ∣ (x8.2 - r8.2) := by
    have haux : R70 u ∣ ((eMul r4 r4).2 - r8.2) :=
      ⟨0, by unfold R70 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.2 haux; simpa [x8, sub_add_sub_cancel] using this
  have h16_mul := hcong_mul x8 x8 r8 r8 h8a h8b h8a h8b
  have h16a : R70 u ∣ (x16.1 - r16.1) := by
    have haux : R70 u ∣ ((eMul r8 r8).1 - r16.1) :=
      ⟨-14348907 * u ^ 16 + 28697814 * u ^ 8 - 14348907, by unfold R70 eMul r16 r8; ring⟩
    have := Int.dvd_add h16_mul.1 haux; simpa [x16, sub_add_sub_cancel] using this
  have h16b : R70 u ∣ (x16.2 - r16.2) := by
    have haux : R70 u ∣ ((eMul r8 r8).2 - r16.2) :=
      ⟨0, by unfold R70 eMul r16 r8; ring⟩
    have := Int.dvd_add h16_mul.2 haux; simpa [x16, sub_add_sub_cancel] using this
  have h17_mul := hcong_mul x16 p1 r16 p1 h16a h16b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h17a : R70 u ∣ (x17.1 - r17.1) := by
    have haux : R70 u ∣ ((eMul r16 p1).1 - r17.1) :=
      ⟨-43046721 * u ^ 17 + 43046721 * u ^ 16 + 43046721 * u - 43046721, by unfold eMul p1 pi3_210 R70 r16 r17; ring⟩
    have := Int.dvd_add h17_mul.1 haux; simpa [x17, sub_add_sub_cancel] using this
  have h17b : R70 u ∣ (x17.2 - r17.2) := by
    have haux : R70 u ∣ ((eMul r16 p1).2 - r17.2) :=
      ⟨0, by unfold eMul p1 pi3_210 R70 r16 r17; ring⟩
    have := Int.dvd_add h17_mul.2 haux; simpa [x17, sub_add_sub_cancel] using this
  have h34_mul := hcong_mul x17 x17 r17 r17 h17a h17b h17a h17b
  have h34a : R70 u ∣ (x34.1 - r34.1) := by
    have haux : R70 u ∣ ((eMul r17 r17).1 - r34.1) :=
      ⟨-5559060566555523 * u ^ 34 + 11118121133111046 * u ^ 17 - 5559060566555523, by unfold R70 eMul r17 r34; ring⟩
    have := Int.dvd_add h34_mul.1 haux; simpa [x34, sub_add_sub_cancel] using this
  have h34b : R70 u ∣ (x34.2 - r34.2) := by
    have haux : R70 u ∣ ((eMul r17 r17).2 - r34.2) :=
      ⟨0, by unfold R70 eMul r17 r34; ring⟩
    have := Int.dvd_add h34_mul.2 haux; simpa [x34, sub_add_sub_cancel] using this
  have h35_mul := hcong_mul x34 p1 r34 p1 h34a h34b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R70 u ∣ ((ePow35 p1).1 - r35.1) := by
    have haux : R70 u ∣ ((eMul r34 p1).1 - r35.1) :=
      ⟨-16677181699666569 * u ^ 35 + 16677181699666569 * u ^ 34 + 16677181699666569 * u - 33354363399333138, by unfold eMul p1 pi3_210 R70 r34 r35; ring⟩
    have heq : ePow35 p1 = eMul x34 p1 := rfl
    rw [heq]; have := Int.dvd_add h35_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R70 u ∣ ((ePow35 p1).2 - r35.2) := by
    have haux : R70 u ∣ ((eMul r34 p1).2 - r35.2) :=
      ⟨-33354363399333138, by unfold eMul p1 pi3_210 R70 r34 r35; ring⟩
    have heq : ePow35 p1 = eMul x34 p1 := rfl
    rw [heq]; have := Int.dvd_add h35_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r210 u ∣ eNorm ((ePow35 p1).1 - 50031545098999707, (ePow35 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow35 p1).1 - 50031545098999707, (ePow35 p1).2) (r35.1 - 50031545098999707, r35.2) (by simpa using hma) hmb ?_
    exact ⟨834385168331080533771857328695283, by unfold eNorm r35 R70; ring⟩
  have hg2_2 : r210 u ∣ eNorm ((ePow35 (p1)).1 - 50031545098999707, (ePow35 (p1)).2 - 50031545098999707) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow35 (p1)).1 - 50031545098999707, (ePow35 (p1)).2 - 50031545098999707) (r35.1 - 50031545098999707, r35.2 - 50031545098999707) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨834385168331080533771857328695283, by unfold eNorm r35 R70; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B88H_2

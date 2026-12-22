import Mathlib.Tactic.Ring

namespace B87H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r198 (u : ℤ) : ℤ :=
  u ^ 60 + u ^ 57 - u ^ 51 - u ^ 48 + u ^ 42 + u ^ 39 - u ^ 33 - u ^ 30 - u ^ 27 + u ^ 21 + u ^ 18 - u ^ 12 - u ^ 9 + u ^ 3 + 1

def R66 (u : ℤ) : ℤ :=
  u ^ 66 - u ^ 33 + 1

def p3_198 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R66 u + 3 * u

def pi3_198 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 34 + u ^ 33 + 2 * u + 1, -2 * u ^ 34 + 2 * u ^ 33 + u - 1)

def ePow33 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x8 := eMul x4 x4
  let x16 := eMul x8 x8
  let x32 := eMul x16 x16
  eMul x32 x

/-- Universal `BLS198` (`k = 198, j = 0, D = 3`, `r_198(u) = Φ_198(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^33}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls198_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_198 u) = 3 * p3_198 u ∧
    2 * (pi3_198 u).1 - (pi3_198 u).2 = 3 * (u + 1) ∧
    p3_198 u - 3 * u = (u - 1) ^ 2 * (u ^ 6 - u ^ 3 + 1) * r198 u ∧
    (r198 u ∣ (u ^ 99 + 1) ∧ r198 u ∣ (u ^ 198 - 1)) ∧
    r198 u ∣ eNorm ((ePow33 (pi3_198 u)).1 - 5559060566555523, (ePow33 (pi3_198 u)).2) ∧
    r198 u ∣ eNorm ((ePow33 (pi3_198 u)).1 - 5559060566555523, (ePow33 (pi3_198 u)).2 - 5559060566555523) := by
  have hR_eq : R66 u = (u ^ 6 - u ^ 3 + 1) * r198 u := by unfold R66 r198; ring
  have hdivR : r198 u ∣ R66 u := ⟨u ^ 6 - u ^ 3 + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_198 u) = 3 * p3_198 u := by unfold eNorm pi3_198 p3_198 R66; ring
  have htr : 2 * (pi3_198 u).1 - (pi3_198 u).2 = 3 * (u + 1) := by unfold pi3_198; ring
  have hg1 : p3_198 u - 3 * u = (u - 1) ^ 2 * (u ^ 6 - u ^ 3 + 1) * r198 u := by
    unfold p3_198; rw [hR_eq]; ring
  have hphi_mid : r198 u ∣ (u ^ 99 + 1) := dvd_trans hdivR ⟨u ^ 33 + 1, by unfold R66; ring⟩
  have hphi_k : r198 u ∣ (u ^ 198 - 1) := dvd_trans hphi_mid ⟨u ^ 99 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R66 u ∣ (x.1 - x'.1) → R66 u ∣ (x.2 - x'.2) →
      R66 u ∣ (y.1 - y'.1) → R66 u ∣ (y.2 - y'.2) →
      R66 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R66 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R66 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R66 u * k1 := by rw [h1]
    have hb : b = b' + R66 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R66 u * k2 := by rw [h2]
    have hc : c = c' + R66 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R66 u * k3 := by rw [h3]
    have hd : d = d' + R66 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R66 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R66 u * k1 * k3 - (b' * k4 + k2 * d' + R66 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R66 u * k1 * k4 + (b' * k3 + k2 * c' + R66 u * k2 * k3) -
             (b' * k4 + k2 * d' + R66 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R66 u ∣ (x.1 - x'.1) → R66 u ∣ (x.2 - x'.2) → R66 u ∣ eNorm x' → R66 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R66 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R66 u * k1 := by rw [h1]
    have hb : b = b' + R66 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R66 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R66 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R66 u * k1) ^ 2 - (a' + R66 u * k1) * (b' + R66 u * k2) + (b' + R66 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R66 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R66 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R66 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R66 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_198 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x8 := eMul x4 x4
  set x16 := eMul x8 x8
  set x32 := eMul x16 x16
  set r2 : ℤ × ℤ := (-3 * u ^ 35 + 3 * u ^ 33 + 6 * u ^ 2 + 3, -6 * u ^ 35 + 6 * u ^ 33 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (-27 * u ^ 37 + 27 * u ^ 33 + 54 * u ^ 4 + 27, -54 * u ^ 37 + 54 * u ^ 33 + 27 * u ^ 4 - 27)
  set r8 : ℤ × ℤ := (-2187 * u ^ 41 + 2187 * u ^ 33 + 4374 * u ^ 8 + 2187, -4374 * u ^ 41 + 4374 * u ^ 33 + 2187 * u ^ 8 - 2187)
  set r16 : ℤ × ℤ := (-14348907 * u ^ 49 + 14348907 * u ^ 33 + 28697814 * u ^ 16 + 14348907, -28697814 * u ^ 49 + 28697814 * u ^ 33 + 14348907 * u ^ 16 - 14348907)
  set r32 : ℤ × ℤ := (-617673396283947 * u ^ 65 + 617673396283947 * u ^ 33 + 1235346792567894 * u ^ 32 + 617673396283947, -1235346792567894 * u ^ 65 + 1235346792567894 * u ^ 33 + 617673396283947 * u ^ 32 - 617673396283947)
  set r33 : ℤ × ℤ := (3706040377703682 * u ^ 33 + 3706040377703682, 1853020188851841 * u ^ 33 + 1853020188851841)
  have h2a : R66 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_198 r2 R66; ring⟩
  have h2b : R66 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_198 r2 R66; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R66 u ∣ (x4.1 - r4.1) := by
    have haux : R66 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold R66 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R66 u ∣ (x4.2 - r4.2) := by
    have haux : R66 u ∣ ((eMul r2 r2).2 - r4.2) :=
      ⟨0, by unfold R66 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h8_mul := hcong_mul x4 x4 r4 r4 h4a h4b h4a h4b
  have h8a : R66 u ∣ (x8.1 - r8.1) := by
    have haux : R66 u ∣ ((eMul r4 r4).1 - r8.1) :=
      ⟨-2187 * u ^ 8 + 4374 * u ^ 4 - 2187, by unfold R66 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.1 haux; simpa [x8, sub_add_sub_cancel] using this
  have h8b : R66 u ∣ (x8.2 - r8.2) := by
    have haux : R66 u ∣ ((eMul r4 r4).2 - r8.2) :=
      ⟨0, by unfold R66 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.2 haux; simpa [x8, sub_add_sub_cancel] using this
  have h16_mul := hcong_mul x8 x8 r8 r8 h8a h8b h8a h8b
  have h16a : R66 u ∣ (x16.1 - r16.1) := by
    have haux : R66 u ∣ ((eMul r8 r8).1 - r16.1) :=
      ⟨-14348907 * u ^ 16 + 28697814 * u ^ 8 - 14348907, by unfold R66 eMul r16 r8; ring⟩
    have := Int.dvd_add h16_mul.1 haux; simpa [x16, sub_add_sub_cancel] using this
  have h16b : R66 u ∣ (x16.2 - r16.2) := by
    have haux : R66 u ∣ ((eMul r8 r8).2 - r16.2) :=
      ⟨0, by unfold R66 eMul r16 r8; ring⟩
    have := Int.dvd_add h16_mul.2 haux; simpa [x16, sub_add_sub_cancel] using this
  have h32_mul := hcong_mul x16 x16 r16 r16 h16a h16b h16a h16b
  have h32a : R66 u ∣ (x32.1 - r32.1) := by
    have haux : R66 u ∣ ((eMul r16 r16).1 - r32.1) :=
      ⟨-617673396283947 * u ^ 32 + 1235346792567894 * u ^ 16 - 617673396283947, by unfold R66 eMul r16 r32; ring⟩
    have := Int.dvd_add h32_mul.1 haux; simpa [x32, sub_add_sub_cancel] using this
  have h32b : R66 u ∣ (x32.2 - r32.2) := by
    have haux : R66 u ∣ ((eMul r16 r16).2 - r32.2) :=
      ⟨0, by unfold R66 eMul r16 r32; ring⟩
    have := Int.dvd_add h32_mul.2 haux; simpa [x32, sub_add_sub_cancel] using this
  have h33_mul := hcong_mul x32 p1 r32 p1 h32a h32b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R66 u ∣ ((ePow33 p1).1 - r33.1) := by
    have haux : R66 u ∣ ((eMul r32 p1).1 - r33.1) :=
      ⟨-1853020188851841 * u ^ 33 + 1853020188851841 * u ^ 32 + 1853020188851841 * u - 3706040377703682, by unfold eMul p1 pi3_198 R66 r32 r33; ring⟩
    have heq : ePow33 p1 = eMul x32 p1 := rfl
    rw [heq]; have := Int.dvd_add h33_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R66 u ∣ ((ePow33 p1).2 - r33.2) := by
    have haux : R66 u ∣ ((eMul r32 p1).2 - r33.2) :=
      ⟨-3706040377703682, by unfold eMul p1 pi3_198 R66 r32 r33; ring⟩
    have heq : ePow33 p1 = eMul x32 p1 := rfl
    rw [heq]; have := Int.dvd_add h33_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r198 u ∣ eNorm ((ePow33 p1).1 - 5559060566555523, (ePow33 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow33 p1).1 - 5559060566555523, (ePow33 p1).2) (r33.1 - 5559060566555523, r33.2) (by simpa using hma) hmb ?_
    exact ⟨10301051460877537453973547267843, by unfold eNorm r33 R66; ring⟩
  have hg2_2 : r198 u ∣ eNorm ((ePow33 (p1)).1 - 5559060566555523, (ePow33 (p1)).2 - 5559060566555523) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow33 (p1)).1 - 5559060566555523, (ePow33 (p1)).2 - 5559060566555523) (r33.1 - 5559060566555523, r33.2 - 5559060566555523) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨10301051460877537453973547267843, by unfold eNorm r33 R66; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B87H_2

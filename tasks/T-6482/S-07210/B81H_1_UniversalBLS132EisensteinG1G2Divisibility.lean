import Mathlib.Tactic.Ring

namespace B81H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r132 (u : ℤ) : ℤ :=
  u ^ 40 + u ^ 38 - u ^ 34 - u ^ 32 + u ^ 28 + u ^ 26 - u ^ 22 - u ^ 20 - u ^ 18 + u ^ 14 + u ^ 12 - u ^ 8 - u ^ 6 + u ^ 2 + 1

def R44 (u : ℤ) : ℤ :=
  u ^ 44 - u ^ 22 + 1

def p3_132 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R44 u + 3 * u

def pi3_132 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 23 + u ^ 22 + 2 * u + 1, -2 * u ^ 23 + 2 * u ^ 22 + u - 1)

def ePow22 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x5 := eMul x4 x
  let x10 := eMul x5 x5
  let x11 := eMul x10 x
  eMul x11 x11

/-- Universal `BLS132` (`k = 132, j = 0, D = 3`, `r_132(u) = Φ_132(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^22}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls132_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_132 u) = 3 * p3_132 u ∧
    2 * (pi3_132 u).1 - (pi3_132 u).2 = 3 * (u + 1) ∧
    p3_132 u - 3 * u = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) * r132 u ∧
    (r132 u ∣ (u ^ 66 + 1) ∧ r132 u ∣ (u ^ 132 - 1)) ∧
    r132 u ∣ eNorm ((ePow22 (pi3_132 u)).1 - 31381059609, (ePow22 (pi3_132 u)).2) ∧
    r132 u ∣ eNorm ((ePow22 (pi3_132 u)).1 - 31381059609, (ePow22 (pi3_132 u)).2 - 31381059609) := by
  have hR_eq : R44 u = (u ^ 4 - u ^ 2 + 1) * r132 u := by unfold R44 r132; ring
  have hdivR : r132 u ∣ R44 u := ⟨u ^ 4 - u ^ 2 + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_132 u) = 3 * p3_132 u := by unfold eNorm pi3_132 p3_132 R44; ring
  have htr : 2 * (pi3_132 u).1 - (pi3_132 u).2 = 3 * (u + 1) := by unfold pi3_132; ring
  have hg1 : p3_132 u - 3 * u = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) * r132 u := by
    unfold p3_132; rw [hR_eq]; ring
  have hphi_mid : r132 u ∣ (u ^ 66 + 1) := dvd_trans hdivR ⟨u ^ 22 + 1, by unfold R44; ring⟩
  have hphi_k : r132 u ∣ (u ^ 132 - 1) := dvd_trans hphi_mid ⟨u ^ 66 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R44 u ∣ (x.1 - x'.1) → R44 u ∣ (x.2 - x'.2) →
      R44 u ∣ (y.1 - y'.1) → R44 u ∣ (y.2 - y'.2) →
      R44 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R44 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R44 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R44 u * k1 := by rw [h1]
    have hb : b = b' + R44 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R44 u * k2 := by rw [h2]
    have hc : c = c' + R44 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R44 u * k3 := by rw [h3]
    have hd : d = d' + R44 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R44 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R44 u * k1 * k3 - (b' * k4 + k2 * d' + R44 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R44 u * k1 * k4 + (b' * k3 + k2 * c' + R44 u * k2 * k3) -
             (b' * k4 + k2 * d' + R44 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R44 u ∣ (x.1 - x'.1) → R44 u ∣ (x.2 - x'.2) → R44 u ∣ eNorm x' → R44 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R44 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R44 u * k1 := by rw [h1]
    have hb : b = b' + R44 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R44 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R44 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R44 u * k1) ^ 2 - (a' + R44 u * k1) * (b' + R44 u * k2) + (b' + R44 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R44 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R44 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R44 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R44 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_132 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x5 := eMul x4 p1
  set x10 := eMul x5 x5
  set x11 := eMul x10 p1
  set r2 : ℤ × ℤ := (-3 * u ^ 24 + 3 * u ^ 22 + 6 * u ^ 2 + 3, -6 * u ^ 24 + 6 * u ^ 22 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (-27 * u ^ 26 + 27 * u ^ 22 + 54 * u ^ 4 + 27, -54 * u ^ 26 + 54 * u ^ 22 + 27 * u ^ 4 - 27)
  set r5 : ℤ × ℤ := (-81 * u ^ 27 + 81 * u ^ 22 + 162 * u ^ 5 + 81, -162 * u ^ 27 + 162 * u ^ 22 + 81 * u ^ 5 - 81)
  set r10 : ℤ × ℤ := (-19683 * u ^ 32 + 19683 * u ^ 22 + 39366 * u ^ 10 + 19683, -39366 * u ^ 32 + 39366 * u ^ 22 + 19683 * u ^ 10 - 19683)
  set r11 : ℤ × ℤ := (-59049 * u ^ 33 + 59049 * u ^ 22 + 118098 * u ^ 11 + 59049, -118098 * u ^ 33 + 118098 * u ^ 22 + 59049 * u ^ 11 - 59049)
  set r22 : ℤ × ℤ := (20920706406 * u ^ 22 + 20920706406, 10460353203 * u ^ 22 + 10460353203)
  have h2a : R44 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_132 r2 R44; ring⟩
  have h2b : R44 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_132 r2 R44; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R44 u ∣ (x4.1 - r4.1) := by
    have haux : R44 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold R44 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R44 u ∣ (x4.2 - r4.2) := by
    have haux : R44 u ∣ ((eMul r2 r2).2 - r4.2) :=
      ⟨0, by unfold R44 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h5_mul := hcong_mul x4 p1 r4 p1 h4a h4b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h5a : R44 u ∣ (x5.1 - r5.1) := by
    have haux : R44 u ∣ ((eMul r4 p1).1 - r5.1) :=
      ⟨-81 * u ^ 5 + 81 * u ^ 4 + 81 * u - 81, by unfold eMul p1 pi3_132 R44 r4 r5; ring⟩
    have := Int.dvd_add h5_mul.1 haux; simpa [x5, sub_add_sub_cancel] using this
  have h5b : R44 u ∣ (x5.2 - r5.2) := by
    have haux : R44 u ∣ ((eMul r4 p1).2 - r5.2) :=
      ⟨0, by unfold eMul p1 pi3_132 R44 r4 r5; ring⟩
    have := Int.dvd_add h5_mul.2 haux; simpa [x5, sub_add_sub_cancel] using this
  have h10_mul := hcong_mul x5 x5 r5 r5 h5a h5b h5a h5b
  have h10a : R44 u ∣ (x10.1 - r10.1) := by
    have haux : R44 u ∣ ((eMul r5 r5).1 - r10.1) :=
      ⟨-19683 * u ^ 10 + 39366 * u ^ 5 - 19683, by unfold R44 eMul r10 r5; ring⟩
    have := Int.dvd_add h10_mul.1 haux; simpa [x10, sub_add_sub_cancel] using this
  have h10b : R44 u ∣ (x10.2 - r10.2) := by
    have haux : R44 u ∣ ((eMul r5 r5).2 - r10.2) :=
      ⟨0, by unfold R44 eMul r10 r5; ring⟩
    have := Int.dvd_add h10_mul.2 haux; simpa [x10, sub_add_sub_cancel] using this
  have h11_mul := hcong_mul x10 p1 r10 p1 h10a h10b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h11a : R44 u ∣ (x11.1 - r11.1) := by
    have haux : R44 u ∣ ((eMul r10 p1).1 - r11.1) :=
      ⟨-59049 * u ^ 11 + 59049 * u ^ 10 + 59049 * u - 59049, by unfold eMul p1 pi3_132 R44 r10 r11; ring⟩
    have := Int.dvd_add h11_mul.1 haux; simpa [x11, sub_add_sub_cancel] using this
  have h11b : R44 u ∣ (x11.2 - r11.2) := by
    have haux : R44 u ∣ ((eMul r10 p1).2 - r11.2) :=
      ⟨0, by unfold eMul p1 pi3_132 R44 r10 r11; ring⟩
    have := Int.dvd_add h11_mul.2 haux; simpa [x11, sub_add_sub_cancel] using this
  have h22_mul := hcong_mul x11 x11 r11 r11 h11a h11b h11a h11b
  have hma : R44 u ∣ ((ePow22 p1).1 - r22.1) := by
    have haux : R44 u ∣ ((eMul r11 r11).1 - r22.1) :=
      ⟨-10460353203 * u ^ 22 + 20920706406 * u ^ 11 - 20920706406, by unfold R44 eMul r11 r22; ring⟩
    have heq : ePow22 p1 = eMul x11 x11 := rfl
    rw [heq]; have := Int.dvd_add h22_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R44 u ∣ ((ePow22 p1).2 - r22.2) := by
    have haux : R44 u ∣ ((eMul r11 r11).2 - r22.2) :=
      ⟨-20920706406, by unfold R44 eMul r11 r22; ring⟩
    have heq : ePow22 p1 = eMul x11 x11 := rfl
    rw [heq]; have := Int.dvd_add h22_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r132 u ∣ eNorm ((ePow22 p1).1 - 31381059609, (ePow22 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow22 p1).1 - 31381059609, (ePow22 p1).2) (r22.1 - 31381059609, r22.2) (by simpa using hma) hmb ?_
    exact ⟨328256967394537077627, by unfold eNorm r22 R44; ring⟩
  have hg2_2 : r132 u ∣ eNorm ((ePow22 (p1)).1 - 31381059609, (ePow22 (p1)).2 - 31381059609) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow22 (p1)).1 - 31381059609, (ePow22 (p1)).2 - 31381059609) (r22.1 - 31381059609, r22.2 - 31381059609) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨328256967394537077627, by unfold eNorm r22 R44; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B81H_1

import Mathlib.Tactic.Ring

namespace B90H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r222 (u : ℤ) : ℤ :=
  u ^ 72 + u ^ 71 - u ^ 69 - u ^ 68 + u ^ 66 + u ^ 65 - u ^ 63 - u ^ 62 + u ^ 60 + u ^ 59 - u ^ 57 - u ^ 56 + u ^ 54 + u ^ 53 - u ^ 51 - u ^ 50 + u ^ 48 + u ^ 47 - u ^ 45 - u ^ 44 + u ^ 42 + u ^ 41 - u ^ 39 - u ^ 38 + u ^ 36 - u ^ 34 - u ^ 33 + u ^ 31 + u ^ 30 - u ^ 28 - u ^ 27 + u ^ 25 + u ^ 24 - u ^ 22 - u ^ 21 + u ^ 19 + u ^ 18 - u ^ 16 - u ^ 15 + u ^ 13 + u ^ 12 - u ^ 10 - u ^ 9 + u ^ 7 + u ^ 6 - u ^ 4 - u ^ 3 + u + 1

def R74 (u : ℤ) : ℤ :=
  u ^ 74 - u ^ 37 + 1

def p3_222 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R74 u + 3 * u

def pi3_222 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 38 + u ^ 37 + 2 * u + 1, -2 * u ^ 38 + 2 * u ^ 37 + u - 1)

def ePow37 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x8 := eMul x4 x4
  let x9 := eMul x8 x
  let x18 := eMul x9 x9
  let x36 := eMul x18 x18
  eMul x36 x

/-- Universal `BLS222` (`k = 222, j = 0, D = 3`, `r_222(u) = Φ_222(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^37}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls222_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_222 u) = 3 * p3_222 u ∧
    2 * (pi3_222 u).1 - (pi3_222 u).2 = 3 * (u + 1) ∧
    p3_222 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r222 u ∧
    (r222 u ∣ (u ^ 111 + 1) ∧ r222 u ∣ (u ^ 222 - 1)) ∧
    r222 u ∣ eNorm ((ePow37 (pi3_222 u)).1 - 450283905890997363, (ePow37 (pi3_222 u)).2) ∧
    r222 u ∣ eNorm ((ePow37 (pi3_222 u)).1 - 450283905890997363, (ePow37 (pi3_222 u)).2 - 450283905890997363) := by
  have hR_eq : R74 u = (u ^ 2 - u + 1) * r222 u := by unfold R74 r222; ring
  have hdivR : r222 u ∣ R74 u := ⟨u ^ 2 - u + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_222 u) = 3 * p3_222 u := by unfold eNorm pi3_222 p3_222 R74; ring
  have htr : 2 * (pi3_222 u).1 - (pi3_222 u).2 = 3 * (u + 1) := by unfold pi3_222; ring
  have hg1 : p3_222 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r222 u := by
    unfold p3_222; rw [hR_eq]; ring
  have hphi_mid : r222 u ∣ (u ^ 111 + 1) := dvd_trans hdivR ⟨u ^ 37 + 1, by unfold R74; ring⟩
  have hphi_k : r222 u ∣ (u ^ 222 - 1) := dvd_trans hphi_mid ⟨u ^ 111 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R74 u ∣ (x.1 - x'.1) → R74 u ∣ (x.2 - x'.2) →
      R74 u ∣ (y.1 - y'.1) → R74 u ∣ (y.2 - y'.2) →
      R74 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R74 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R74 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R74 u * k1 := by rw [h1]
    have hb : b = b' + R74 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R74 u * k2 := by rw [h2]
    have hc : c = c' + R74 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R74 u * k3 := by rw [h3]
    have hd : d = d' + R74 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R74 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R74 u * k1 * k3 - (b' * k4 + k2 * d' + R74 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R74 u * k1 * k4 + (b' * k3 + k2 * c' + R74 u * k2 * k3) -
             (b' * k4 + k2 * d' + R74 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R74 u ∣ (x.1 - x'.1) → R74 u ∣ (x.2 - x'.2) → R74 u ∣ eNorm x' → R74 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R74 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R74 u * k1 := by rw [h1]
    have hb : b = b' + R74 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R74 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R74 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R74 u * k1) ^ 2 - (a' + R74 u * k1) * (b' + R74 u * k2) + (b' + R74 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R74 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R74 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R74 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R74 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_222 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x8 := eMul x4 x4
  set x9 := eMul x8 p1
  set x18 := eMul x9 x9
  set x36 := eMul x18 x18
  set r2 : ℤ × ℤ := (-3 * u ^ 39 + 3 * u ^ 37 + 6 * u ^ 2 + 3, -6 * u ^ 39 + 6 * u ^ 37 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (-27 * u ^ 41 + 27 * u ^ 37 + 54 * u ^ 4 + 27, -54 * u ^ 41 + 54 * u ^ 37 + 27 * u ^ 4 - 27)
  set r8 : ℤ × ℤ := (-2187 * u ^ 45 + 2187 * u ^ 37 + 4374 * u ^ 8 + 2187, -4374 * u ^ 45 + 4374 * u ^ 37 + 2187 * u ^ 8 - 2187)
  set r9 : ℤ × ℤ := (-6561 * u ^ 46 + 6561 * u ^ 37 + 13122 * u ^ 9 + 6561, -13122 * u ^ 46 + 13122 * u ^ 37 + 6561 * u ^ 9 - 6561)
  set r18 : ℤ × ℤ := (-129140163 * u ^ 55 + 129140163 * u ^ 37 + 258280326 * u ^ 18 + 129140163, -258280326 * u ^ 55 + 258280326 * u ^ 37 + 129140163 * u ^ 18 - 129140163)
  set r36 : ℤ × ℤ := (-50031545098999707 * u ^ 73 + 50031545098999707 * u ^ 37 + 100063090197999414 * u ^ 36 + 50031545098999707, -100063090197999414 * u ^ 73 + 100063090197999414 * u ^ 37 + 50031545098999707 * u ^ 36 - 50031545098999707)
  set r37 : ℤ × ℤ := (300189270593998242 * u ^ 37 + 300189270593998242, 150094635296999121 * u ^ 37 + 150094635296999121)
  have h2a : R74 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_222 r2 R74; ring⟩
  have h2b : R74 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_222 r2 R74; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R74 u ∣ (x4.1 - r4.1) := by
    have haux : R74 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold R74 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R74 u ∣ (x4.2 - r4.2) := by
    have haux : R74 u ∣ ((eMul r2 r2).2 - r4.2) :=
      ⟨0, by unfold R74 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h8_mul := hcong_mul x4 x4 r4 r4 h4a h4b h4a h4b
  have h8a : R74 u ∣ (x8.1 - r8.1) := by
    have haux : R74 u ∣ ((eMul r4 r4).1 - r8.1) :=
      ⟨-2187 * u ^ 8 + 4374 * u ^ 4 - 2187, by unfold R74 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.1 haux; simpa [x8, sub_add_sub_cancel] using this
  have h8b : R74 u ∣ (x8.2 - r8.2) := by
    have haux : R74 u ∣ ((eMul r4 r4).2 - r8.2) :=
      ⟨0, by unfold R74 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.2 haux; simpa [x8, sub_add_sub_cancel] using this
  have h9_mul := hcong_mul x8 p1 r8 p1 h8a h8b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h9a : R74 u ∣ (x9.1 - r9.1) := by
    have haux : R74 u ∣ ((eMul r8 p1).1 - r9.1) :=
      ⟨-6561 * u ^ 9 + 6561 * u ^ 8 + 6561 * u - 6561, by unfold eMul p1 pi3_222 R74 r8 r9; ring⟩
    have := Int.dvd_add h9_mul.1 haux; simpa [x9, sub_add_sub_cancel] using this
  have h9b : R74 u ∣ (x9.2 - r9.2) := by
    have haux : R74 u ∣ ((eMul r8 p1).2 - r9.2) :=
      ⟨0, by unfold eMul p1 pi3_222 R74 r8 r9; ring⟩
    have := Int.dvd_add h9_mul.2 haux; simpa [x9, sub_add_sub_cancel] using this
  have h18_mul := hcong_mul x9 x9 r9 r9 h9a h9b h9a h9b
  have h18a : R74 u ∣ (x18.1 - r18.1) := by
    have haux : R74 u ∣ ((eMul r9 r9).1 - r18.1) :=
      ⟨-129140163 * u ^ 18 + 258280326 * u ^ 9 - 129140163, by unfold R74 eMul r18 r9; ring⟩
    have := Int.dvd_add h18_mul.1 haux; simpa [x18, sub_add_sub_cancel] using this
  have h18b : R74 u ∣ (x18.2 - r18.2) := by
    have haux : R74 u ∣ ((eMul r9 r9).2 - r18.2) :=
      ⟨0, by unfold R74 eMul r18 r9; ring⟩
    have := Int.dvd_add h18_mul.2 haux; simpa [x18, sub_add_sub_cancel] using this
  have h36_mul := hcong_mul x18 x18 r18 r18 h18a h18b h18a h18b
  have h36a : R74 u ∣ (x36.1 - r36.1) := by
    have haux : R74 u ∣ ((eMul r18 r18).1 - r36.1) :=
      ⟨-50031545098999707 * u ^ 36 + 100063090197999414 * u ^ 18 - 50031545098999707, by unfold R74 eMul r18 r36; ring⟩
    have := Int.dvd_add h36_mul.1 haux; simpa [x36, sub_add_sub_cancel] using this
  have h36b : R74 u ∣ (x36.2 - r36.2) := by
    have haux : R74 u ∣ ((eMul r18 r18).2 - r36.2) :=
      ⟨0, by unfold R74 eMul r18 r36; ring⟩
    have := Int.dvd_add h36_mul.2 haux; simpa [x36, sub_add_sub_cancel] using this
  have h37_mul := hcong_mul x36 p1 r36 p1 h36a h36b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R74 u ∣ ((ePow37 p1).1 - r37.1) := by
    have haux : R74 u ∣ ((eMul r36 p1).1 - r37.1) :=
      ⟨-150094635296999121 * u ^ 37 + 150094635296999121 * u ^ 36 + 150094635296999121 * u - 300189270593998242, by unfold eMul p1 pi3_222 R74 r36 r37; ring⟩
    have heq : ePow37 p1 = eMul x36 p1 := rfl
    rw [heq]; have := Int.dvd_add h37_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R74 u ∣ ((ePow37 p1).2 - r37.2) := by
    have haux : R74 u ∣ ((eMul r36 p1).2 - r37.2) :=
      ⟨-300189270593998242, by unfold eMul p1 pi3_222 R74 r36 r37; ring⟩
    have heq : ePow37 p1 = eMul x36 p1 := rfl
    rw [heq]; have := Int.dvd_add h37_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r222 u ∣ eNorm ((ePow37 p1).1 - 450283905890997363, (ePow37 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow37 p1).1 - 450283905890997363, (ePow37 p1).2) (r37.1 - 450283905890997363, r37.2) (by simpa using hma) hmb ?_
    exact ⟨67585198634817523235520443624317923, by unfold eNorm r37 R74; ring⟩
  have hg2_2 : r222 u ∣ eNorm ((ePow37 (p1)).1 - 450283905890997363, (ePow37 (p1)).2 - 450283905890997363) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow37 (p1)).1 - 450283905890997363, (ePow37 (p1)).2 - 450283905890997363) (r37.1 - 450283905890997363, r37.2 - 450283905890997363) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨67585198634817523235520443624317923, by unfold eNorm r37 R74; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B90H_2

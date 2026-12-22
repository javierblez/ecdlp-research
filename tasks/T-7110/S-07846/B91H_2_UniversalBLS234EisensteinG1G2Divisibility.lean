import Mathlib.Tactic.Ring

namespace B91H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r234 (u : ℤ) : ℤ :=
  u ^ 72 + u ^ 69 - u ^ 63 - u ^ 60 + u ^ 54 + u ^ 51 - u ^ 45 - u ^ 42 + u ^ 36 - u ^ 30 - u ^ 27 + u ^ 21 + u ^ 18 - u ^ 12 - u ^ 9 + u ^ 3 + 1

def R78 (u : ℤ) : ℤ :=
  u ^ 78 - u ^ 39 + 1

def p3_234 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R78 u + 3 * u

def pi3_234 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 40 + u ^ 39 + 2 * u + 1, -2 * u ^ 40 + 2 * u ^ 39 + u - 1)

def ePow39 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x8 := eMul x4 x4
  let x9 := eMul x8 x
  let x18 := eMul x9 x9
  let x19 := eMul x18 x
  let x38 := eMul x19 x19
  eMul x38 x

/-- Universal `BLS234` (`k = 234, j = 0, D = 3`, `r_234(u) = Φ_234(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^39}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls234_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_234 u) = 3 * p3_234 u ∧
    2 * (pi3_234 u).1 - (pi3_234 u).2 = 3 * (u + 1) ∧
    p3_234 u - 3 * u = (u - 1) ^ 2 * (u ^ 6 - u ^ 3 + 1) * r234 u ∧
    (r234 u ∣ (u ^ 117 + 1) ∧ r234 u ∣ (u ^ 234 - 1)) ∧
    r234 u ∣ eNorm ((ePow39 (pi3_234 u)).1 - 4052555153018976267, (ePow39 (pi3_234 u)).2) ∧
    r234 u ∣ eNorm ((ePow39 (pi3_234 u)).1 - 4052555153018976267, (ePow39 (pi3_234 u)).2 - 4052555153018976267) := by
  have hR_eq : R78 u = (u ^ 6 - u ^ 3 + 1) * r234 u := by unfold R78 r234; ring
  have hdivR : r234 u ∣ R78 u := ⟨u ^ 6 - u ^ 3 + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_234 u) = 3 * p3_234 u := by unfold eNorm pi3_234 p3_234 R78; ring
  have htr : 2 * (pi3_234 u).1 - (pi3_234 u).2 = 3 * (u + 1) := by unfold pi3_234; ring
  have hg1 : p3_234 u - 3 * u = (u - 1) ^ 2 * (u ^ 6 - u ^ 3 + 1) * r234 u := by
    unfold p3_234; rw [hR_eq]; ring
  have hphi_mid : r234 u ∣ (u ^ 117 + 1) := dvd_trans hdivR ⟨u ^ 39 + 1, by unfold R78; ring⟩
  have hphi_k : r234 u ∣ (u ^ 234 - 1) := dvd_trans hphi_mid ⟨u ^ 117 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R78 u ∣ (x.1 - x'.1) → R78 u ∣ (x.2 - x'.2) →
      R78 u ∣ (y.1 - y'.1) → R78 u ∣ (y.2 - y'.2) →
      R78 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R78 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R78 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R78 u * k1 := by rw [h1]
    have hb : b = b' + R78 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R78 u * k2 := by rw [h2]
    have hc : c = c' + R78 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R78 u * k3 := by rw [h3]
    have hd : d = d' + R78 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R78 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R78 u * k1 * k3 - (b' * k4 + k2 * d' + R78 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R78 u * k1 * k4 + (b' * k3 + k2 * c' + R78 u * k2 * k3) -
             (b' * k4 + k2 * d' + R78 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R78 u ∣ (x.1 - x'.1) → R78 u ∣ (x.2 - x'.2) → R78 u ∣ eNorm x' → R78 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R78 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R78 u * k1 := by rw [h1]
    have hb : b = b' + R78 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R78 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R78 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R78 u * k1) ^ 2 - (a' + R78 u * k1) * (b' + R78 u * k2) + (b' + R78 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R78 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R78 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R78 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R78 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_234 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x8 := eMul x4 x4
  set x9 := eMul x8 p1
  set x18 := eMul x9 x9
  set x19 := eMul x18 p1
  set x38 := eMul x19 x19
  set r2 : ℤ × ℤ := (-3 * u ^ 41 + 3 * u ^ 39 + 6 * u ^ 2 + 3, -6 * u ^ 41 + 6 * u ^ 39 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (-27 * u ^ 43 + 27 * u ^ 39 + 54 * u ^ 4 + 27, -54 * u ^ 43 + 54 * u ^ 39 + 27 * u ^ 4 - 27)
  set r8 : ℤ × ℤ := (-2187 * u ^ 47 + 2187 * u ^ 39 + 4374 * u ^ 8 + 2187, -4374 * u ^ 47 + 4374 * u ^ 39 + 2187 * u ^ 8 - 2187)
  set r9 : ℤ × ℤ := (-6561 * u ^ 48 + 6561 * u ^ 39 + 13122 * u ^ 9 + 6561, -13122 * u ^ 48 + 13122 * u ^ 39 + 6561 * u ^ 9 - 6561)
  set r18 : ℤ × ℤ := (-129140163 * u ^ 57 + 129140163 * u ^ 39 + 258280326 * u ^ 18 + 129140163, -258280326 * u ^ 57 + 258280326 * u ^ 39 + 129140163 * u ^ 18 - 129140163)
  set r19 : ℤ × ℤ := (-387420489 * u ^ 58 + 387420489 * u ^ 39 + 774840978 * u ^ 19 + 387420489, -774840978 * u ^ 58 + 774840978 * u ^ 39 + 387420489 * u ^ 19 - 387420489)
  set r38 : ℤ × ℤ := (-450283905890997363 * u ^ 77 + 450283905890997363 * u ^ 39 + 900567811781994726 * u ^ 38 + 450283905890997363, -900567811781994726 * u ^ 77 + 900567811781994726 * u ^ 39 + 450283905890997363 * u ^ 38 - 450283905890997363)
  set r39 : ℤ × ℤ := (2701703435345984178 * u ^ 39 + 2701703435345984178, 1350851717672992089 * u ^ 39 + 1350851717672992089)
  have h2a : R78 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_234 r2 R78; ring⟩
  have h2b : R78 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_234 r2 R78; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R78 u ∣ (x4.1 - r4.1) := by
    have haux : R78 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold R78 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R78 u ∣ (x4.2 - r4.2) := by
    have haux : R78 u ∣ ((eMul r2 r2).2 - r4.2) :=
      ⟨0, by unfold R78 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h8_mul := hcong_mul x4 x4 r4 r4 h4a h4b h4a h4b
  have h8a : R78 u ∣ (x8.1 - r8.1) := by
    have haux : R78 u ∣ ((eMul r4 r4).1 - r8.1) :=
      ⟨-2187 * u ^ 8 + 4374 * u ^ 4 - 2187, by unfold R78 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.1 haux; simpa [x8, sub_add_sub_cancel] using this
  have h8b : R78 u ∣ (x8.2 - r8.2) := by
    have haux : R78 u ∣ ((eMul r4 r4).2 - r8.2) :=
      ⟨0, by unfold R78 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.2 haux; simpa [x8, sub_add_sub_cancel] using this
  have h9_mul := hcong_mul x8 p1 r8 p1 h8a h8b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h9a : R78 u ∣ (x9.1 - r9.1) := by
    have haux : R78 u ∣ ((eMul r8 p1).1 - r9.1) :=
      ⟨-6561 * u ^ 9 + 6561 * u ^ 8 + 6561 * u - 6561, by unfold eMul p1 pi3_234 R78 r8 r9; ring⟩
    have := Int.dvd_add h9_mul.1 haux; simpa [x9, sub_add_sub_cancel] using this
  have h9b : R78 u ∣ (x9.2 - r9.2) := by
    have haux : R78 u ∣ ((eMul r8 p1).2 - r9.2) :=
      ⟨0, by unfold eMul p1 pi3_234 R78 r8 r9; ring⟩
    have := Int.dvd_add h9_mul.2 haux; simpa [x9, sub_add_sub_cancel] using this
  have h18_mul := hcong_mul x9 x9 r9 r9 h9a h9b h9a h9b
  have h18a : R78 u ∣ (x18.1 - r18.1) := by
    have haux : R78 u ∣ ((eMul r9 r9).1 - r18.1) :=
      ⟨-129140163 * u ^ 18 + 258280326 * u ^ 9 - 129140163, by unfold R78 eMul r18 r9; ring⟩
    have := Int.dvd_add h18_mul.1 haux; simpa [x18, sub_add_sub_cancel] using this
  have h18b : R78 u ∣ (x18.2 - r18.2) := by
    have haux : R78 u ∣ ((eMul r9 r9).2 - r18.2) :=
      ⟨0, by unfold R78 eMul r18 r9; ring⟩
    have := Int.dvd_add h18_mul.2 haux; simpa [x18, sub_add_sub_cancel] using this
  have h19_mul := hcong_mul x18 p1 r18 p1 h18a h18b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h19a : R78 u ∣ (x19.1 - r19.1) := by
    have haux : R78 u ∣ ((eMul r18 p1).1 - r19.1) :=
      ⟨-387420489 * u ^ 19 + 387420489 * u ^ 18 + 387420489 * u - 387420489, by unfold eMul p1 pi3_234 R78 r18 r19; ring⟩
    have := Int.dvd_add h19_mul.1 haux; simpa [x19, sub_add_sub_cancel] using this
  have h19b : R78 u ∣ (x19.2 - r19.2) := by
    have haux : R78 u ∣ ((eMul r18 p1).2 - r19.2) :=
      ⟨0, by unfold eMul p1 pi3_234 R78 r18 r19; ring⟩
    have := Int.dvd_add h19_mul.2 haux; simpa [x19, sub_add_sub_cancel] using this
  have h38_mul := hcong_mul x19 x19 r19 r19 h19a h19b h19a h19b
  have h38a : R78 u ∣ (x38.1 - r38.1) := by
    have haux : R78 u ∣ ((eMul r19 r19).1 - r38.1) :=
      ⟨-450283905890997363 * u ^ 38 + 900567811781994726 * u ^ 19 - 450283905890997363, by unfold R78 eMul r19 r38; ring⟩
    have := Int.dvd_add h38_mul.1 haux; simpa [x38, sub_add_sub_cancel] using this
  have h38b : R78 u ∣ (x38.2 - r38.2) := by
    have haux : R78 u ∣ ((eMul r19 r19).2 - r38.2) :=
      ⟨0, by unfold R78 eMul r19 r38; ring⟩
    have := Int.dvd_add h38_mul.2 haux; simpa [x38, sub_add_sub_cancel] using this
  have h39_mul := hcong_mul x38 p1 r38 p1 h38a h38b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R78 u ∣ ((ePow39 p1).1 - r39.1) := by
    have haux : R78 u ∣ ((eMul r38 p1).1 - r39.1) :=
      ⟨-1350851717672992089 * u ^ 39 + 1350851717672992089 * u ^ 38 + 1350851717672992089 * u - 2701703435345984178, by unfold eMul p1 pi3_234 R78 r38 r39; ring⟩
    have heq : ePow39 p1 = eMul x38 p1 := rfl
    rw [heq]; have := Int.dvd_add h39_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R78 u ∣ ((ePow39 p1).2 - r39.2) := by
    have haux : R78 u ∣ ((eMul r38 p1).2 - r39.2) :=
      ⟨-2701703435345984178, by unfold eMul p1 pi3_234 R78 r38 r39; ring⟩
    have heq : ePow39 p1 = eMul x38 p1 := rfl
    rw [heq]; have := Int.dvd_add h39_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r234 u ∣ eNorm ((ePow39 p1).1 - 4052555153018976267, (ePow39 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow39 p1).1 - 4052555153018976267, (ePow39 p1).2) (r39.1 - 4052555153018976267, r39.2) (by simpa using hma) hmb ?_
    exact ⟨5474401089420219382077155933569751763, by unfold eNorm r39 R78; ring⟩
  have hg2_2 : r234 u ∣ eNorm ((ePow39 (p1)).1 - 4052555153018976267, (ePow39 (p1)).2 - 4052555153018976267) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow39 (p1)).1 - 4052555153018976267, (ePow39 (p1)).2 - 4052555153018976267) (r39.1 - 4052555153018976267, r39.2 - 4052555153018976267) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨5474401089420219382077155933569751763, by unfold eNorm r39 R78; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B91H_2

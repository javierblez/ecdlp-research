import Mathlib.Tactic.Ring

namespace B83H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r168 (u : ℤ) : ℤ :=
  u ^ 48 + u ^ 44 - u ^ 36 - u ^ 32 + u ^ 24 - u ^ 16 - u ^ 12 + u ^ 4 + 1

def R56 (u : ℤ) : ℤ :=
  u ^ 56 - u ^ 28 + 1

def p3_168 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R56 u + 3 * u

def pi3_168 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 29 + u ^ 28 + 2 * u + 1, -2 * u ^ 29 + 2 * u ^ 28 + u - 1)

def ePow28 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  let x7 := eMul x6 x
  let x14 := eMul x7 x7
  eMul x14 x14

/-- Universal `BLS168` (`k = 168, j = 0, D = 3`, `r_168(u) = Φ_168(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^28}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls168_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_168 u) = 3 * p3_168 u ∧
    2 * (pi3_168 u).1 - (pi3_168 u).2 = 3 * (u + 1) ∧
    p3_168 u - 3 * u = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) * r168 u ∧
    (r168 u ∣ (u ^ 84 + 1) ∧ r168 u ∣ (u ^ 168 - 1)) ∧
    r168 u ∣ eNorm ((ePow28 (pi3_168 u)).1 - 22876792454961, (ePow28 (pi3_168 u)).2) ∧
    r168 u ∣ eNorm ((ePow28 (pi3_168 u)).1 - 22876792454961, (ePow28 (pi3_168 u)).2 - 22876792454961) := by
  have hR_eq : R56 u = (u ^ 8 - u ^ 4 + 1) * r168 u := by unfold R56 r168; ring
  have hdivR : r168 u ∣ R56 u := ⟨u ^ 8 - u ^ 4 + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_168 u) = 3 * p3_168 u := by unfold eNorm pi3_168 p3_168 R56; ring
  have htr : 2 * (pi3_168 u).1 - (pi3_168 u).2 = 3 * (u + 1) := by unfold pi3_168; ring
  have hg1 : p3_168 u - 3 * u = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) * r168 u := by
    unfold p3_168; rw [hR_eq]; ring
  have hphi_mid : r168 u ∣ (u ^ 84 + 1) := dvd_trans hdivR ⟨u ^ 28 + 1, by unfold R56; ring⟩
  have hphi_k : r168 u ∣ (u ^ 168 - 1) := dvd_trans hphi_mid ⟨u ^ 84 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R56 u ∣ (x.1 - x'.1) → R56 u ∣ (x.2 - x'.2) →
      R56 u ∣ (y.1 - y'.1) → R56 u ∣ (y.2 - y'.2) →
      R56 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R56 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R56 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R56 u * k1 := by rw [h1]
    have hb : b = b' + R56 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R56 u * k2 := by rw [h2]
    have hc : c = c' + R56 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R56 u * k3 := by rw [h3]
    have hd : d = d' + R56 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R56 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R56 u * k1 * k3 - (b' * k4 + k2 * d' + R56 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R56 u * k1 * k4 + (b' * k3 + k2 * c' + R56 u * k2 * k3) -
             (b' * k4 + k2 * d' + R56 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R56 u ∣ (x.1 - x'.1) → R56 u ∣ (x.2 - x'.2) → R56 u ∣ eNorm x' → R56 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R56 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R56 u * k1 := by rw [h1]
    have hb : b = b' + R56 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R56 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R56 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R56 u * k1) ^ 2 - (a' + R56 u * k1) * (b' + R56 u * k2) + (b' + R56 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R56 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R56 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R56 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R56 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_168 u
  set x2 := eMul p1 p1
  set x3 := eMul x2 p1
  set x6 := eMul x3 x3
  set x7 := eMul x6 p1
  set x14 := eMul x7 x7
  set r2 : ℤ × ℤ := (-3 * u ^ 30 + 3 * u ^ 28 + 6 * u ^ 2 + 3, -6 * u ^ 30 + 6 * u ^ 28 + 3 * u ^ 2 - 3)
  set r3 : ℤ × ℤ := (-9 * u ^ 31 + 9 * u ^ 28 + 18 * u ^ 3 + 9, -18 * u ^ 31 + 18 * u ^ 28 + 9 * u ^ 3 - 9)
  set r6 : ℤ × ℤ := (-243 * u ^ 34 + 243 * u ^ 28 + 486 * u ^ 6 + 243, -486 * u ^ 34 + 486 * u ^ 28 + 243 * u ^ 6 - 243)
  set r7 : ℤ × ℤ := (-729 * u ^ 35 + 729 * u ^ 28 + 1458 * u ^ 7 + 729, -1458 * u ^ 35 + 1458 * u ^ 28 + 729 * u ^ 7 - 729)
  set r14 : ℤ × ℤ := (-1594323 * u ^ 42 + 1594323 * u ^ 28 + 3188646 * u ^ 14 + 1594323, -3188646 * u ^ 42 + 3188646 * u ^ 28 + 1594323 * u ^ 14 - 1594323)
  set r28 : ℤ × ℤ := (15251194969974 * u ^ 28 + 15251194969974, 7625597484987 * u ^ 28 + 7625597484987)
  have h2a : R56 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_168 r2 R56; ring⟩
  have h2b : R56 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_168 r2 R56; ring⟩
  have h3_mul := hcong_mul x2 p1 r2 p1 h2a h2b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h3a : R56 u ∣ (x3.1 - r3.1) := by
    have haux : R56 u ∣ ((eMul r2 p1).1 - r3.1) :=
      ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul p1 pi3_168 R56 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.1 haux; simpa [x3, sub_add_sub_cancel] using this
  have h3b : R56 u ∣ (x3.2 - r3.2) := by
    have haux : R56 u ∣ ((eMul r2 p1).2 - r3.2) :=
      ⟨0, by unfold eMul p1 pi3_168 R56 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.2 haux; simpa [x3, sub_add_sub_cancel] using this
  have h6_mul := hcong_mul x3 x3 r3 r3 h3a h3b h3a h3b
  have h6a : R56 u ∣ (x6.1 - r6.1) := by
    have haux : R56 u ∣ ((eMul r3 r3).1 - r6.1) :=
      ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold R56 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.1 haux; simpa [x6, sub_add_sub_cancel] using this
  have h6b : R56 u ∣ (x6.2 - r6.2) := by
    have haux : R56 u ∣ ((eMul r3 r3).2 - r6.2) :=
      ⟨0, by unfold R56 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.2 haux; simpa [x6, sub_add_sub_cancel] using this
  have h7_mul := hcong_mul x6 p1 r6 p1 h6a h6b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h7a : R56 u ∣ (x7.1 - r7.1) := by
    have haux : R56 u ∣ ((eMul r6 p1).1 - r7.1) :=
      ⟨-729 * u ^ 7 + 729 * u ^ 6 + 729 * u - 729, by unfold eMul p1 pi3_168 R56 r6 r7; ring⟩
    have := Int.dvd_add h7_mul.1 haux; simpa [x7, sub_add_sub_cancel] using this
  have h7b : R56 u ∣ (x7.2 - r7.2) := by
    have haux : R56 u ∣ ((eMul r6 p1).2 - r7.2) :=
      ⟨0, by unfold eMul p1 pi3_168 R56 r6 r7; ring⟩
    have := Int.dvd_add h7_mul.2 haux; simpa [x7, sub_add_sub_cancel] using this
  have h14_mul := hcong_mul x7 x7 r7 r7 h7a h7b h7a h7b
  have h14a : R56 u ∣ (x14.1 - r14.1) := by
    have haux : R56 u ∣ ((eMul r7 r7).1 - r14.1) :=
      ⟨-1594323 * u ^ 14 + 3188646 * u ^ 7 - 1594323, by unfold R56 eMul r14 r7; ring⟩
    have := Int.dvd_add h14_mul.1 haux; simpa [x14, sub_add_sub_cancel] using this
  have h14b : R56 u ∣ (x14.2 - r14.2) := by
    have haux : R56 u ∣ ((eMul r7 r7).2 - r14.2) :=
      ⟨0, by unfold R56 eMul r14 r7; ring⟩
    have := Int.dvd_add h14_mul.2 haux; simpa [x14, sub_add_sub_cancel] using this
  have h28_mul := hcong_mul x14 x14 r14 r14 h14a h14b h14a h14b
  have hma : R56 u ∣ ((ePow28 p1).1 - r28.1) := by
    have haux : R56 u ∣ ((eMul r14 r14).1 - r28.1) :=
      ⟨-7625597484987 * u ^ 28 + 15251194969974 * u ^ 14 - 15251194969974, by unfold R56 eMul r14 r28; ring⟩
    have heq : ePow28 p1 = eMul x14 x14 := rfl
    rw [heq]; have := Int.dvd_add h28_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R56 u ∣ ((ePow28 p1).2 - r28.2) := by
    have haux : R56 u ∣ ((eMul r14 r14).2 - r28.2) :=
      ⟨-15251194969974, by unfold R56 eMul r14 r28; ring⟩
    have heq : ePow28 p1 = eMul x14 x14 := rfl
    rw [heq]; have := Int.dvd_add h28_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r168 u ∣ eNorm ((ePow28 p1).1 - 22876792454961, (ePow28 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow28 p1).1 - 22876792454961, (ePow28 p1).2) (r28.1 - 22876792454961, r28.2) (by simpa using hma) hmb ?_
    exact ⟨174449211009120179071170507, by unfold eNorm r28 R56; ring⟩
  have hg2_2 : r168 u ∣ eNorm ((ePow28 (p1)).1 - 22876792454961, (ePow28 (p1)).2 - 22876792454961) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow28 (p1)).1 - 22876792454961, (ePow28 (p1)).2 - 22876792454961) (r28.1 - 22876792454961, r28.2 - 22876792454961) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨174449211009120179071170507, by unfold eNorm r28 R56; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B83H_2

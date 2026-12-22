import Mathlib.Tactic.Ring

namespace B85H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r180 (u : ℤ) : ℤ :=
  u ^ 48 + u ^ 42 - u ^ 30 - u ^ 24 - u ^ 18 + u ^ 6 + 1

def R60 (u : ℤ) : ℤ :=
  u ^ 60 - u ^ 30 + 1

def p3_180 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R60 u + 3 * u

def pi3_180 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 31 + u ^ 30 + 2 * u + 1, -2 * u ^ 31 + 2 * u ^ 30 + u - 1)

def ePow30 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  let x7 := eMul x6 x
  let x14 := eMul x7 x7
  let x15 := eMul x14 x
  eMul x15 x15

/-- Universal `BLS180` (`k = 180, j = 0, D = 3`, `r_180(u) = Φ_180(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^30}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls180_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_180 u) = 3 * p3_180 u ∧
    2 * (pi3_180 u).1 - (pi3_180 u).2 = 3 * (u + 1) ∧
    p3_180 u - 3 * u = (u - 1) ^ 2 * (u ^ 12 - u ^ 6 + 1) * r180 u ∧
    (r180 u ∣ (u ^ 90 + 1) ∧ r180 u ∣ (u ^ 180 - 1)) ∧
    r180 u ∣ eNorm ((ePow30 (pi3_180 u)).1 - 205891132094649, (ePow30 (pi3_180 u)).2) ∧
    r180 u ∣ eNorm ((ePow30 (pi3_180 u)).1 - 205891132094649, (ePow30 (pi3_180 u)).2 - 205891132094649) := by
  have hR_eq : R60 u = (u ^ 12 - u ^ 6 + 1) * r180 u := by unfold R60 r180; ring
  have hdivR : r180 u ∣ R60 u := ⟨u ^ 12 - u ^ 6 + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_180 u) = 3 * p3_180 u := by unfold eNorm pi3_180 p3_180 R60; ring
  have htr : 2 * (pi3_180 u).1 - (pi3_180 u).2 = 3 * (u + 1) := by unfold pi3_180; ring
  have hg1 : p3_180 u - 3 * u = (u - 1) ^ 2 * (u ^ 12 - u ^ 6 + 1) * r180 u := by
    unfold p3_180; rw [hR_eq]; ring
  have hphi_mid : r180 u ∣ (u ^ 90 + 1) := dvd_trans hdivR ⟨u ^ 30 + 1, by unfold R60; ring⟩
  have hphi_k : r180 u ∣ (u ^ 180 - 1) := dvd_trans hphi_mid ⟨u ^ 90 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R60 u ∣ (x.1 - x'.1) → R60 u ∣ (x.2 - x'.2) →
      R60 u ∣ (y.1 - y'.1) → R60 u ∣ (y.2 - y'.2) →
      R60 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R60 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R60 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R60 u * k1 := by rw [h1]
    have hb : b = b' + R60 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R60 u * k2 := by rw [h2]
    have hc : c = c' + R60 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R60 u * k3 := by rw [h3]
    have hd : d = d' + R60 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R60 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R60 u * k1 * k3 - (b' * k4 + k2 * d' + R60 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R60 u * k1 * k4 + (b' * k3 + k2 * c' + R60 u * k2 * k3) -
             (b' * k4 + k2 * d' + R60 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R60 u ∣ (x.1 - x'.1) → R60 u ∣ (x.2 - x'.2) → R60 u ∣ eNorm x' → R60 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R60 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R60 u * k1 := by rw [h1]
    have hb : b = b' + R60 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R60 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R60 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R60 u * k1) ^ 2 - (a' + R60 u * k1) * (b' + R60 u * k2) + (b' + R60 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R60 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R60 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R60 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R60 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_180 u
  set x2 := eMul p1 p1
  set x3 := eMul x2 p1
  set x6 := eMul x3 x3
  set x7 := eMul x6 p1
  set x14 := eMul x7 x7
  set x15 := eMul x14 p1
  set r2 : ℤ × ℤ := (-3 * u ^ 32 + 3 * u ^ 30 + 6 * u ^ 2 + 3, -6 * u ^ 32 + 6 * u ^ 30 + 3 * u ^ 2 - 3)
  set r3 : ℤ × ℤ := (-9 * u ^ 33 + 9 * u ^ 30 + 18 * u ^ 3 + 9, -18 * u ^ 33 + 18 * u ^ 30 + 9 * u ^ 3 - 9)
  set r6 : ℤ × ℤ := (-243 * u ^ 36 + 243 * u ^ 30 + 486 * u ^ 6 + 243, -486 * u ^ 36 + 486 * u ^ 30 + 243 * u ^ 6 - 243)
  set r7 : ℤ × ℤ := (-729 * u ^ 37 + 729 * u ^ 30 + 1458 * u ^ 7 + 729, -1458 * u ^ 37 + 1458 * u ^ 30 + 729 * u ^ 7 - 729)
  set r14 : ℤ × ℤ := (-1594323 * u ^ 44 + 1594323 * u ^ 30 + 3188646 * u ^ 14 + 1594323, -3188646 * u ^ 44 + 3188646 * u ^ 30 + 1594323 * u ^ 14 - 1594323)
  set r15 : ℤ × ℤ := (-4782969 * u ^ 45 + 4782969 * u ^ 30 + 9565938 * u ^ 15 + 4782969, -9565938 * u ^ 45 + 9565938 * u ^ 30 + 4782969 * u ^ 15 - 4782969)
  set r30 : ℤ × ℤ := (137260754729766 * u ^ 30 + 137260754729766, 68630377364883 * u ^ 30 + 68630377364883)
  have h2a : R60 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_180 r2 R60; ring⟩
  have h2b : R60 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_180 r2 R60; ring⟩
  have h3_mul := hcong_mul x2 p1 r2 p1 h2a h2b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h3a : R60 u ∣ (x3.1 - r3.1) := by
    have haux : R60 u ∣ ((eMul r2 p1).1 - r3.1) :=
      ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul p1 pi3_180 R60 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.1 haux; simpa [x3, sub_add_sub_cancel] using this
  have h3b : R60 u ∣ (x3.2 - r3.2) := by
    have haux : R60 u ∣ ((eMul r2 p1).2 - r3.2) :=
      ⟨0, by unfold eMul p1 pi3_180 R60 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.2 haux; simpa [x3, sub_add_sub_cancel] using this
  have h6_mul := hcong_mul x3 x3 r3 r3 h3a h3b h3a h3b
  have h6a : R60 u ∣ (x6.1 - r6.1) := by
    have haux : R60 u ∣ ((eMul r3 r3).1 - r6.1) :=
      ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold R60 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.1 haux; simpa [x6, sub_add_sub_cancel] using this
  have h6b : R60 u ∣ (x6.2 - r6.2) := by
    have haux : R60 u ∣ ((eMul r3 r3).2 - r6.2) :=
      ⟨0, by unfold R60 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.2 haux; simpa [x6, sub_add_sub_cancel] using this
  have h7_mul := hcong_mul x6 p1 r6 p1 h6a h6b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h7a : R60 u ∣ (x7.1 - r7.1) := by
    have haux : R60 u ∣ ((eMul r6 p1).1 - r7.1) :=
      ⟨-729 * u ^ 7 + 729 * u ^ 6 + 729 * u - 729, by unfold eMul p1 pi3_180 R60 r6 r7; ring⟩
    have := Int.dvd_add h7_mul.1 haux; simpa [x7, sub_add_sub_cancel] using this
  have h7b : R60 u ∣ (x7.2 - r7.2) := by
    have haux : R60 u ∣ ((eMul r6 p1).2 - r7.2) :=
      ⟨0, by unfold eMul p1 pi3_180 R60 r6 r7; ring⟩
    have := Int.dvd_add h7_mul.2 haux; simpa [x7, sub_add_sub_cancel] using this
  have h14_mul := hcong_mul x7 x7 r7 r7 h7a h7b h7a h7b
  have h14a : R60 u ∣ (x14.1 - r14.1) := by
    have haux : R60 u ∣ ((eMul r7 r7).1 - r14.1) :=
      ⟨-1594323 * u ^ 14 + 3188646 * u ^ 7 - 1594323, by unfold R60 eMul r14 r7; ring⟩
    have := Int.dvd_add h14_mul.1 haux; simpa [x14, sub_add_sub_cancel] using this
  have h14b : R60 u ∣ (x14.2 - r14.2) := by
    have haux : R60 u ∣ ((eMul r7 r7).2 - r14.2) :=
      ⟨0, by unfold R60 eMul r14 r7; ring⟩
    have := Int.dvd_add h14_mul.2 haux; simpa [x14, sub_add_sub_cancel] using this
  have h15_mul := hcong_mul x14 p1 r14 p1 h14a h14b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h15a : R60 u ∣ (x15.1 - r15.1) := by
    have haux : R60 u ∣ ((eMul r14 p1).1 - r15.1) :=
      ⟨-4782969 * u ^ 15 + 4782969 * u ^ 14 + 4782969 * u - 4782969, by unfold eMul p1 pi3_180 R60 r14 r15; ring⟩
    have := Int.dvd_add h15_mul.1 haux; simpa [x15, sub_add_sub_cancel] using this
  have h15b : R60 u ∣ (x15.2 - r15.2) := by
    have haux : R60 u ∣ ((eMul r14 p1).2 - r15.2) :=
      ⟨0, by unfold eMul p1 pi3_180 R60 r14 r15; ring⟩
    have := Int.dvd_add h15_mul.2 haux; simpa [x15, sub_add_sub_cancel] using this
  have h30_mul := hcong_mul x15 x15 r15 r15 h15a h15b h15a h15b
  have hma : R60 u ∣ ((ePow30 p1).1 - r30.1) := by
    have haux : R60 u ∣ ((eMul r15 r15).1 - r30.1) :=
      ⟨-68630377364883 * u ^ 30 + 137260754729766 * u ^ 15 - 137260754729766, by unfold R60 eMul r15 r30; ring⟩
    have heq : ePow30 p1 = eMul x15 x15 := rfl
    rw [heq]; have := Int.dvd_add h30_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R60 u ∣ ((ePow30 p1).2 - r30.2) := by
    have haux : R60 u ∣ ((eMul r15 r15).2 - r30.2) :=
      ⟨-137260754729766, by unfold R60 eMul r15 r30; ring⟩
    have heq : ePow30 p1 = eMul x15 x15 := rfl
    rw [heq]; have := Int.dvd_add h30_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r180 u ∣ eNorm ((ePow30 p1).1 - 205891132094649, (ePow30 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow30 p1).1 - 205891132094649, (ePow30 p1).2) (r30.1 - 205891132094649, r30.2) (by simpa using hma) hmb ?_
    exact ⟨14130386091738734504764811067, by unfold eNorm r30 R60; ring⟩
  have hg2_2 : r180 u ∣ eNorm ((ePow30 (p1)).1 - 205891132094649, (ePow30 (p1)).2 - 205891132094649) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow30 (p1)).1 - 205891132094649, (ePow30 (p1)).2 - 205891132094649) (r30.1 - 205891132094649, r30.2 - 205891132094649) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨14130386091738734504764811067, by unfold eNorm r30 R60; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B85H_1

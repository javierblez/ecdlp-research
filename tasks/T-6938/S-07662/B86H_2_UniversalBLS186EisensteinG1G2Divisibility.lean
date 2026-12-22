import Mathlib.Tactic.Ring

namespace B86H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r186 (u : ℤ) : ℤ :=
  u ^ 60 + u ^ 59 - u ^ 57 - u ^ 56 + u ^ 54 + u ^ 53 - u ^ 51 - u ^ 50 + u ^ 48 + u ^ 47 - u ^ 45 - u ^ 44 + u ^ 42 + u ^ 41 - u ^ 39 - u ^ 38 + u ^ 36 + u ^ 35 - u ^ 33 - u ^ 32 + u ^ 30 - u ^ 28 - u ^ 27 + u ^ 25 + u ^ 24 - u ^ 22 - u ^ 21 + u ^ 19 + u ^ 18 - u ^ 16 - u ^ 15 + u ^ 13 + u ^ 12 - u ^ 10 - u ^ 9 + u ^ 7 + u ^ 6 - u ^ 4 - u ^ 3 + u + 1

def R62 (u : ℤ) : ℤ :=
  u ^ 62 - u ^ 31 + 1

def p3_186 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R62 u + 3 * u

def pi3_186 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 32 + u ^ 31 + 2 * u + 1, -2 * u ^ 32 + 2 * u ^ 31 + u - 1)

def ePow31 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  let x7 := eMul x6 x
  let x14 := eMul x7 x7
  let x15 := eMul x14 x
  let x30 := eMul x15 x15
  eMul x30 x

/-- Universal `BLS186` (`k = 186, j = 0, D = 3`, `r_186(u) = Φ_186(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^31}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls186_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_186 u) = 3 * p3_186 u ∧
    2 * (pi3_186 u).1 - (pi3_186 u).2 = 3 * (u + 1) ∧
    p3_186 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r186 u ∧
    (r186 u ∣ (u ^ 93 + 1) ∧ r186 u ∣ (u ^ 186 - 1)) ∧
    r186 u ∣ eNorm ((ePow31 (pi3_186 u)).1 - 617673396283947, (ePow31 (pi3_186 u)).2) ∧
    r186 u ∣ eNorm ((ePow31 (pi3_186 u)).1 - 617673396283947, (ePow31 (pi3_186 u)).2 - 617673396283947) := by
  have hR_eq : R62 u = (u ^ 2 - u + 1) * r186 u := by unfold R62 r186; ring
  have hdivR : r186 u ∣ R62 u := ⟨u ^ 2 - u + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_186 u) = 3 * p3_186 u := by unfold eNorm pi3_186 p3_186 R62; ring
  have htr : 2 * (pi3_186 u).1 - (pi3_186 u).2 = 3 * (u + 1) := by unfold pi3_186; ring
  have hg1 : p3_186 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r186 u := by
    unfold p3_186; rw [hR_eq]; ring
  have hphi_mid : r186 u ∣ (u ^ 93 + 1) := dvd_trans hdivR ⟨u ^ 31 + 1, by unfold R62; ring⟩
  have hphi_k : r186 u ∣ (u ^ 186 - 1) := dvd_trans hphi_mid ⟨u ^ 93 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R62 u ∣ (x.1 - x'.1) → R62 u ∣ (x.2 - x'.2) →
      R62 u ∣ (y.1 - y'.1) → R62 u ∣ (y.2 - y'.2) →
      R62 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R62 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R62 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R62 u * k1 := by rw [h1]
    have hb : b = b' + R62 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R62 u * k2 := by rw [h2]
    have hc : c = c' + R62 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R62 u * k3 := by rw [h3]
    have hd : d = d' + R62 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R62 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R62 u * k1 * k3 - (b' * k4 + k2 * d' + R62 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R62 u * k1 * k4 + (b' * k3 + k2 * c' + R62 u * k2 * k3) -
             (b' * k4 + k2 * d' + R62 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R62 u ∣ (x.1 - x'.1) → R62 u ∣ (x.2 - x'.2) → R62 u ∣ eNorm x' → R62 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R62 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R62 u * k1 := by rw [h1]
    have hb : b = b' + R62 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R62 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R62 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R62 u * k1) ^ 2 - (a' + R62 u * k1) * (b' + R62 u * k2) + (b' + R62 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R62 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R62 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R62 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R62 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_186 u
  set x2 := eMul p1 p1
  set x3 := eMul x2 p1
  set x6 := eMul x3 x3
  set x7 := eMul x6 p1
  set x14 := eMul x7 x7
  set x15 := eMul x14 p1
  set x30 := eMul x15 x15
  set r2 : ℤ × ℤ := (-3 * u ^ 33 + 3 * u ^ 31 + 6 * u ^ 2 + 3, -6 * u ^ 33 + 6 * u ^ 31 + 3 * u ^ 2 - 3)
  set r3 : ℤ × ℤ := (-9 * u ^ 34 + 9 * u ^ 31 + 18 * u ^ 3 + 9, -18 * u ^ 34 + 18 * u ^ 31 + 9 * u ^ 3 - 9)
  set r6 : ℤ × ℤ := (-243 * u ^ 37 + 243 * u ^ 31 + 486 * u ^ 6 + 243, -486 * u ^ 37 + 486 * u ^ 31 + 243 * u ^ 6 - 243)
  set r7 : ℤ × ℤ := (-729 * u ^ 38 + 729 * u ^ 31 + 1458 * u ^ 7 + 729, -1458 * u ^ 38 + 1458 * u ^ 31 + 729 * u ^ 7 - 729)
  set r14 : ℤ × ℤ := (-1594323 * u ^ 45 + 1594323 * u ^ 31 + 3188646 * u ^ 14 + 1594323, -3188646 * u ^ 45 + 3188646 * u ^ 31 + 1594323 * u ^ 14 - 1594323)
  set r15 : ℤ × ℤ := (-4782969 * u ^ 46 + 4782969 * u ^ 31 + 9565938 * u ^ 15 + 4782969, -9565938 * u ^ 46 + 9565938 * u ^ 31 + 4782969 * u ^ 15 - 4782969)
  set r30 : ℤ × ℤ := (-68630377364883 * u ^ 61 + 68630377364883 * u ^ 31 + 137260754729766 * u ^ 30 + 68630377364883, -137260754729766 * u ^ 61 + 137260754729766 * u ^ 31 + 68630377364883 * u ^ 30 - 68630377364883)
  set r31 : ℤ × ℤ := (411782264189298 * u ^ 31 + 411782264189298, 205891132094649 * u ^ 31 + 205891132094649)
  have h2a : R62 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_186 r2 R62; ring⟩
  have h2b : R62 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_186 r2 R62; ring⟩
  have h3_mul := hcong_mul x2 p1 r2 p1 h2a h2b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h3a : R62 u ∣ (x3.1 - r3.1) := by
    have haux : R62 u ∣ ((eMul r2 p1).1 - r3.1) :=
      ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul p1 pi3_186 R62 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.1 haux; simpa [x3, sub_add_sub_cancel] using this
  have h3b : R62 u ∣ (x3.2 - r3.2) := by
    have haux : R62 u ∣ ((eMul r2 p1).2 - r3.2) :=
      ⟨0, by unfold eMul p1 pi3_186 R62 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.2 haux; simpa [x3, sub_add_sub_cancel] using this
  have h6_mul := hcong_mul x3 x3 r3 r3 h3a h3b h3a h3b
  have h6a : R62 u ∣ (x6.1 - r6.1) := by
    have haux : R62 u ∣ ((eMul r3 r3).1 - r6.1) :=
      ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold R62 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.1 haux; simpa [x6, sub_add_sub_cancel] using this
  have h6b : R62 u ∣ (x6.2 - r6.2) := by
    have haux : R62 u ∣ ((eMul r3 r3).2 - r6.2) :=
      ⟨0, by unfold R62 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.2 haux; simpa [x6, sub_add_sub_cancel] using this
  have h7_mul := hcong_mul x6 p1 r6 p1 h6a h6b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h7a : R62 u ∣ (x7.1 - r7.1) := by
    have haux : R62 u ∣ ((eMul r6 p1).1 - r7.1) :=
      ⟨-729 * u ^ 7 + 729 * u ^ 6 + 729 * u - 729, by unfold eMul p1 pi3_186 R62 r6 r7; ring⟩
    have := Int.dvd_add h7_mul.1 haux; simpa [x7, sub_add_sub_cancel] using this
  have h7b : R62 u ∣ (x7.2 - r7.2) := by
    have haux : R62 u ∣ ((eMul r6 p1).2 - r7.2) :=
      ⟨0, by unfold eMul p1 pi3_186 R62 r6 r7; ring⟩
    have := Int.dvd_add h7_mul.2 haux; simpa [x7, sub_add_sub_cancel] using this
  have h14_mul := hcong_mul x7 x7 r7 r7 h7a h7b h7a h7b
  have h14a : R62 u ∣ (x14.1 - r14.1) := by
    have haux : R62 u ∣ ((eMul r7 r7).1 - r14.1) :=
      ⟨-1594323 * u ^ 14 + 3188646 * u ^ 7 - 1594323, by unfold R62 eMul r14 r7; ring⟩
    have := Int.dvd_add h14_mul.1 haux; simpa [x14, sub_add_sub_cancel] using this
  have h14b : R62 u ∣ (x14.2 - r14.2) := by
    have haux : R62 u ∣ ((eMul r7 r7).2 - r14.2) :=
      ⟨0, by unfold R62 eMul r14 r7; ring⟩
    have := Int.dvd_add h14_mul.2 haux; simpa [x14, sub_add_sub_cancel] using this
  have h15_mul := hcong_mul x14 p1 r14 p1 h14a h14b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h15a : R62 u ∣ (x15.1 - r15.1) := by
    have haux : R62 u ∣ ((eMul r14 p1).1 - r15.1) :=
      ⟨-4782969 * u ^ 15 + 4782969 * u ^ 14 + 4782969 * u - 4782969, by unfold eMul p1 pi3_186 R62 r14 r15; ring⟩
    have := Int.dvd_add h15_mul.1 haux; simpa [x15, sub_add_sub_cancel] using this
  have h15b : R62 u ∣ (x15.2 - r15.2) := by
    have haux : R62 u ∣ ((eMul r14 p1).2 - r15.2) :=
      ⟨0, by unfold eMul p1 pi3_186 R62 r14 r15; ring⟩
    have := Int.dvd_add h15_mul.2 haux; simpa [x15, sub_add_sub_cancel] using this
  have h30_mul := hcong_mul x15 x15 r15 r15 h15a h15b h15a h15b
  have h30a : R62 u ∣ (x30.1 - r30.1) := by
    have haux : R62 u ∣ ((eMul r15 r15).1 - r30.1) :=
      ⟨-68630377364883 * u ^ 30 + 137260754729766 * u ^ 15 - 68630377364883, by unfold R62 eMul r15 r30; ring⟩
    have := Int.dvd_add h30_mul.1 haux; simpa [x30, sub_add_sub_cancel] using this
  have h30b : R62 u ∣ (x30.2 - r30.2) := by
    have haux : R62 u ∣ ((eMul r15 r15).2 - r30.2) :=
      ⟨0, by unfold R62 eMul r15 r30; ring⟩
    have := Int.dvd_add h30_mul.2 haux; simpa [x30, sub_add_sub_cancel] using this
  have h31_mul := hcong_mul x30 p1 r30 p1 h30a h30b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R62 u ∣ ((ePow31 p1).1 - r31.1) := by
    have haux : R62 u ∣ ((eMul r30 p1).1 - r31.1) :=
      ⟨-205891132094649 * u ^ 31 + 205891132094649 * u ^ 30 + 205891132094649 * u - 411782264189298, by unfold eMul p1 pi3_186 R62 r30 r31; ring⟩
    have heq : ePow31 p1 = eMul x30 p1 := rfl
    rw [heq]; have := Int.dvd_add h31_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R62 u ∣ ((ePow31 p1).2 - r31.2) := by
    have haux : R62 u ∣ ((eMul r30 p1).2 - r31.2) :=
      ⟨-411782264189298, by unfold eMul p1 pi3_186 R62 r30 r31; ring⟩
    have heq : ePow31 p1 = eMul x30 p1 := rfl
    rw [heq]; have := Int.dvd_add h31_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r186 u ∣ eNorm ((ePow31 p1).1 - 617673396283947, (ePow31 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow31 p1).1 - 617673396283947, (ePow31 p1).2) (r31.1 - 617673396283947, r31.2) (by simpa using hma) hmb ?_
    exact ⟨127173474825648610542883299603, by unfold eNorm r31 R62; ring⟩
  have hg2_2 : r186 u ∣ eNorm ((ePow31 (p1)).1 - 617673396283947, (ePow31 (p1)).2 - 617673396283947) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow31 (p1)).1 - 617673396283947, (ePow31 (p1)).2 - 617673396283947) (r31.1 - 617673396283947, r31.2 - 617673396283947) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨127173474825648610542883299603, by unfold eNorm r31 R62; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B86H_2

import Mathlib.Tactic.Ring

namespace B84H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r174 (u : ℤ) : ℤ :=
  u ^ 56 + u ^ 55 - u ^ 53 - u ^ 52 + u ^ 50 + u ^ 49 - u ^ 47 - u ^ 46 + u ^ 44 + u ^ 43 - u ^ 41 - u ^ 40 + u ^ 38 + u ^ 37 - u ^ 35 - u ^ 34 + u ^ 32 + u ^ 31 - u ^ 29 - u ^ 28 - u ^ 27 + u ^ 25 + u ^ 24 - u ^ 22 - u ^ 21 + u ^ 19 + u ^ 18 - u ^ 16 - u ^ 15 + u ^ 13 + u ^ 12 - u ^ 10 - u ^ 9 + u ^ 7 + u ^ 6 - u ^ 4 - u ^ 3 + u + 1

def R58 (u : ℤ) : ℤ :=
  u ^ 58 - u ^ 29 + 1

def p3_174 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R58 u + 3 * u

def pi3_174 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 30 + u ^ 29 + 2 * u + 1, -2 * u ^ 30 + 2 * u ^ 29 + u - 1)

def ePow29 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  let x7 := eMul x6 x
  let x14 := eMul x7 x7
  let x28 := eMul x14 x14
  eMul x28 x

/-- Universal `BLS174` (`k = 174, j = 0, D = 3`, `r_174(u) = Φ_174(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^29}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls174_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_174 u) = 3 * p3_174 u ∧
    2 * (pi3_174 u).1 - (pi3_174 u).2 = 3 * (u + 1) ∧
    p3_174 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r174 u ∧
    (r174 u ∣ (u ^ 87 + 1) ∧ r174 u ∣ (u ^ 174 - 1)) ∧
    r174 u ∣ eNorm ((ePow29 (pi3_174 u)).1 - 68630377364883, (ePow29 (pi3_174 u)).2) ∧
    r174 u ∣ eNorm ((ePow29 (pi3_174 u)).1 - 68630377364883, (ePow29 (pi3_174 u)).2 - 68630377364883) := by
  have hR_eq : R58 u = (u ^ 2 - u + 1) * r174 u := by unfold R58 r174; ring
  have hdivR : r174 u ∣ R58 u := ⟨u ^ 2 - u + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_174 u) = 3 * p3_174 u := by unfold eNorm pi3_174 p3_174 R58; ring
  have htr : 2 * (pi3_174 u).1 - (pi3_174 u).2 = 3 * (u + 1) := by unfold pi3_174; ring
  have hg1 : p3_174 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r174 u := by
    unfold p3_174; rw [hR_eq]; ring
  have hphi_mid : r174 u ∣ (u ^ 87 + 1) := dvd_trans hdivR ⟨u ^ 29 + 1, by unfold R58; ring⟩
  have hphi_k : r174 u ∣ (u ^ 174 - 1) := dvd_trans hphi_mid ⟨u ^ 87 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R58 u ∣ (x.1 - x'.1) → R58 u ∣ (x.2 - x'.2) →
      R58 u ∣ (y.1 - y'.1) → R58 u ∣ (y.2 - y'.2) →
      R58 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R58 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R58 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R58 u * k1 := by rw [h1]
    have hb : b = b' + R58 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R58 u * k2 := by rw [h2]
    have hc : c = c' + R58 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R58 u * k3 := by rw [h3]
    have hd : d = d' + R58 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R58 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R58 u * k1 * k3 - (b' * k4 + k2 * d' + R58 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R58 u * k1 * k4 + (b' * k3 + k2 * c' + R58 u * k2 * k3) -
             (b' * k4 + k2 * d' + R58 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R58 u ∣ (x.1 - x'.1) → R58 u ∣ (x.2 - x'.2) → R58 u ∣ eNorm x' → R58 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R58 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R58 u * k1 := by rw [h1]
    have hb : b = b' + R58 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R58 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R58 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R58 u * k1) ^ 2 - (a' + R58 u * k1) * (b' + R58 u * k2) + (b' + R58 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R58 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R58 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R58 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R58 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_174 u
  set x2 := eMul p1 p1
  set x3 := eMul x2 p1
  set x6 := eMul x3 x3
  set x7 := eMul x6 p1
  set x14 := eMul x7 x7
  set x28 := eMul x14 x14
  set r2 : ℤ × ℤ := (-3 * u ^ 31 + 3 * u ^ 29 + 6 * u ^ 2 + 3, -6 * u ^ 31 + 6 * u ^ 29 + 3 * u ^ 2 - 3)
  set r3 : ℤ × ℤ := (-9 * u ^ 32 + 9 * u ^ 29 + 18 * u ^ 3 + 9, -18 * u ^ 32 + 18 * u ^ 29 + 9 * u ^ 3 - 9)
  set r6 : ℤ × ℤ := (-243 * u ^ 35 + 243 * u ^ 29 + 486 * u ^ 6 + 243, -486 * u ^ 35 + 486 * u ^ 29 + 243 * u ^ 6 - 243)
  set r7 : ℤ × ℤ := (-729 * u ^ 36 + 729 * u ^ 29 + 1458 * u ^ 7 + 729, -1458 * u ^ 36 + 1458 * u ^ 29 + 729 * u ^ 7 - 729)
  set r14 : ℤ × ℤ := (-1594323 * u ^ 43 + 1594323 * u ^ 29 + 3188646 * u ^ 14 + 1594323, -3188646 * u ^ 43 + 3188646 * u ^ 29 + 1594323 * u ^ 14 - 1594323)
  set r28 : ℤ × ℤ := (-7625597484987 * u ^ 57 + 7625597484987 * u ^ 29 + 15251194969974 * u ^ 28 + 7625597484987, -15251194969974 * u ^ 57 + 15251194969974 * u ^ 29 + 7625597484987 * u ^ 28 - 7625597484987)
  set r29 : ℤ × ℤ := (45753584909922 * u ^ 29 + 45753584909922, 22876792454961 * u ^ 29 + 22876792454961)
  have h2a : R58 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_174 r2 R58; ring⟩
  have h2b : R58 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_174 r2 R58; ring⟩
  have h3_mul := hcong_mul x2 p1 r2 p1 h2a h2b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h3a : R58 u ∣ (x3.1 - r3.1) := by
    have haux : R58 u ∣ ((eMul r2 p1).1 - r3.1) :=
      ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul p1 pi3_174 R58 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.1 haux; simpa [x3, sub_add_sub_cancel] using this
  have h3b : R58 u ∣ (x3.2 - r3.2) := by
    have haux : R58 u ∣ ((eMul r2 p1).2 - r3.2) :=
      ⟨0, by unfold eMul p1 pi3_174 R58 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.2 haux; simpa [x3, sub_add_sub_cancel] using this
  have h6_mul := hcong_mul x3 x3 r3 r3 h3a h3b h3a h3b
  have h6a : R58 u ∣ (x6.1 - r6.1) := by
    have haux : R58 u ∣ ((eMul r3 r3).1 - r6.1) :=
      ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold R58 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.1 haux; simpa [x6, sub_add_sub_cancel] using this
  have h6b : R58 u ∣ (x6.2 - r6.2) := by
    have haux : R58 u ∣ ((eMul r3 r3).2 - r6.2) :=
      ⟨0, by unfold R58 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.2 haux; simpa [x6, sub_add_sub_cancel] using this
  have h7_mul := hcong_mul x6 p1 r6 p1 h6a h6b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h7a : R58 u ∣ (x7.1 - r7.1) := by
    have haux : R58 u ∣ ((eMul r6 p1).1 - r7.1) :=
      ⟨-729 * u ^ 7 + 729 * u ^ 6 + 729 * u - 729, by unfold eMul p1 pi3_174 R58 r6 r7; ring⟩
    have := Int.dvd_add h7_mul.1 haux; simpa [x7, sub_add_sub_cancel] using this
  have h7b : R58 u ∣ (x7.2 - r7.2) := by
    have haux : R58 u ∣ ((eMul r6 p1).2 - r7.2) :=
      ⟨0, by unfold eMul p1 pi3_174 R58 r6 r7; ring⟩
    have := Int.dvd_add h7_mul.2 haux; simpa [x7, sub_add_sub_cancel] using this
  have h14_mul := hcong_mul x7 x7 r7 r7 h7a h7b h7a h7b
  have h14a : R58 u ∣ (x14.1 - r14.1) := by
    have haux : R58 u ∣ ((eMul r7 r7).1 - r14.1) :=
      ⟨-1594323 * u ^ 14 + 3188646 * u ^ 7 - 1594323, by unfold R58 eMul r14 r7; ring⟩
    have := Int.dvd_add h14_mul.1 haux; simpa [x14, sub_add_sub_cancel] using this
  have h14b : R58 u ∣ (x14.2 - r14.2) := by
    have haux : R58 u ∣ ((eMul r7 r7).2 - r14.2) :=
      ⟨0, by unfold R58 eMul r14 r7; ring⟩
    have := Int.dvd_add h14_mul.2 haux; simpa [x14, sub_add_sub_cancel] using this
  have h28_mul := hcong_mul x14 x14 r14 r14 h14a h14b h14a h14b
  have h28a : R58 u ∣ (x28.1 - r28.1) := by
    have haux : R58 u ∣ ((eMul r14 r14).1 - r28.1) :=
      ⟨-7625597484987 * u ^ 28 + 15251194969974 * u ^ 14 - 7625597484987, by unfold R58 eMul r14 r28; ring⟩
    have := Int.dvd_add h28_mul.1 haux; simpa [x28, sub_add_sub_cancel] using this
  have h28b : R58 u ∣ (x28.2 - r28.2) := by
    have haux : R58 u ∣ ((eMul r14 r14).2 - r28.2) :=
      ⟨0, by unfold R58 eMul r14 r28; ring⟩
    have := Int.dvd_add h28_mul.2 haux; simpa [x28, sub_add_sub_cancel] using this
  have h29_mul := hcong_mul x28 p1 r28 p1 h28a h28b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R58 u ∣ ((ePow29 p1).1 - r29.1) := by
    have haux : R58 u ∣ ((eMul r28 p1).1 - r29.1) :=
      ⟨-22876792454961 * u ^ 29 + 22876792454961 * u ^ 28 + 22876792454961 * u - 45753584909922, by unfold eMul p1 pi3_174 R58 r28 r29; ring⟩
    have heq : ePow29 p1 = eMul x28 p1 := rfl
    rw [heq]; have := Int.dvd_add h29_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R58 u ∣ ((ePow29 p1).2 - r29.2) := by
    have haux : R58 u ∣ ((eMul r28 p1).2 - r29.2) :=
      ⟨-45753584909922, by unfold eMul p1 pi3_174 R58 r28 r29; ring⟩
    have heq : ePow29 p1 = eMul x28 p1 := rfl
    rw [heq]; have := Int.dvd_add h29_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r174 u ∣ eNorm ((ePow29 p1).1 - 68630377364883, (ePow29 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow29 p1).1 - 68630377364883, (ePow29 p1).2) (r29.1 - 68630377364883, r29.2) (by simpa using hma) hmb ?_
    exact ⟨1570042899082081611640534563, by unfold eNorm r29 R58; ring⟩
  have hg2_2 : r174 u ∣ eNorm ((ePow29 (p1)).1 - 68630377364883, (ePow29 (p1)).2 - 68630377364883) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow29 (p1)).1 - 68630377364883, (ePow29 (p1)).2 - 68630377364883) (r29.1 - 68630377364883, r29.2 - 68630377364883) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨1570042899082081611640534563, by unfold eNorm r29 R58; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B84H_2

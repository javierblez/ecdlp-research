import Mathlib.Tactic.Ring

namespace B80H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r150 (u : ℤ) : ℤ :=
  u ^ 40 + u ^ 35 - u ^ 25 - u ^ 20 - u ^ 15 + u ^ 5 + 1

def R50 (u : ℤ) : ℤ :=
  u ^ 50 - u ^ 25 + 1

def p3_150 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R50 u + 3 * u

def pi3_150 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 26 + u ^ 25 + 2 * u + 1, -2 * u ^ 26 + 2 * u ^ 25 + u - 1)

def ePow25 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  let x12 := eMul x6 x6
  let x24 := eMul x12 x12
  eMul x24 x

/-- Universal `BLS150` (`k = 150, j = 0, D = 3`, `r_150(u) = Φ_150(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^25}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls150_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_150 u) = 3 * p3_150 u ∧
    2 * (pi3_150 u).1 - (pi3_150 u).2 = 3 * (u + 1) ∧
    p3_150 u - 3 * u = (u - 1) ^ 2 * (u ^ 10 - u ^ 5 + 1) * r150 u ∧
    (r150 u ∣ (u ^ 75 + 1) ∧ r150 u ∣ (u ^ 150 - 1)) ∧
    r150 u ∣ eNorm ((ePow25 (pi3_150 u)).1 - 847288609443, (ePow25 (pi3_150 u)).2) ∧
    r150 u ∣ eNorm ((ePow25 (pi3_150 u)).1 - 847288609443, (ePow25 (pi3_150 u)).2 - 847288609443) := by
  have hR_eq : R50 u = (u ^ 10 - u ^ 5 + 1) * r150 u := by unfold R50 r150; ring
  have hdivR : r150 u ∣ R50 u := ⟨u ^ 10 - u ^ 5 + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_150 u) = 3 * p3_150 u := by unfold eNorm pi3_150 p3_150 R50; ring
  have htr : 2 * (pi3_150 u).1 - (pi3_150 u).2 = 3 * (u + 1) := by unfold pi3_150; ring
  have hg1 : p3_150 u - 3 * u = (u - 1) ^ 2 * (u ^ 10 - u ^ 5 + 1) * r150 u := by
    unfold p3_150; rw [hR_eq]; ring
  have hphi_mid : r150 u ∣ (u ^ 75 + 1) := dvd_trans hdivR ⟨u ^ 25 + 1, by unfold R50; ring⟩
  have hphi_k : r150 u ∣ (u ^ 150 - 1) := dvd_trans hphi_mid ⟨u ^ 75 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R50 u ∣ (x.1 - x'.1) → R50 u ∣ (x.2 - x'.2) →
      R50 u ∣ (y.1 - y'.1) → R50 u ∣ (y.2 - y'.2) →
      R50 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R50 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R50 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R50 u * k1 := by rw [h1]
    have hb : b = b' + R50 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R50 u * k2 := by rw [h2]
    have hc : c = c' + R50 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R50 u * k3 := by rw [h3]
    have hd : d = d' + R50 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R50 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R50 u * k1 * k3 - (b' * k4 + k2 * d' + R50 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R50 u * k1 * k4 + (b' * k3 + k2 * c' + R50 u * k2 * k3) -
             (b' * k4 + k2 * d' + R50 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R50 u ∣ (x.1 - x'.1) → R50 u ∣ (x.2 - x'.2) → R50 u ∣ eNorm x' → R50 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R50 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R50 u * k1 := by rw [h1]
    have hb : b = b' + R50 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R50 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R50 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R50 u * k1) ^ 2 - (a' + R50 u * k1) * (b' + R50 u * k2) + (b' + R50 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R50 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R50 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R50 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R50 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_150 u
  set x2 := eMul p1 p1
  set x3 := eMul x2 p1
  set x6 := eMul x3 x3
  set x12 := eMul x6 x6
  set x24 := eMul x12 x12
  set r2 : ℤ × ℤ := (-3 * u ^ 27 + 3 * u ^ 25 + 6 * u ^ 2 + 3, -6 * u ^ 27 + 6 * u ^ 25 + 3 * u ^ 2 - 3)
  set r3 : ℤ × ℤ := (-9 * u ^ 28 + 9 * u ^ 25 + 18 * u ^ 3 + 9, -18 * u ^ 28 + 18 * u ^ 25 + 9 * u ^ 3 - 9)
  set r6 : ℤ × ℤ := (-243 * u ^ 31 + 243 * u ^ 25 + 486 * u ^ 6 + 243, -486 * u ^ 31 + 486 * u ^ 25 + 243 * u ^ 6 - 243)
  set r12 : ℤ × ℤ := (-177147 * u ^ 37 + 177147 * u ^ 25 + 354294 * u ^ 12 + 177147, -354294 * u ^ 37 + 354294 * u ^ 25 + 177147 * u ^ 12 - 177147)
  set r24 : ℤ × ℤ := (-94143178827 * u ^ 49 + 94143178827 * u ^ 25 + 188286357654 * u ^ 24 + 94143178827, -188286357654 * u ^ 49 + 188286357654 * u ^ 25 + 94143178827 * u ^ 24 - 94143178827)
  set r25 : ℤ × ℤ := (564859072962 * u ^ 25 + 564859072962, 282429536481 * u ^ 25 + 282429536481)
  have h2a : R50 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_150 r2 R50; ring⟩
  have h2b : R50 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_150 r2 R50; ring⟩
  have h3_mul := hcong_mul x2 p1 r2 p1 h2a h2b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h3a : R50 u ∣ (x3.1 - r3.1) := by
    have haux : R50 u ∣ ((eMul r2 p1).1 - r3.1) :=
      ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul p1 pi3_150 R50 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.1 haux; simpa [x3, sub_add_sub_cancel] using this
  have h3b : R50 u ∣ (x3.2 - r3.2) := by
    have haux : R50 u ∣ ((eMul r2 p1).2 - r3.2) :=
      ⟨0, by unfold eMul p1 pi3_150 R50 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.2 haux; simpa [x3, sub_add_sub_cancel] using this
  have h6_mul := hcong_mul x3 x3 r3 r3 h3a h3b h3a h3b
  have h6a : R50 u ∣ (x6.1 - r6.1) := by
    have haux : R50 u ∣ ((eMul r3 r3).1 - r6.1) :=
      ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold R50 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.1 haux; simpa [x6, sub_add_sub_cancel] using this
  have h6b : R50 u ∣ (x6.2 - r6.2) := by
    have haux : R50 u ∣ ((eMul r3 r3).2 - r6.2) :=
      ⟨0, by unfold R50 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.2 haux; simpa [x6, sub_add_sub_cancel] using this
  have h12_mul := hcong_mul x6 x6 r6 r6 h6a h6b h6a h6b
  have h12a : R50 u ∣ (x12.1 - r12.1) := by
    have haux : R50 u ∣ ((eMul r6 r6).1 - r12.1) :=
      ⟨-177147 * u ^ 12 + 354294 * u ^ 6 - 177147, by unfold R50 eMul r12 r6; ring⟩
    have := Int.dvd_add h12_mul.1 haux; simpa [x12, sub_add_sub_cancel] using this
  have h12b : R50 u ∣ (x12.2 - r12.2) := by
    have haux : R50 u ∣ ((eMul r6 r6).2 - r12.2) :=
      ⟨0, by unfold R50 eMul r12 r6; ring⟩
    have := Int.dvd_add h12_mul.2 haux; simpa [x12, sub_add_sub_cancel] using this
  have h24_mul := hcong_mul x12 x12 r12 r12 h12a h12b h12a h12b
  have h24a : R50 u ∣ (x24.1 - r24.1) := by
    have haux : R50 u ∣ ((eMul r12 r12).1 - r24.1) :=
      ⟨-94143178827 * u ^ 24 + 188286357654 * u ^ 12 - 94143178827, by unfold R50 eMul r12 r24; ring⟩
    have := Int.dvd_add h24_mul.1 haux; simpa [x24, sub_add_sub_cancel] using this
  have h24b : R50 u ∣ (x24.2 - r24.2) := by
    have haux : R50 u ∣ ((eMul r12 r12).2 - r24.2) :=
      ⟨0, by unfold R50 eMul r12 r24; ring⟩
    have := Int.dvd_add h24_mul.2 haux; simpa [x24, sub_add_sub_cancel] using this
  have h25_mul := hcong_mul x24 p1 r24 p1 h24a h24b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R50 u ∣ ((ePow25 p1).1 - r25.1) := by
    have haux : R50 u ∣ ((eMul r24 p1).1 - r25.1) :=
      ⟨-282429536481 * u ^ 25 + 282429536481 * u ^ 24 + 282429536481 * u - 564859072962, by unfold eMul p1 pi3_150 R50 r24 r25; ring⟩
    have heq : ePow25 p1 = eMul x24 p1 := rfl
    rw [heq]; have := Int.dvd_add h25_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R50 u ∣ ((ePow25 p1).2 - r25.2) := by
    have haux : R50 u ∣ ((eMul r24 p1).2 - r25.2) :=
      ⟨-564859072962, by unfold eMul p1 pi3_150 R50 r24 r25; ring⟩
    have heq : ePow25 p1 = eMul x24 p1 := rfl
    rw [heq]; have := Int.dvd_add h25_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r150 u ∣ eNorm ((ePow25 p1).1 - 847288609443, (ePow25 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow25 p1).1 - 847288609443, (ePow25 p1).2) (r25.1 - 847288609443, r25.2) (by simpa using hma) hmb ?_
    exact ⟨239299329230617529590083, by unfold eNorm r25 R50; ring⟩
  have hg2_2 : r150 u ∣ eNorm ((ePow25 (p1)).1 - 847288609443, (ePow25 (p1)).2 - 847288609443) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow25 (p1)).1 - 847288609443, (ePow25 (p1)).2 - 847288609443) (r25.1 - 847288609443, r25.2 - 847288609443) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨239299329230617529590083, by unfold eNorm r25 R50; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B80H_2

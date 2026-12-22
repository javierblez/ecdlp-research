import Mathlib.Tactic.Ring

namespace B77H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r108 (u : ℤ) : ℤ :=
  u ^ 36 - u ^ 18 + 1

def p3_108 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * r108 u + 3 * u

def pi3_108 (u : ℤ) : ℤ × ℤ :=
  (u ^ 19 - u ^ 18 + u + 2, 2 * u ^ 19 - 2 * u ^ 18 - u + 1)

def ePow18 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x8 := eMul x4 x4
  let x9 := eMul x8 x
  eMul x9 x9

/-- Universal `BLS108` (`k = 108, j = 0, D = 3`, `r_108(u) = Φ_108(u) = u^36 - u^18 + 1`) Exact
    Eisenstein `G_1`/`G_2` & `F_{p^18}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls108_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_108 u) = 3 * p3_108 u ∧
    2 * (pi3_108 u).1 - (pi3_108 u).2 = 3 * (u + 1) ∧
    p3_108 u - 3 * u = (u - 1) ^ 2 * r108 u ∧
    (r108 u ∣ (u ^ 54 + 1) ∧ r108 u ∣ (u ^ 108 - 1)) ∧
    r108 u ∣ eNorm ((ePow18 (pi3_108 u)).1 - 387420489, (ePow18 (pi3_108 u)).2) ∧
    r108 u ∣ eNorm ((ePow18 (pi3_108 u)).1, (ePow18 (pi3_108 u)).2 + 387420489) := by
  have hnorm : eNorm (pi3_108 u) = 3 * p3_108 u := by unfold eNorm pi3_108 p3_108 r108; ring
  have htr : 2 * (pi3_108 u).1 - (pi3_108 u).2 = 3 * (u + 1) := by unfold pi3_108; ring
  have hg1 : p3_108 u - 3 * u = (u - 1) ^ 2 * r108 u := by unfold p3_108; ring
  have hphi54 : r108 u ∣ (u ^ 54 + 1) := ⟨u ^ 18 + 1, by unfold r108; ring⟩
  have hphi108 : r108 u ∣ (u ^ 108 - 1) := dvd_trans hphi54 ⟨u ^ 54 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      r108 u ∣ (x.1 - x'.1) → r108 u ∣ (x.2 - x'.2) →
      r108 u ∣ (y.1 - y'.1) → r108 u ∣ (y.2 - y'.2) →
      r108 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ r108 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + r108 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r108 u * k1 := by rw [h1]
    have hb : b = b' + r108 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r108 u * k2 := by rw [h2]
    have hc : c = c' + r108 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + r108 u * k3 := by rw [h3]
    have hd : d = d' + r108 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + r108 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + r108 u * k1 * k3 - (b' * k4 + k2 * d' + r108 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + r108 u * k1 * k4 + (b' * k3 + k2 * c' + r108 u * k2 * k3) -
             (b' * k4 + k2 * d' + r108 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      r108 u ∣ (x.1 - x'.1) → r108 u ∣ (x.2 - x'.2) → r108 u ∣ eNorm x' → r108 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + r108 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r108 u * k1 := by rw [h1]
    have hb : b = b' + r108 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r108 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r108 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + r108 u * k1) ^ 2 - (a' + r108 u * k1) * (b' + r108 u * k2) + (b' + r108 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          r108 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + r108 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = r108 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r108 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_108 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x8 := eMul x4 x4
  set x9 := eMul x8 p1
  set r2 : ℤ × ℤ := (3 * u ^ 20 - 3 * u ^ 18 + 3 * u ^ 2 + 6, 6 * u ^ 20 - 6 * u ^ 18 - 3 * u ^ 2 + 3)
  set r4 : ℤ × ℤ := (27 * u ^ 22 - 27 * u ^ 18 + 27 * u ^ 4 + 54, 54 * u ^ 22 - 54 * u ^ 18 - 27 * u ^ 4 + 27)
  set r8 : ℤ × ℤ := (2187 * u ^ 26 - 2187 * u ^ 18 + 2187 * u ^ 8 + 4374,
                     4374 * u ^ 26 - 4374 * u ^ 18 - 2187 * u ^ 8 + 2187)
  set r9 : ℤ × ℤ := (6561 * u ^ 27 - 6561 * u ^ 18 + 6561 * u ^ 9 + 13122,
                     13122 * u ^ 27 - 13122 * u ^ 18 - 6561 * u ^ 9 + 6561)
  set r18 : ℤ × ℤ := (129140163 * u ^ 18 + 129140163, -129140163 * u ^ 18 - 129140163)
  have h2a : r108 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_108 r2 r108; ring⟩
  have h2b : r108 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_108 r2 r108; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : r108 u ∣ (x4.1 - r4.1) := by
    have haux : r108 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 r108; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : r108 u ∣ (x4.2 - r4.2) := by
    have haux : r108 u ∣ ((eMul r2 r2).2 - r4.2) := ⟨0, by unfold eMul r2 r4 r108; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h8_mul := hcong_mul x4 x4 r4 r4 h4a h4b h4a h4b
  have h8a : r108 u ∣ (x8.1 - r8.1) := by
    have haux : r108 u ∣ ((eMul r4 r4).1 - r8.1) :=
      ⟨-2187 * u ^ 8 + 4374 * u ^ 4 - 2187, by unfold eMul r4 r8 r108; ring⟩
    have := Int.dvd_add h8_mul.1 haux; simpa [x8, sub_add_sub_cancel] using this
  have h8b : r108 u ∣ (x8.2 - r8.2) := by
    have haux : r108 u ∣ ((eMul r4 r4).2 - r8.2) := ⟨0, by unfold eMul r4 r8 r108; ring⟩
    have := Int.dvd_add h8_mul.2 haux; simpa [x8, sub_add_sub_cancel] using this
  have h9_mul := hcong_mul x8 p1 r8 p1 h8a h8b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h9a : r108 u ∣ (x9.1 - r9.1) := by
    have haux : r108 u ∣ ((eMul r8 p1).1 - r9.1) :=
      ⟨-6561 * u ^ 9 + 6561 * u ^ 8 + 6561 * u - 6561, by unfold eMul r8 p1 pi3_108 r9 r108; ring⟩
    have := Int.dvd_add h9_mul.1 haux; simpa [x9, sub_add_sub_cancel] using this
  have h9b : r108 u ∣ (x9.2 - r9.2) := by
    have haux : r108 u ∣ ((eMul r8 p1).2 - r9.2) := ⟨0, by unfold eMul r8 p1 pi3_108 r9 r108; ring⟩
    have := Int.dvd_add h9_mul.2 haux; simpa [x9, sub_add_sub_cancel] using this
  have h18_mul := hcong_mul x9 x9 r9 r9 h9a h9b h9a h9b
  have h18a : r108 u ∣ ((ePow18 p1).1 - r18.1) := by
    have haux : r108 u ∣ ((eMul r9 r9).1 - r18.1) :=
      ⟨-129140163 * u ^ 18 + 258280326 * u ^ 9, by unfold eMul r9 r18 r108; ring⟩
    have heq : ePow18 p1 = eMul x9 x9 := rfl
    rw [heq]; have := Int.dvd_add h18_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have h18b : r108 u ∣ ((ePow18 p1).2 - r18.2) := by
    have haux : r108 u ∣ ((eMul r9 r9).2 - r18.2) := ⟨258280326, by unfold eMul r9 r18 r108; ring⟩
    have heq : ePow18 p1 = eMul x9 x9 := rfl
    rw [heq]; have := Int.dvd_add h18_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r108 u ∣ eNorm ((ePow18 p1).1 - 387420489, (ePow18 p1).2) := by
    refine hcong_norm ((ePow18 p1).1 - 387420489, (ePow18 p1).2) (r18.1 - 387420489, r18.2) (by simpa using h18a) h18b ?_
    exact ⟨50031545098999707, by unfold eNorm r18 r108; ring⟩
  have hg2_mw : r108 u ∣ eNorm ((ePow18 p1).1, (ePow18 p1).2 + 387420489) := by
    refine hcong_norm ((ePow18 p1).1, (ePow18 p1).2 + 387420489) (r18.1, r18.2 + 387420489) h18a (by simpa using h18b) ?_
    exact ⟨50031545098999707, by unfold eNorm r18 r108; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi54, hphi108⟩, hg2_1, hg2_mw⟩

end B77H_1

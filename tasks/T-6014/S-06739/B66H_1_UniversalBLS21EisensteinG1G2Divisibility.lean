import Mathlib.Tactic.Ring

namespace B66H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r21 (u : ℤ) : ℤ :=
  u ^ 12 - u ^ 11 + u ^ 9 - u ^ 8 + u ^ 6 - u ^ 4 + u ^ 3 - u + 1

def p3_21 (u : ℤ) : ℤ :=
  u ^ 16 - 2 * u ^ 15 + u ^ 14 + u ^ 9 - 2 * u ^ 8 + u ^ 7 + u ^ 2 + u + 1

def pi3_21 (u : ℤ) : ℤ × ℤ :=
  (u ^ 8 - u ^ 7 + 2 * u + 1, 2 * u ^ 8 - 2 * u ^ 7 + u - 1)

def ePow7 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x6 := eMul x4 x2
  eMul x6 x

/-- Universal `BLS21` (`k = 21, j = 0, D = 3`, `r_21(u) = Φ_21(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^7}` Cubic-Twist Divisibility Theorem. -/
theorem universal_bls21_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_21 u) = 3 * p3_21 u ∧
    2 * (pi3_21 u).1 - (pi3_21 u).2 = 3 * (u + 1) ∧
    p3_21 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 + u + 1) * r21 u ∧
    (r21 u ∣ (u ^ 14 + u ^ 7 + 1) ∧ r21 u ∣ (u ^ 21 - 1)) ∧
    r21 u ∣ eNorm ((ePow7 (pi3_21 u)).1 - 2187, (ePow7 (pi3_21 u)).2) ∧
    r21 u ∣ eNorm ((ePow7 (pi3_21 u)).1 + 2187, (ePow7 (pi3_21 u)).2 + 2187) := by
  have hnorm : eNorm (pi3_21 u) = 3 * p3_21 u := by unfold eNorm pi3_21 p3_21; ring
  have htr : 2 * (pi3_21 u).1 - (pi3_21 u).2 = 3 * (u + 1) := by unfold pi3_21; ring
  have hg1 : p3_21 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 + u + 1) * r21 u := by unfold p3_21 r21; ring
  have hphi14 : r21 u ∣ (u ^ 14 + u ^ 7 + 1) := ⟨u ^ 2 + u + 1, by unfold r21; ring⟩
  have hphi21 : r21 u ∣ (u ^ 21 - 1) := ⟨(u ^ 7 - 1) * (u ^ 2 + u + 1), by unfold r21; ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      r21 u ∣ (x.1 - x'.1) → r21 u ∣ (x.2 - x'.2) →
      r21 u ∣ (y.1 - y'.1) → r21 u ∣ (y.2 - y'.2) →
      r21 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ r21 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + r21 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r21 u * k1 := by rw [h1]
    have hb : b = b' + r21 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r21 u * k2 := by rw [h2]
    have hc : c = c' + r21 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + r21 u * k3 := by rw [h3]
    have hd : d = d' + r21 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + r21 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + r21 u * k1 * k3 - (b' * k4 + k2 * d' + r21 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + r21 u * k1 * k4 + (b' * k3 + k2 * c' + r21 u * k2 * k3) -
             (b' * k4 + k2 * d' + r21 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      r21 u ∣ (x.1 - x'.1) → r21 u ∣ (x.2 - x'.2) → r21 u ∣ eNorm x' → r21 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + r21 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r21 u * k1 := by rw [h1]
    have hb : b = b' + r21 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r21 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r21 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + r21 u * k1) ^ 2 - (a' + r21 u * k1) * (b' + r21 u * k2) + (b' + r21 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          r21 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + r21 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = r21 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r21 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_21 u
  set r2 : ℤ × ℤ := (3 * u ^ 9 - 3 * u ^ 7 + 6 * u ^ 2 + 3, 6 * u ^ 9 - 6 * u ^ 7 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (27 * u ^ 11 - 27 * u ^ 7 + 54 * u ^ 4 + 27, 54 * u ^ 11 - 54 * u ^ 7 + 27 * u ^ 4 - 27)
  set r6 : ℤ × ℤ :=
    (243 * u ^ 11 - 243 * u ^ 10 + 243 * u ^ 8 - 486 * u ^ 7 + 243 * u ^ 6 + 243 * u ^ 5 - 243 * u ^ 3 + 243 * u ^ 2,
     486 * u ^ 11 - 486 * u ^ 10 + 486 * u ^ 8 - 972 * u ^ 7 - 243 * u ^ 6 + 486 * u ^ 5 - 486 * u ^ 3 + 486 * u ^ 2 - 729)
  set r7 : ℤ × ℤ := (0, -2187 * u ^ 7 - 2187)
  have h2a : r21 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 4 + 3 * u ^ 3 + 3 * u - 3, by unfold eMul p1 pi3_21 r2 r21; ring⟩
  have h2b : r21 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_21 r2 r21; ring⟩
  have h4a_aux : r21 u ∣ ((eMul r2 r2).1 - r4.1) :=
    ⟨-27 * u ^ 6 - 27 * u ^ 5 + 27 * u ^ 4 + 54 * u ^ 3 + 27 * u ^ 2 - 27 * u - 27, by unfold eMul r2 r4 r21; ring⟩
  have h4b_aux : r21 u ∣ ((eMul r2 r2).2 - r4.2) :=
    ⟨0, by unfold eMul r2 r4 r21; ring⟩
  have h4_mul := hcong_mul (eMul p1 p1) (eMul p1 p1) r2 r2 h2a h2b h2a h2b
  have h4a : r21 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).1 - r4.1) := by
    have := Int.dvd_add h4_mul.1 h4a_aux; simpa [sub_add_sub_cancel] using this
  have h4b : r21 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).2 - r4.2) := by
    have := Int.dvd_add h4_mul.2 h4b_aux; simpa [sub_add_sub_cancel] using this
  have h6a_aux : r21 u ∣ ((eMul r4 r2).1 - r6.1) :=
    ⟨-243 * u ^ 8 - 243 * u ^ 7 + 243 * u ^ 5 + 486 * u ^ 4 + 243 * u ^ 3, by unfold eMul r4 r2 r6 r21; ring⟩
  have h6b_aux : r21 u ∣ ((eMul r4 r2).2 - r6.2) :=
    ⟨486 * u + 486, by unfold eMul r4 r2 r6 r21; ring⟩
  have h6_mul := hcong_mul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul p1 p1) r4 r2 h4a h4b h2a h2b
  have h6a : r21 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul p1 p1)).1 - r6.1) := by
    have := Int.dvd_add h6_mul.1 h6a_aux; simpa [sub_add_sub_cancel] using this
  have h6b : r21 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul p1 p1)).2 - r6.2) := by
    have := Int.dvd_add h6_mul.2 h6b_aux; simpa [sub_add_sub_cancel] using this
  have h7a_aux : r21 u ∣ ((eMul r6 p1).1 - r7.1) :=
    ⟨-729 * u ^ 7 + 729 * u ^ 6 + 729 * u ^ 3 + 729 * u ^ 2 - 729, by unfold eMul r6 p1 pi3_21 r7 r21; ring⟩
  have h7b_aux : r21 u ∣ ((eMul r6 p1).2 - r7.2) :=
    ⟨729 * u ^ 2 + 729, by unfold eMul r6 p1 pi3_21 r7 r21; ring⟩
  have h7_mul := hcong_mul (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul p1 p1)) p1 r6 p1 h6a h6b (by simp) (by simp)
  have h7a : r21 u ∣ ((ePow7 p1).1 - r7.1) := by
    unfold ePow7; dsimp only
    have := Int.dvd_add h7_mul.1 h7a_aux; simpa [sub_add_sub_cancel] using this
  have h7b : r21 u ∣ ((ePow7 p1).2 - r7.2) := by
    unfold ePow7; dsimp only
    have := Int.dvd_add h7_mul.2 h7b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r21 u ∣ eNorm ((ePow7 p1).1 - 2187, (ePow7 p1).2) := by
    refine hcong_norm ((ePow7 p1).1 - 2187, (ePow7 p1).2) (r7.1 - 2187, r7.2) (by simpa using h7a) h7b ?_
    exact ⟨4782969 * u ^ 2 + 4782969 * u + 4782969, by unfold eNorm r7 r21; ring⟩
  have hg2_w2 : r21 u ∣ eNorm ((ePow7 p1).1 + 2187, (ePow7 p1).2 + 2187) := by
    refine hcong_norm ((ePow7 p1).1 + 2187, (ePow7 p1).2 + 2187) (r7.1 + 2187, r7.2 + 2187)
      (by simpa using h7a) (by simpa using h7b) ?_
    exact ⟨4782969 * u ^ 2 + 4782969 * u + 4782969, by unfold eNorm r7 r21; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi14, hphi21⟩, hg2_1, hg2_w2⟩

end B66H_1

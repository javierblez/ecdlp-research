import Mathlib.Tactic.Ring

namespace B69H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r27 (u : ℤ) : ℤ :=
  u ^ 18 + u ^ 9 + 1

def p3_27 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * r27 u + 3 * u

def pi3_27 (u : ℤ) : ℤ × ℤ :=
  (u ^ 10 - u ^ 9 + 2 * u + 1, 2 * u ^ 10 - 2 * u ^ 9 + u - 1)

def ePow9 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  eMul x6 x3

/-- Universal `BLS27` (`k = 27, j = 0, D = 3`, `r_27(u) = Φ_27(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^9}` Cubic-Twist Divisibility Theorem. -/
theorem universal_bls27_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_27 u) = 3 * p3_27 u ∧
    2 * (pi3_27 u).1 - (pi3_27 u).2 = 3 * (u + 1) ∧
    p3_27 u - 3 * u = (u - 1) ^ 2 * r27 u ∧
    (r27 u ∣ (u ^ 18 + u ^ 9 + 1) ∧ r27 u ∣ (u ^ 27 - 1)) ∧
    r27 u ∣ eNorm ((ePow9 (pi3_27 u)).1 - 19683, (ePow9 (pi3_27 u)).2) ∧
    r27 u ∣ eNorm ((ePow9 (pi3_27 u)).1 + 19683, (ePow9 (pi3_27 u)).2 + 19683) := by
  have hnorm : eNorm (pi3_27 u) = 3 * p3_27 u := by unfold eNorm pi3_27 p3_27 r27; ring
  have htr : 2 * (pi3_27 u).1 - (pi3_27 u).2 = 3 * (u + 1) := by unfold pi3_27; ring
  have hg1 : p3_27 u - 3 * u = (u - 1) ^ 2 * r27 u := by unfold p3_27; ring
  have hphi18 : r27 u ∣ (u ^ 18 + u ^ 9 + 1) := ⟨1, by unfold r27; ring⟩
  have hphi27 : r27 u ∣ (u ^ 27 - 1) := ⟨u ^ 9 - 1, by unfold r27; ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      r27 u ∣ (x.1 - x'.1) → r27 u ∣ (x.2 - x'.2) →
      r27 u ∣ (y.1 - y'.1) → r27 u ∣ (y.2 - y'.2) →
      r27 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ r27 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + r27 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r27 u * k1 := by rw [h1]
    have hb : b = b' + r27 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r27 u * k2 := by rw [h2]
    have hc : c = c' + r27 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + r27 u * k3 := by rw [h3]
    have hd : d = d' + r27 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + r27 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + r27 u * k1 * k3 - (b' * k4 + k2 * d' + r27 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + r27 u * k1 * k4 + (b' * k3 + k2 * c' + r27 u * k2 * k3) -
             (b' * k4 + k2 * d' + r27 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      r27 u ∣ (x.1 - x'.1) → r27 u ∣ (x.2 - x'.2) → r27 u ∣ eNorm x' → r27 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + r27 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r27 u * k1 := by rw [h1]
    have hb : b = b' + r27 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r27 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r27 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + r27 u * k1) ^ 2 - (a' + r27 u * k1) * (b' + r27 u * k2) + (b' + r27 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          r27 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + r27 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = r27 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r27 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_27 u
  set r2 : ℤ × ℤ := (3 * u ^ 11 - 3 * u ^ 9 + 6 * u ^ 2 + 3, 6 * u ^ 11 - 6 * u ^ 9 + 3 * u ^ 2 - 3)
  set r3 : ℤ × ℤ := (9 * u ^ 12 - 9 * u ^ 9 + 18 * u ^ 3 + 9, 18 * u ^ 12 - 18 * u ^ 9 + 9 * u ^ 3 - 9)
  set r6 : ℤ × ℤ := (243 * u ^ 15 - 243 * u ^ 9 + 486 * u ^ 6 + 243, 486 * u ^ 15 - 486 * u ^ 9 + 243 * u ^ 6 - 243)
  set r9 : ℤ × ℤ := (0, -19683 * u ^ 9 - 19683)
  have h2a : r27 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_27 r2 r27; ring⟩
  have h2b : r27 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_27 r2 r27; ring⟩
  have h3a_aux : r27 u ∣ ((eMul r2 p1).1 - r3.1) :=
    ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul r2 p1 pi3_27 r3 r27; ring⟩
  have h3b_aux : r27 u ∣ ((eMul r2 p1).2 - r3.2) :=
    ⟨0, by unfold eMul r2 p1 pi3_27 r3 r27; ring⟩
  have h3_mul := hcong_mul (eMul p1 p1) p1 r2 p1 h2a h2b (by simp) (by simp)
  have h3a : r27 u ∣ ((eMul (eMul p1 p1) p1).1 - r3.1) := by
    have := Int.dvd_add h3_mul.1 h3a_aux; simpa [sub_add_sub_cancel] using this
  have h3b : r27 u ∣ ((eMul (eMul p1 p1) p1).2 - r3.2) := by
    have := Int.dvd_add h3_mul.2 h3b_aux; simpa [sub_add_sub_cancel] using this
  have h6a_aux : r27 u ∣ ((eMul r3 r3).1 - r6.1) :=
    ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold eMul r3 r6 r27; ring⟩
  have h6b_aux : r27 u ∣ ((eMul r3 r3).2 - r6.2) :=
    ⟨0, by unfold eMul r3 r6 r27; ring⟩
  have h6_mul := hcong_mul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1) r3 r3 h3a h3b h3a h3b
  have h6a : r27 u ∣ ((eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)).1 - r6.1) := by
    have := Int.dvd_add h6_mul.1 h6a_aux; simpa [sub_add_sub_cancel] using this
  have h6b : r27 u ∣ ((eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)).2 - r6.2) := by
    have := Int.dvd_add h6_mul.2 h6b_aux; simpa [sub_add_sub_cancel] using this
  have h9a_aux : r27 u ∣ ((eMul r6 r3).1 - r9.1) :=
    ⟨-6561 * u ^ 9 + 6561 * u ^ 6 + 6561 * u ^ 3, by unfold eMul r6 r3 r9 r27; ring⟩
  have h9b_aux : r27 u ∣ ((eMul r6 r3).2 - r9.2) :=
    ⟨13122, by unfold eMul r6 r3 r9 r27; ring⟩
  have h9_mul := hcong_mul (eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)) (eMul (eMul p1 p1) p1) r6 r3 h6a h6b h3a h3b
  have h9a : r27 u ∣ ((ePow9 p1).1 - r9.1) := by
    unfold ePow9; dsimp only
    have := Int.dvd_add h9_mul.1 h9a_aux; simpa [sub_add_sub_cancel] using this
  have h9b : r27 u ∣ ((ePow9 p1).2 - r9.2) := by
    unfold ePow9; dsimp only
    have := Int.dvd_add h9_mul.2 h9b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r27 u ∣ eNorm ((ePow9 p1).1 - 19683, (ePow9 p1).2) := by
    refine hcong_norm ((ePow9 p1).1 - 19683, (ePow9 p1).2) (r9.1 - 19683, r9.2) (by simpa using h9a) h9b ?_
    exact ⟨387420489, by unfold eNorm r9 r27; ring⟩
  have hg2_w2 : r27 u ∣ eNorm ((ePow9 p1).1 + 19683, (ePow9 p1).2 + 19683) := by
    refine hcong_norm ((ePow9 p1).1 + 19683, (ePow9 p1).2 + 19683) (r9.1 + 19683, r9.2 + 19683)
      (by simpa using h9a) (by simpa using h9b) ?_
    exact ⟨387420489, by unfold eNorm r9 r27; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi18, hphi27⟩, hg2_1, hg2_w2⟩

end B69H_1

import Mathlib.Tactic.Ring

namespace B74H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r96 (u : ℤ) : ℤ :=
  u ^ 32 - u ^ 16 + 1

def p3_96 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * r96 u + 3 * u

def pi3_96 (u : ℤ) : ℤ × ℤ :=
  (u ^ 17 - u ^ 16 + u + 2, 2 * u ^ 17 - 2 * u ^ 16 - u + 1)

def ePow16 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x8 := eMul x4 x4
  eMul x8 x8

/-- Universal `BLS96` (`k = 96, j = 0, D = 3`, `r_96(u) = Φ_96(u) = u^32 - u^16 + 1`) Exact
    Eisenstein `G_1`/`G_2` & `F_{p^16}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls96_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_96 u) = 3 * p3_96 u ∧
    2 * (pi3_96 u).1 - (pi3_96 u).2 = 3 * (u + 1) ∧
    p3_96 u - 3 * u = (u - 1) ^ 2 * r96 u ∧
    (r96 u ∣ (u ^ 48 + 1) ∧ r96 u ∣ (u ^ 96 - 1)) ∧
    r96 u ∣ eNorm ((ePow16 (pi3_96 u)).1 - 43046721, (ePow16 (pi3_96 u)).2) ∧
    r96 u ∣ eNorm ((ePow16 (pi3_96 u)).1, (ePow16 (pi3_96 u)).2 + 43046721) := by
  have hnorm : eNorm (pi3_96 u) = 3 * p3_96 u := by unfold eNorm pi3_96 p3_96 r96; ring
  have htr : 2 * (pi3_96 u).1 - (pi3_96 u).2 = 3 * (u + 1) := by unfold pi3_96; ring
  have hg1 : p3_96 u - 3 * u = (u - 1) ^ 2 * r96 u := by unfold p3_96; ring
  have hphi48 : r96 u ∣ (u ^ 48 + 1) := ⟨u ^ 16 + 1, by unfold r96; ring⟩
  have hphi96 : r96 u ∣ (u ^ 96 - 1) := dvd_trans hphi48 ⟨u ^ 48 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      r96 u ∣ (x.1 - x'.1) → r96 u ∣ (x.2 - x'.2) →
      r96 u ∣ (y.1 - y'.1) → r96 u ∣ (y.2 - y'.2) →
      r96 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ r96 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + r96 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r96 u * k1 := by rw [h1]
    have hb : b = b' + r96 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r96 u * k2 := by rw [h2]
    have hc : c = c' + r96 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + r96 u * k3 := by rw [h3]
    have hd : d = d' + r96 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + r96 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + r96 u * k1 * k3 - (b' * k4 + k2 * d' + r96 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + r96 u * k1 * k4 + (b' * k3 + k2 * c' + r96 u * k2 * k3) -
             (b' * k4 + k2 * d' + r96 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      r96 u ∣ (x.1 - x'.1) → r96 u ∣ (x.2 - x'.2) → r96 u ∣ eNorm x' → r96 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + r96 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r96 u * k1 := by rw [h1]
    have hb : b = b' + r96 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r96 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r96 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + r96 u * k1) ^ 2 - (a' + r96 u * k1) * (b' + r96 u * k2) + (b' + r96 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          r96 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + r96 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = r96 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r96 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_96 u
  set r2 : ℤ × ℤ := (3 * u ^ 18 - 3 * u ^ 16 + 3 * u ^ 2 + 6, 6 * u ^ 18 - 6 * u ^ 16 - 3 * u ^ 2 + 3)
  set r4 : ℤ × ℤ := (27 * u ^ 20 - 27 * u ^ 16 + 27 * u ^ 4 + 54, 54 * u ^ 20 - 54 * u ^ 16 - 27 * u ^ 4 + 27)
  set r8 : ℤ × ℤ := (2187 * u ^ 24 - 2187 * u ^ 16 + 2187 * u ^ 8 + 4374,
                     4374 * u ^ 24 - 4374 * u ^ 16 - 2187 * u ^ 8 + 2187)
  set r16 : ℤ × ℤ := (14348907 * u ^ 16 + 14348907, -14348907 * u ^ 16 - 14348907)
  have h2a : r96 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_96 r2 r96; ring⟩
  have h2b : r96 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_96 r2 r96; ring⟩
  have h4a_aux : r96 u ∣ ((eMul r2 r2).1 - r4.1) :=
    ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 r96; ring⟩
  have h4b_aux : r96 u ∣ ((eMul r2 r2).2 - r4.2) :=
    ⟨0, by unfold eMul r2 r4 r96; ring⟩
  have h4_mul := hcong_mul (eMul p1 p1) (eMul p1 p1) r2 r2 h2a h2b h2a h2b
  have h4a : r96 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).1 - r4.1) := by
    have := Int.dvd_add h4_mul.1 h4a_aux; simpa [sub_add_sub_cancel] using this
  have h4b : r96 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).2 - r4.2) := by
    have := Int.dvd_add h4_mul.2 h4b_aux; simpa [sub_add_sub_cancel] using this
  have h8a_aux : r96 u ∣ ((eMul r4 r4).1 - r8.1) :=
    ⟨-2187 * u ^ 8 + 4374 * u ^ 4 - 2187, by unfold eMul r4 r8 r96; ring⟩
  have h8b_aux : r96 u ∣ ((eMul r4 r4).2 - r8.2) :=
    ⟨0, by unfold eMul r4 r8 r96; ring⟩
  have h8_mul := hcong_mul
    (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1)) r4 r4 h4a h4b h4a h4b
  have h8a : r96 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1))).1 - r8.1) := by
    have := Int.dvd_add h8_mul.1 h8a_aux; simpa [sub_add_sub_cancel] using this
  have h8b : r96 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1))).2 - r8.2) := by
    have := Int.dvd_add h8_mul.2 h8b_aux; simpa [sub_add_sub_cancel] using this
  have h16a_aux : r96 u ∣ ((eMul r8 r8).1 - r16.1) :=
    ⟨-14348907 * u ^ 16 + 28697814 * u ^ 8, by unfold eMul r8 r16 r96; ring⟩
  have h16b_aux : r96 u ∣ ((eMul r8 r8).2 - r16.2) :=
    ⟨28697814, by unfold eMul r8 r16 r96; ring⟩
  have h16_mul := hcong_mul
    (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1)))
    (eMul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) (eMul p1 p1))) r8 r8 h8a h8b h8a h8b
  have h16a : r96 u ∣ ((ePow16 p1).1 - r16.1) := by
    unfold ePow16; dsimp only
    have := Int.dvd_add h16_mul.1 h16a_aux; simpa [sub_add_sub_cancel] using this
  have h16b : r96 u ∣ ((ePow16 p1).2 - r16.2) := by
    unfold ePow16; dsimp only
    have := Int.dvd_add h16_mul.2 h16b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r96 u ∣ eNorm ((ePow16 p1).1 - 43046721, (ePow16 p1).2) := by
    refine hcong_norm ((ePow16 p1).1 - 43046721, (ePow16 p1).2) (r16.1 - 43046721, r16.2) (by simpa using h16a) h16b ?_
    exact ⟨617673396283947, by unfold eNorm r16 r96; ring⟩
  have hg2_mw : r96 u ∣ eNorm ((ePow16 p1).1, (ePow16 p1).2 + 43046721) := by
    refine hcong_norm ((ePow16 p1).1, (ePow16 p1).2 + 43046721) (r16.1, r16.2 + 43046721) h16a (by simpa using h16b) ?_
    exact ⟨617673396283947, by unfold eNorm r16 r96; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi48, hphi96⟩, hg2_1, hg2_mw⟩

end B74H_1

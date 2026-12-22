import Mathlib.Tactic.Ring

namespace B69H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r60 (u : ℤ) : ℤ :=
  u ^ 16 + u ^ 14 - u ^ 10 - u ^ 8 - u ^ 6 + u ^ 2 + 1

def R20 (u : ℤ) : ℤ :=
  u ^ 20 - u ^ 10 + 1

def p3_60 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R20 u + 3 * u

def pi3_60 (u : ℤ) : ℤ × ℤ :=
  (u ^ 11 - u ^ 10 + u + 2, 2 * u ^ 11 - 2 * u ^ 10 - u + 1)

def ePow10 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x5 := eMul x4 x
  eMul x5 x5

/-- Universal `BLS60` (`k = 60, j = 0, D = 3`, `r_60(u) = Φ_60(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^10}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls60_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_60 u) = 3 * p3_60 u ∧
    2 * (pi3_60 u).1 - (pi3_60 u).2 = 3 * (u + 1) ∧
    p3_60 u - 3 * u = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) * r60 u ∧
    (r60 u ∣ (u ^ 30 + 1) ∧ r60 u ∣ (u ^ 60 - 1)) ∧
    r60 u ∣ eNorm ((ePow10 (pi3_60 u)).1 - 59049, (ePow10 (pi3_60 u)).2) ∧
    r60 u ∣ eNorm ((ePow10 (pi3_60 u)).1, (ePow10 (pi3_60 u)).2 + 59049) := by
  have hR20_eq : R20 u = (u ^ 4 - u ^ 2 + 1) * r60 u := by unfold R20 r60; ring
  have hdivR : r60 u ∣ R20 u := ⟨u ^ 4 - u ^ 2 + 1, by rw [hR20_eq]; ring⟩
  have hnorm : eNorm (pi3_60 u) = 3 * p3_60 u := by unfold eNorm pi3_60 p3_60 R20; ring
  have htr : 2 * (pi3_60 u).1 - (pi3_60 u).2 = 3 * (u + 1) := by unfold pi3_60; ring
  have hg1 : p3_60 u - 3 * u = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) * r60 u := by
    unfold p3_60; rw [hR20_eq]; ring
  have hphi30 : r60 u ∣ (u ^ 30 + 1) :=
    dvd_trans hdivR ⟨u ^ 10 + 1, by unfold R20; ring⟩
  have hphi60 : r60 u ∣ (u ^ 60 - 1) :=
    dvd_trans hdivR ⟨(u ^ 30 - 1) * (u ^ 10 + 1), by unfold R20; ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R20 u ∣ (x.1 - x'.1) → R20 u ∣ (x.2 - x'.2) →
      R20 u ∣ (y.1 - y'.1) → R20 u ∣ (y.2 - y'.2) →
      R20 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R20 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R20 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R20 u * k1 := by rw [h1]
    have hb : b = b' + R20 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R20 u * k2 := by rw [h2]
    have hc : c = c' + R20 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R20 u * k3 := by rw [h3]
    have hd : d = d' + R20 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R20 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R20 u * k1 * k3 - (b' * k4 + k2 * d' + R20 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R20 u * k1 * k4 + (b' * k3 + k2 * c' + R20 u * k2 * k3) -
             (b' * k4 + k2 * d' + R20 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R20 u ∣ (x.1 - x'.1) → R20 u ∣ (x.2 - x'.2) → R20 u ∣ eNorm x' → R20 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R20 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R20 u * k1 := by rw [h1]
    have hb : b = b' + R20 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R20 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R20 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R20 u * k1) ^ 2 - (a' + R20 u * k1) * (b' + R20 u * k2) + (b' + R20 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R20 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R20 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R20 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R20 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_60 u
  set r2 : ℤ × ℤ := (3 * u ^ 12 - 3 * u ^ 10 + 3 * u ^ 2 + 6, 6 * u ^ 12 - 6 * u ^ 10 - 3 * u ^ 2 + 3)
  set r4 : ℤ × ℤ := (27 * u ^ 14 - 27 * u ^ 10 + 27 * u ^ 4 + 54, 54 * u ^ 14 - 54 * u ^ 10 - 27 * u ^ 4 + 27)
  set r5 : ℤ × ℤ := (81 * u ^ 15 - 81 * u ^ 10 + 81 * u ^ 5 + 162, 162 * u ^ 15 - 162 * u ^ 10 - 81 * u ^ 5 + 81)
  set r10 : ℤ × ℤ := (19683 * u ^ 10 + 19683, -19683 * u ^ 10 - 19683)
  have h2a : R20 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_60 r2 R20; ring⟩
  have h2b : R20 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_60 r2 R20; ring⟩
  have h4a_aux : R20 u ∣ ((eMul r2 r2).1 - r4.1) :=
    ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 R20; ring⟩
  have h4b_aux : R20 u ∣ ((eMul r2 r2).2 - r4.2) :=
    ⟨0, by unfold eMul r2 r4 R20; ring⟩
  have h4_mul := hcong_mul (eMul p1 p1) (eMul p1 p1) r2 r2 h2a h2b h2a h2b
  have h4a : R20 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).1 - r4.1) := by
    have := Int.dvd_add h4_mul.1 h4a_aux; simpa [sub_add_sub_cancel] using this
  have h4b : R20 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).2 - r4.2) := by
    have := Int.dvd_add h4_mul.2 h4b_aux; simpa [sub_add_sub_cancel] using this
  have h5a_aux : R20 u ∣ ((eMul r4 p1).1 - r5.1) :=
    ⟨-81 * u ^ 5 + 81 * u ^ 4 + 81 * u - 81, by unfold eMul r4 p1 pi3_60 r5 R20; ring⟩
  have h5b_aux : R20 u ∣ ((eMul r4 p1).2 - r5.2) :=
    ⟨0, by unfold eMul r4 p1 pi3_60 r5 R20; ring⟩
  have h5_mul := hcong_mul (eMul (eMul p1 p1) (eMul p1 p1)) p1 r4 p1 h4a h4b (by simp) (by simp)
  have h5a : R20 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1).1 - r5.1) := by
    have := Int.dvd_add h5_mul.1 h5a_aux; simpa [sub_add_sub_cancel] using this
  have h5b : R20 u ∣ ((eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1).2 - r5.2) := by
    have := Int.dvd_add h5_mul.2 h5b_aux; simpa [sub_add_sub_cancel] using this
  have h10a_aux : R20 u ∣ ((eMul r5 r5).1 - r10.1) :=
    ⟨-19683 * u ^ 10 + 39366 * u ^ 5, by unfold eMul r5 r10 R20; ring⟩
  have h10b_aux : R20 u ∣ ((eMul r5 r5).2 - r10.2) :=
    ⟨39366, by unfold eMul r5 r10 R20; ring⟩
  have h10_mul := hcong_mul (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1) (eMul (eMul (eMul p1 p1) (eMul p1 p1)) p1) r5 r5 h5a h5b h5a h5b
  have h10a : R20 u ∣ ((ePow10 p1).1 - r10.1) := by
    unfold ePow10; dsimp only
    have := Int.dvd_add h10_mul.1 h10a_aux; simpa [sub_add_sub_cancel] using this
  have h10b : R20 u ∣ ((ePow10 p1).2 - r10.2) := by
    unfold ePow10; dsimp only
    have := Int.dvd_add h10_mul.2 h10b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1_R : R20 u ∣ eNorm ((ePow10 p1).1 - 59049, (ePow10 p1).2) := by
    refine hcong_norm ((ePow10 p1).1 - 59049, (ePow10 p1).2) (r10.1 - 59049, r10.2) (by simpa using h10a) h10b ?_
    exact ⟨1162261467, by unfold eNorm r10 R20; ring⟩
  have hg2_mw_R : R20 u ∣ eNorm ((ePow10 p1).1, (ePow10 p1).2 + 59049) := by
    refine hcong_norm ((ePow10 p1).1, (ePow10 p1).2 + 59049) (r10.1, r10.2 + 59049) h10a (by simpa using h10b) ?_
    exact ⟨1162261467, by unfold eNorm r10 R20; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi30, hphi60⟩, dvd_trans hdivR hg2_1_R, dvd_trans hdivR hg2_mw_R⟩

end B69H_2

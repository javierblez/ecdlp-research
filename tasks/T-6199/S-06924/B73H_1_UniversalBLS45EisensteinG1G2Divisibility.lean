import Mathlib.Tactic.Ring

namespace B73H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r45 (u : ℤ) : ℤ :=
  u ^ 24 - u ^ 21 + u ^ 15 - u ^ 12 + u ^ 9 - u ^ 3 + 1

def R30 (u : ℤ) : ℤ :=
  u ^ 30 + u ^ 15 + 1

def p3_45 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R30 u + 3 * u

def pi3_45 (u : ℤ) : ℤ × ℤ :=
  (u ^ 16 - u ^ 15 + 2 * u + 1, 2 * u ^ 16 - 2 * u ^ 15 + u - 1)

def ePow15 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x5 := eMul x3 x2
  let x10 := eMul x5 x5
  eMul x10 x5

/-- Universal `BLS45` (`k = 45, j = 0, D = 3`, `r_45(u) = Φ_45(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^15}` Cubic-Twist Divisibility Theorem. -/
theorem universal_bls45_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_45 u) = 3 * p3_45 u ∧
    2 * (pi3_45 u).1 - (pi3_45 u).2 = 3 * (u + 1) ∧
    p3_45 u - 3 * u = (u - 1) ^ 2 * (u ^ 6 + u ^ 3 + 1) * r45 u ∧
    (r45 u ∣ (u ^ 30 + u ^ 15 + 1) ∧ r45 u ∣ (u ^ 45 - 1)) ∧
    r45 u ∣ eNorm ((ePow15 (pi3_45 u)).1 - 14348907, (ePow15 (pi3_45 u)).2) ∧
    r45 u ∣ eNorm ((ePow15 (pi3_45 u)).1 + 14348907, (ePow15 (pi3_45 u)).2 + 14348907) := by
  have hR30_eq : R30 u = (u ^ 6 + u ^ 3 + 1) * r45 u := by unfold R30 r45; ring
  have hdivR : r45 u ∣ R30 u := ⟨u ^ 6 + u ^ 3 + 1, by rw [hR30_eq]; ring⟩
  have hnorm : eNorm (pi3_45 u) = 3 * p3_45 u := by unfold eNorm pi3_45 p3_45 R30; ring
  have htr : 2 * (pi3_45 u).1 - (pi3_45 u).2 = 3 * (u + 1) := by unfold pi3_45; ring
  have hg1 : p3_45 u - 3 * u = (u - 1) ^ 2 * (u ^ 6 + u ^ 3 + 1) * r45 u := by
    unfold p3_45; rw [hR30_eq]; ring
  have hphi30 : r45 u ∣ (u ^ 30 + u ^ 15 + 1) := hdivR
  have hphi45 : r45 u ∣ (u ^ 45 - 1) :=
    dvd_trans hdivR ⟨u ^ 15 - 1, by unfold R30; ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R30 u ∣ (x.1 - x'.1) → R30 u ∣ (x.2 - x'.2) →
      R30 u ∣ (y.1 - y'.1) → R30 u ∣ (y.2 - y'.2) →
      R30 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R30 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R30 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R30 u * k1 := by rw [h1]
    have hb : b = b' + R30 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R30 u * k2 := by rw [h2]
    have hc : c = c' + R30 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R30 u * k3 := by rw [h3]
    have hd : d = d' + R30 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R30 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R30 u * k1 * k3 - (b' * k4 + k2 * d' + R30 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R30 u * k1 * k4 + (b' * k3 + k2 * c' + R30 u * k2 * k3) -
             (b' * k4 + k2 * d' + R30 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R30 u ∣ (x.1 - x'.1) → R30 u ∣ (x.2 - x'.2) → R30 u ∣ eNorm x' → R30 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R30 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R30 u * k1 := by rw [h1]
    have hb : b = b' + R30 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R30 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R30 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R30 u * k1) ^ 2 - (a' + R30 u * k1) * (b' + R30 u * k2) + (b' + R30 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R30 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R30 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R30 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R30 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_45 u
  set r2 : ℤ × ℤ := (3 * u ^ 17 - 3 * u ^ 15 + 6 * u ^ 2 + 3, 6 * u ^ 17 - 6 * u ^ 15 + 3 * u ^ 2 - 3)
  set r3 : ℤ × ℤ := (9 * u ^ 18 - 9 * u ^ 15 + 18 * u ^ 3 + 9, 18 * u ^ 18 - 18 * u ^ 15 + 9 * u ^ 3 - 9)
  set r5 : ℤ × ℤ := (81 * u ^ 20 - 81 * u ^ 15 + 162 * u ^ 5 + 81, 162 * u ^ 20 - 162 * u ^ 15 + 81 * u ^ 5 - 81)
  set r10 : ℤ × ℤ := (19683 * u ^ 25 - 19683 * u ^ 15 + 39366 * u ^ 10 + 19683,
                      39366 * u ^ 25 - 39366 * u ^ 15 + 19683 * u ^ 10 - 19683)
  set r15 : ℤ × ℤ := (0, -14348907 * u ^ 15 - 14348907)
  have h2a : R30 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_45 r2 R30; ring⟩
  have h2b : R30 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_45 r2 R30; ring⟩
  have h3a_aux : R30 u ∣ ((eMul r2 p1).1 - r3.1) :=
    ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul r2 p1 pi3_45 r3 R30; ring⟩
  have h3b_aux : R30 u ∣ ((eMul r2 p1).2 - r3.2) :=
    ⟨0, by unfold eMul r2 p1 pi3_45 r3 R30; ring⟩
  have h3_mul := hcong_mul (eMul p1 p1) p1 r2 p1 h2a h2b (by simp) (by simp)
  have h3a : R30 u ∣ ((eMul (eMul p1 p1) p1).1 - r3.1) := by
    have := Int.dvd_add h3_mul.1 h3a_aux; simpa [sub_add_sub_cancel] using this
  have h3b : R30 u ∣ ((eMul (eMul p1 p1) p1).2 - r3.2) := by
    have := Int.dvd_add h3_mul.2 h3b_aux; simpa [sub_add_sub_cancel] using this
  have h5a_aux : R30 u ∣ ((eMul r3 r2).1 - r5.1) :=
    ⟨-81 * u ^ 5 + 81 * u ^ 3 + 81 * u ^ 2 - 81, by unfold eMul r3 r2 r5 R30; ring⟩
  have h5b_aux : R30 u ∣ ((eMul r3 r2).2 - r5.2) :=
    ⟨0, by unfold eMul r3 r2 r5 R30; ring⟩
  have h5_mul := hcong_mul (eMul (eMul p1 p1) p1) (eMul p1 p1) r3 r2 h3a h3b h2a h2b
  have h5a : R30 u ∣ ((eMul (eMul (eMul p1 p1) p1) (eMul p1 p1)).1 - r5.1) := by
    have := Int.dvd_add h5_mul.1 h5a_aux; simpa [sub_add_sub_cancel] using this
  have h5b : R30 u ∣ ((eMul (eMul (eMul p1 p1) p1) (eMul p1 p1)).2 - r5.2) := by
    have := Int.dvd_add h5_mul.2 h5b_aux; simpa [sub_add_sub_cancel] using this
  have h10a_aux : R30 u ∣ ((eMul r5 r5).1 - r10.1) :=
    ⟨-19683 * u ^ 10 + 39366 * u ^ 5 - 19683, by unfold eMul r5 r10 R30; ring⟩
  have h10b_aux : R30 u ∣ ((eMul r5 r5).2 - r10.2) :=
    ⟨0, by unfold eMul r5 r10 R30; ring⟩
  have h10_mul := hcong_mul
    (eMul (eMul (eMul p1 p1) p1) (eMul p1 p1))
    (eMul (eMul (eMul p1 p1) p1) (eMul p1 p1)) r5 r5 h5a h5b h5a h5b
  have h10a : R30 u ∣ ((eMul (eMul (eMul (eMul p1 p1) p1) (eMul p1 p1))
      (eMul (eMul (eMul p1 p1) p1) (eMul p1 p1))).1 - r10.1) := by
    have := Int.dvd_add h10_mul.1 h10a_aux; simpa [sub_add_sub_cancel] using this
  have h10b : R30 u ∣ ((eMul (eMul (eMul (eMul p1 p1) p1) (eMul p1 p1))
      (eMul (eMul (eMul p1 p1) p1) (eMul p1 p1))).2 - r10.2) := by
    have := Int.dvd_add h10_mul.2 h10b_aux; simpa [sub_add_sub_cancel] using this
  have h15a_aux : R30 u ∣ ((eMul r10 r5).1 - r15.1) :=
    ⟨-4782969 * u ^ 15 + 4782969 * u ^ 10 + 4782969 * u ^ 5, by unfold eMul r10 r5 r15 R30; ring⟩
  have h15b_aux : R30 u ∣ ((eMul r10 r5).2 - r15.2) :=
    ⟨9565938, by unfold eMul r10 r5 r15 R30; ring⟩
  have h15_mul := hcong_mul
    (eMul (eMul (eMul (eMul p1 p1) p1) (eMul p1 p1)) (eMul (eMul (eMul p1 p1) p1) (eMul p1 p1)))
    (eMul (eMul (eMul p1 p1) p1) (eMul p1 p1)) r10 r5 h10a h10b h5a h5b
  have h15a : R30 u ∣ ((ePow15 p1).1 - r15.1) := by
    unfold ePow15; dsimp only
    have := Int.dvd_add h15_mul.1 h15a_aux; simpa [sub_add_sub_cancel] using this
  have h15b : R30 u ∣ ((ePow15 p1).2 - r15.2) := by
    unfold ePow15; dsimp only
    have := Int.dvd_add h15_mul.2 h15b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1_R : R30 u ∣ eNorm ((ePow15 p1).1 - 14348907, (ePow15 p1).2) := by
    refine hcong_norm ((ePow15 p1).1 - 14348907, (ePow15 p1).2) (r15.1 - 14348907, r15.2) (by simpa using h15a) h15b ?_
    exact ⟨205891132094649, by unfold eNorm r15 R30; ring⟩
  have hg2_w2_R : R30 u ∣ eNorm ((ePow15 p1).1 + 14348907, (ePow15 p1).2 + 14348907) := by
    refine hcong_norm ((ePow15 p1).1 + 14348907, (ePow15 p1).2 + 14348907) (r15.1 + 14348907, r15.2 + 14348907)
      (by simpa using h15a) (by simpa using h15b) ?_
    exact ⟨205891132094649, by unfold eNorm r15 R30; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi30, hphi45⟩, dvd_trans hdivR hg2_1_R, dvd_trans hdivR hg2_w2_R⟩

end B73H_1

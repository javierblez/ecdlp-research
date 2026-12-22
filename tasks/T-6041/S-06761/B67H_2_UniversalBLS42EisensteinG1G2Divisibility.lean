import Mathlib.Tactic.Ring

namespace B67H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r42 (u : ℤ) : ℤ :=
  u ^ 12 + u ^ 11 - u ^ 9 - u ^ 8 + u ^ 6 - u ^ 4 - u ^ 3 + u + 1

def R14 (u : ℤ) : ℤ :=
  u ^ 14 - u ^ 7 + 1

def p3_42 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R14 u + 3 * u

def pi3_42 (u : ℤ) : ℤ × ℤ :=
  (u ^ 8 - u ^ 7 + u + 2, 2 * u ^ 8 - 2 * u ^ 7 - u + 1)

def ePow7 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x4 := eMul x2 x2
  eMul x4 x3

/-- Universal `BLS42` (`k = 42, j = 0, D = 3`, `r_42(u) = Φ_42(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^7}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls42_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_42 u) = 3 * p3_42 u ∧
    2 * (pi3_42 u).1 - (pi3_42 u).2 = 3 * (u + 1) ∧
    p3_42 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r42 u ∧
    (r42 u ∣ (u ^ 21 + 1) ∧ r42 u ∣ (u ^ 42 - 1)) ∧
    r42 u ∣ eNorm ((ePow7 (pi3_42 u)).1 - 2187, (ePow7 (pi3_42 u)).2) ∧
    r42 u ∣ eNorm ((ePow7 (pi3_42 u)).1, (ePow7 (pi3_42 u)).2 + 2187) := by
  have hR14_eq : R14 u = (u ^ 2 - u + 1) * r42 u := by unfold R14 r42; ring
  have hdivR : r42 u ∣ R14 u := ⟨u ^ 2 - u + 1, by rw [hR14_eq]; ring⟩
  have hnorm : eNorm (pi3_42 u) = 3 * p3_42 u := by unfold eNorm pi3_42 p3_42 R14; ring
  have htr : 2 * (pi3_42 u).1 - (pi3_42 u).2 = 3 * (u + 1) := by unfold pi3_42; ring
  have hg1 : p3_42 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r42 u := by
    unfold p3_42; rw [hR14_eq]; ring
  have hphi21 : r42 u ∣ (u ^ 21 + 1) :=
    dvd_trans hdivR ⟨u ^ 7 + 1, by unfold R14; ring⟩
  have hphi42 : r42 u ∣ (u ^ 42 - 1) :=
    dvd_trans hdivR ⟨(u ^ 21 - 1) * (u ^ 7 + 1), by unfold R14; ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R14 u ∣ (x.1 - x'.1) → R14 u ∣ (x.2 - x'.2) →
      R14 u ∣ (y.1 - y'.1) → R14 u ∣ (y.2 - y'.2) →
      R14 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R14 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R14 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R14 u * k1 := by rw [h1]
    have hb : b = b' + R14 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R14 u * k2 := by rw [h2]
    have hc : c = c' + R14 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R14 u * k3 := by rw [h3]
    have hd : d = d' + R14 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R14 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R14 u * k1 * k3 - (b' * k4 + k2 * d' + R14 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R14 u * k1 * k4 + (b' * k3 + k2 * c' + R14 u * k2 * k3) -
             (b' * k4 + k2 * d' + R14 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R14 u ∣ (x.1 - x'.1) → R14 u ∣ (x.2 - x'.2) → R14 u ∣ eNorm x' → R14 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R14 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R14 u * k1 := by rw [h1]
    have hb : b = b' + R14 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R14 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R14 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R14 u * k1) ^ 2 - (a' + R14 u * k1) * (b' + R14 u * k2) + (b' + R14 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R14 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R14 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R14 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R14 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_42 u
  set r2 : ℤ × ℤ := (3 * u ^ 9 - 3 * u ^ 7 + 3 * u ^ 2 + 6, 6 * u ^ 9 - 6 * u ^ 7 - 3 * u ^ 2 + 3)
  set r3 : ℤ × ℤ := (9 * u ^ 10 - 9 * u ^ 7 + 9 * u ^ 3 + 18, 18 * u ^ 10 - 18 * u ^ 7 - 9 * u ^ 3 + 9)
  set r4 : ℤ × ℤ := (27 * u ^ 11 - 27 * u ^ 7 + 27 * u ^ 4 + 54, 54 * u ^ 11 - 54 * u ^ 7 - 27 * u ^ 4 + 27)
  set r7 : ℤ × ℤ := (729 * u ^ 7 + 729, -729 * u ^ 7 - 729)
  have h2a : R14 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_42 r2 R14; ring⟩
  have h2b : R14 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_42 r2 R14; ring⟩
  have h3a_aux : R14 u ∣ ((eMul r2 p1).1 - r3.1) :=
    ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul r2 p1 pi3_42 r3 R14; ring⟩
  have h3b_aux : R14 u ∣ ((eMul r2 p1).2 - r3.2) :=
    ⟨0, by unfold eMul r2 p1 pi3_42 r3 R14; ring⟩
  have h3_mul := hcong_mul (eMul p1 p1) p1 r2 p1 h2a h2b (by simp) (by simp)
  have h3a : R14 u ∣ ((eMul (eMul p1 p1) p1).1 - r3.1) := by
    have := Int.dvd_add h3_mul.1 h3a_aux; simpa [sub_add_sub_cancel] using this
  have h3b : R14 u ∣ ((eMul (eMul p1 p1) p1).2 - r3.2) := by
    have := Int.dvd_add h3_mul.2 h3b_aux; simpa [sub_add_sub_cancel] using this
  have h4a_aux : R14 u ∣ ((eMul r2 r2).1 - r4.1) :=
    ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 R14; ring⟩
  have h4b_aux : R14 u ∣ ((eMul r2 r2).2 - r4.2) :=
    ⟨0, by unfold eMul r2 r4 R14; ring⟩
  have h4_mul := hcong_mul (eMul p1 p1) (eMul p1 p1) r2 r2 h2a h2b h2a h2b
  have h4a : R14 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).1 - r4.1) := by
    have := Int.dvd_add h4_mul.1 h4a_aux; simpa [sub_add_sub_cancel] using this
  have h4b : R14 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).2 - r4.2) := by
    have := Int.dvd_add h4_mul.2 h4b_aux; simpa [sub_add_sub_cancel] using this
  have h7a_aux : R14 u ∣ ((eMul r4 r3).1 - r7.1) :=
    ⟨-729 * u ^ 7 + 729 * u ^ 4 + 729 * u ^ 3, by unfold eMul r4 r3 r7 R14; ring⟩
  have h7b_aux : R14 u ∣ ((eMul r4 r3).2 - r7.2) :=
    ⟨1458, by unfold eMul r4 r3 r7 R14; ring⟩
  have h7_mul := hcong_mul (eMul (eMul p1 p1) (eMul p1 p1)) (eMul (eMul p1 p1) p1) r4 r3 h4a h4b h3a h3b
  have h7a : R14 u ∣ ((ePow7 p1).1 - r7.1) := by
    unfold ePow7; dsimp only
    have := Int.dvd_add h7_mul.1 h7a_aux; simpa [sub_add_sub_cancel] using this
  have h7b : R14 u ∣ ((ePow7 p1).2 - r7.2) := by
    unfold ePow7; dsimp only
    have := Int.dvd_add h7_mul.2 h7b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1_R : R14 u ∣ eNorm ((ePow7 p1).1 - 2187, (ePow7 p1).2) := by
    refine hcong_norm ((ePow7 p1).1 - 2187, (ePow7 p1).2) (r7.1 - 2187, r7.2) (by simpa using h7a) h7b ?_
    exact ⟨1594323, by unfold eNorm r7 R14; ring⟩
  have hg2_mw_R : R14 u ∣ eNorm ((ePow7 p1).1, (ePow7 p1).2 + 2187) := by
    refine hcong_norm ((ePow7 p1).1, (ePow7 p1).2 + 2187) (r7.1, r7.2 + 2187) h7a (by simpa using h7b) ?_
    exact ⟨1594323, by unfold eNorm r7 R14; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi21, hphi42⟩, dvd_trans hdivR hg2_1_R, dvd_trans hdivR hg2_mw_R⟩

end B67H_2

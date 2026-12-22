import Mathlib.Tactic.Ring

namespace B74H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r84 (u : ℤ) : ℤ :=
  u ^ 24 + u ^ 22 - u ^ 18 - u ^ 16 + u ^ 12 - u ^ 8 - u ^ 6 + u ^ 2 + 1

def R28 (u : ℤ) : ℤ :=
  u ^ 28 - u ^ 14 + 1

def p3_84 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R28 u + 3 * u

def pi3_84 (u : ℤ) : ℤ × ℤ :=
  (u ^ 15 - u ^ 14 + u + 2, 2 * u ^ 15 - 2 * u ^ 14 - u + 1)

def ePow14 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  let x7 := eMul x6 x
  eMul x7 x7

/-- Universal `BLS84` (`k = 84, j = 0, D = 3`, `r_84(u) = Φ_84(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^14}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls84_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_84 u) = 3 * p3_84 u ∧
    2 * (pi3_84 u).1 - (pi3_84 u).2 = 3 * (u + 1) ∧
    p3_84 u - 3 * u = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) * r84 u ∧
    (r84 u ∣ (u ^ 42 + 1) ∧ r84 u ∣ (u ^ 84 - 1)) ∧
    r84 u ∣ eNorm ((ePow14 (pi3_84 u)).1 - 4782969, (ePow14 (pi3_84 u)).2) ∧
    r84 u ∣ eNorm ((ePow14 (pi3_84 u)).1, (ePow14 (pi3_84 u)).2 + 4782969) := by
  have hR28_eq : R28 u = (u ^ 4 - u ^ 2 + 1) * r84 u := by unfold R28 r84; ring
  have hdivR : r84 u ∣ R28 u := ⟨u ^ 4 - u ^ 2 + 1, by rw [hR28_eq]; ring⟩
  have hnorm : eNorm (pi3_84 u) = 3 * p3_84 u := by unfold eNorm pi3_84 p3_84 R28; ring
  have htr : 2 * (pi3_84 u).1 - (pi3_84 u).2 = 3 * (u + 1) := by unfold pi3_84; ring
  have hg1 : p3_84 u - 3 * u = (u - 1) ^ 2 * (u ^ 4 - u ^ 2 + 1) * r84 u := by
    unfold p3_84; rw [hR28_eq]; ring
  have hphi42 : r84 u ∣ (u ^ 42 + 1) :=
    dvd_trans hdivR ⟨u ^ 14 + 1, by unfold R28; ring⟩
  have hphi84 : r84 u ∣ (u ^ 84 - 1) :=
    dvd_trans hphi42 ⟨u ^ 42 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R28 u ∣ (x.1 - x'.1) → R28 u ∣ (x.2 - x'.2) →
      R28 u ∣ (y.1 - y'.1) → R28 u ∣ (y.2 - y'.2) →
      R28 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R28 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R28 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R28 u * k1 := by rw [h1]
    have hb : b = b' + R28 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R28 u * k2 := by rw [h2]
    have hc : c = c' + R28 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R28 u * k3 := by rw [h3]
    have hd : d = d' + R28 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R28 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R28 u * k1 * k3 - (b' * k4 + k2 * d' + R28 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R28 u * k1 * k4 + (b' * k3 + k2 * c' + R28 u * k2 * k3) -
             (b' * k4 + k2 * d' + R28 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R28 u ∣ (x.1 - x'.1) → R28 u ∣ (x.2 - x'.2) → R28 u ∣ eNorm x' → R28 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R28 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R28 u * k1 := by rw [h1]
    have hb : b = b' + R28 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R28 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R28 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R28 u * k1) ^ 2 - (a' + R28 u * k1) * (b' + R28 u * k2) + (b' + R28 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R28 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R28 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R28 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R28 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_84 u
  set r2 : ℤ × ℤ := (3 * u ^ 16 - 3 * u ^ 14 + 3 * u ^ 2 + 6, 6 * u ^ 16 - 6 * u ^ 14 - 3 * u ^ 2 + 3)
  set r3 : ℤ × ℤ := (9 * u ^ 17 - 9 * u ^ 14 + 9 * u ^ 3 + 18, 18 * u ^ 17 - 18 * u ^ 14 - 9 * u ^ 3 + 9)
  set r6 : ℤ × ℤ := (243 * u ^ 20 - 243 * u ^ 14 + 243 * u ^ 6 + 486, 486 * u ^ 20 - 486 * u ^ 14 - 243 * u ^ 6 + 243)
  set r7 : ℤ × ℤ := (729 * u ^ 21 - 729 * u ^ 14 + 729 * u ^ 7 + 1458, 1458 * u ^ 21 - 1458 * u ^ 14 - 729 * u ^ 7 + 729)
  set r14 : ℤ × ℤ := (1594323 * u ^ 14 + 1594323, -1594323 * u ^ 14 - 1594323)
  have h2a : R28 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_84 r2 R28; ring⟩
  have h2b : R28 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_84 r2 R28; ring⟩
  have h3a_aux : R28 u ∣ ((eMul r2 p1).1 - r3.1) :=
    ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul r2 p1 pi3_84 r3 R28; ring⟩
  have h3b_aux : R28 u ∣ ((eMul r2 p1).2 - r3.2) :=
    ⟨0, by unfold eMul r2 p1 pi3_84 r3 R28; ring⟩
  have h3_mul := hcong_mul (eMul p1 p1) p1 r2 p1 h2a h2b (by simp) (by simp)
  have h3a : R28 u ∣ ((eMul (eMul p1 p1) p1).1 - r3.1) := by
    have := Int.dvd_add h3_mul.1 h3a_aux; simpa [sub_add_sub_cancel] using this
  have h3b : R28 u ∣ ((eMul (eMul p1 p1) p1).2 - r3.2) := by
    have := Int.dvd_add h3_mul.2 h3b_aux; simpa [sub_add_sub_cancel] using this
  have h6a_aux : R28 u ∣ ((eMul r3 r3).1 - r6.1) :=
    ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold eMul r3 r6 R28; ring⟩
  have h6b_aux : R28 u ∣ ((eMul r3 r3).2 - r6.2) :=
    ⟨0, by unfold eMul r3 r6 R28; ring⟩
  have h6_mul := hcong_mul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1) r3 r3 h3a h3b h3a h3b
  have h6a : R28 u ∣ ((eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)).1 - r6.1) := by
    have := Int.dvd_add h6_mul.1 h6a_aux; simpa [sub_add_sub_cancel] using this
  have h6b : R28 u ∣ ((eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)).2 - r6.2) := by
    have := Int.dvd_add h6_mul.2 h6b_aux; simpa [sub_add_sub_cancel] using this
  have h7a_aux : R28 u ∣ ((eMul r6 p1).1 - r7.1) :=
    ⟨-729 * u ^ 7 + 729 * u ^ 6 + 729 * u - 729, by unfold eMul r6 p1 pi3_84 r7 R28; ring⟩
  have h7b_aux : R28 u ∣ ((eMul r6 p1).2 - r7.2) :=
    ⟨0, by unfold eMul r6 p1 pi3_84 r7 R28; ring⟩
  have h7_mul := hcong_mul
    (eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)) p1 r6 p1 h6a h6b (by simp) (by simp)
  have h7a : R28 u ∣ ((eMul (eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)) p1).1 - r7.1) := by
    have := Int.dvd_add h7_mul.1 h7a_aux; simpa [sub_add_sub_cancel] using this
  have h7b : R28 u ∣ ((eMul (eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)) p1).2 - r7.2) := by
    have := Int.dvd_add h7_mul.2 h7b_aux; simpa [sub_add_sub_cancel] using this
  have h14a_aux : R28 u ∣ ((eMul r7 r7).1 - r14.1) :=
    ⟨-1594323 * u ^ 14 + 3188646 * u ^ 7, by unfold eMul r7 r14 R28; ring⟩
  have h14b_aux : R28 u ∣ ((eMul r7 r7).2 - r14.2) :=
    ⟨3188646, by unfold eMul r7 r14 R28; ring⟩
  have h14_mul := hcong_mul
    (eMul (eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)) p1)
    (eMul (eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)) p1) r7 r7 h7a h7b h7a h7b
  have h14a : R28 u ∣ ((ePow14 p1).1 - r14.1) := by
    unfold ePow14; dsimp only
    have := Int.dvd_add h14_mul.1 h14a_aux; simpa [sub_add_sub_cancel] using this
  have h14b : R28 u ∣ ((ePow14 p1).2 - r14.2) := by
    unfold ePow14; dsimp only
    have := Int.dvd_add h14_mul.2 h14b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1_R : R28 u ∣ eNorm ((ePow14 p1).1 - 4782969, (ePow14 p1).2) := by
    refine hcong_norm ((ePow14 p1).1 - 4782969, (ePow14 p1).2) (r14.1 - 4782969, r14.2) (by simpa using h14a) h14b ?_
    exact ⟨7625597484987, by unfold eNorm r14 R28; ring⟩
  have hg2_mw_R : R28 u ∣ eNorm ((ePow14 p1).1, (ePow14 p1).2 + 4782969) := by
    refine hcong_norm ((ePow14 p1).1, (ePow14 p1).2 + 4782969) (r14.1, r14.2 + 4782969) h14a (by simpa using h14b) ?_
    exact ⟨7625597484987, by unfold eNorm r14 R28; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi42, hphi84⟩, dvd_trans hdivR hg2_1_R, dvd_trans hdivR hg2_mw_R⟩

end B74H_2

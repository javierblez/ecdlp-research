import Mathlib.Tactic.Ring

namespace B68H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r15 (u : ℤ) : ℤ :=
  u ^ 8 - u ^ 7 + u ^ 5 - u ^ 4 + u ^ 3 - u + 1

def R10 (u : ℤ) : ℤ :=
  u ^ 10 + u ^ 5 + 1

def p3_15 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R10 u + 3 * u

def pi3_15 (u : ℤ) : ℤ × ℤ :=
  (u ^ 6 - u ^ 5 + 2 * u + 1, 2 * u ^ 6 - 2 * u ^ 5 + u - 1)

def ePow5 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  eMul x4 x

/-- Universal `BLS15` (`k = 15, j = 0, D = 3`, `r_15(u) = Φ_15(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^5}` Cubic-Twist Divisibility Theorem. -/
theorem universal_bls15_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_15 u) = 3 * p3_15 u ∧
    2 * (pi3_15 u).1 - (pi3_15 u).2 = 3 * (u + 1) ∧
    p3_15 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 + u + 1) * r15 u ∧
    (r15 u ∣ (u ^ 10 + u ^ 5 + 1) ∧ r15 u ∣ (u ^ 15 - 1)) ∧
    r15 u ∣ eNorm ((ePow5 (pi3_15 u)).1 - 243, (ePow5 (pi3_15 u)).2) ∧
    r15 u ∣ eNorm ((ePow5 (pi3_15 u)).1 + 243, (ePow5 (pi3_15 u)).2 + 243) := by
  have hR10_eq : R10 u = (u ^ 2 + u + 1) * r15 u := by unfold R10 r15; ring
  have hdivR : r15 u ∣ R10 u := ⟨u ^ 2 + u + 1, by rw [hR10_eq]; ring⟩
  have hnorm : eNorm (pi3_15 u) = 3 * p3_15 u := by unfold eNorm pi3_15 p3_15 R10; ring
  have htr : 2 * (pi3_15 u).1 - (pi3_15 u).2 = 3 * (u + 1) := by unfold pi3_15; ring
  have hg1 : p3_15 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 + u + 1) * r15 u := by
    unfold p3_15; rw [hR10_eq]; ring
  have hphi10 : r15 u ∣ (u ^ 10 + u ^ 5 + 1) := hdivR
  have hphi15 : r15 u ∣ (u ^ 15 - 1) :=
    dvd_trans hdivR ⟨u ^ 5 - 1, by unfold R10; ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R10 u ∣ (x.1 - x'.1) → R10 u ∣ (x.2 - x'.2) →
      R10 u ∣ (y.1 - y'.1) → R10 u ∣ (y.2 - y'.2) →
      R10 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R10 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R10 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R10 u * k1 := by rw [h1]
    have hb : b = b' + R10 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R10 u * k2 := by rw [h2]
    have hc : c = c' + R10 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R10 u * k3 := by rw [h3]
    have hd : d = d' + R10 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R10 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R10 u * k1 * k3 - (b' * k4 + k2 * d' + R10 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R10 u * k1 * k4 + (b' * k3 + k2 * c' + R10 u * k2 * k3) -
             (b' * k4 + k2 * d' + R10 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R10 u ∣ (x.1 - x'.1) → R10 u ∣ (x.2 - x'.2) → R10 u ∣ eNorm x' → R10 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R10 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R10 u * k1 := by rw [h1]
    have hb : b = b' + R10 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R10 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R10 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R10 u * k1) ^ 2 - (a' + R10 u * k1) * (b' + R10 u * k2) + (b' + R10 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R10 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R10 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R10 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R10 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_15 u
  set r2 : ℤ × ℤ := (3 * u ^ 7 - 3 * u ^ 5 + 6 * u ^ 2 + 3, 6 * u ^ 7 - 6 * u ^ 5 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (27 * u ^ 9 - 27 * u ^ 5 + 54 * u ^ 4 + 27, 54 * u ^ 9 - 54 * u ^ 5 + 27 * u ^ 4 - 27)
  set r5 : ℤ × ℤ := (0, -243 * u ^ 5 - 243)
  have h2a : R10 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_15 r2 R10; ring⟩
  have h2b : R10 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_15 r2 R10; ring⟩
  have h4a_aux : R10 u ∣ ((eMul r2 r2).1 - r4.1) :=
    ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 R10; ring⟩
  have h4b_aux : R10 u ∣ ((eMul r2 r2).2 - r4.2) :=
    ⟨0, by unfold eMul r2 r4 R10; ring⟩
  have h4_mul := hcong_mul (eMul p1 p1) (eMul p1 p1) r2 r2 h2a h2b h2a h2b
  have h4a : R10 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).1 - r4.1) := by
    have := Int.dvd_add h4_mul.1 h4a_aux; simpa [sub_add_sub_cancel] using this
  have h4b : R10 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).2 - r4.2) := by
    have := Int.dvd_add h4_mul.2 h4b_aux; simpa [sub_add_sub_cancel] using this
  have h5a_aux : R10 u ∣ ((eMul r4 p1).1 - r5.1) :=
    ⟨-81 * u ^ 5 + 81 * u ^ 4 + 81 * u, by unfold eMul r4 p1 pi3_15 r5 R10; ring⟩
  have h5b_aux : R10 u ∣ ((eMul r4 p1).2 - r5.2) :=
    ⟨162, by unfold eMul r4 p1 pi3_15 r5 R10; ring⟩
  have h5_mul := hcong_mul (eMul (eMul p1 p1) (eMul p1 p1)) p1 r4 p1 h4a h4b (by simp) (by simp)
  have h5a : R10 u ∣ ((ePow5 p1).1 - r5.1) := by
    unfold ePow5; dsimp only
    have := Int.dvd_add h5_mul.1 h5a_aux; simpa [sub_add_sub_cancel] using this
  have h5b : R10 u ∣ ((ePow5 p1).2 - r5.2) := by
    unfold ePow5; dsimp only
    have := Int.dvd_add h5_mul.2 h5b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1_R : R10 u ∣ eNorm ((ePow5 p1).1 - 243, (ePow5 p1).2) := by
    refine hcong_norm ((ePow5 p1).1 - 243, (ePow5 p1).2) (r5.1 - 243, r5.2) (by simpa using h5a) h5b ?_
    exact ⟨59049, by unfold eNorm r5 R10; ring⟩
  have hg2_w2_R : R10 u ∣ eNorm ((ePow5 p1).1 + 243, (ePow5 p1).2 + 243) := by
    refine hcong_norm ((ePow5 p1).1 + 243, (ePow5 p1).2 + 243) (r5.1 + 243, r5.2 + 243)
      (by simpa using h5a) (by simpa using h5b) ?_
    exact ⟨59049, by unfold eNorm r5 R10; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi10, hphi15⟩, dvd_trans hdivR hg2_1_R, dvd_trans hdivR hg2_w2_R⟩

end B68H_2

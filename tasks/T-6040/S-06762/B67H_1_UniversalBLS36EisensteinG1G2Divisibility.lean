import Mathlib.Tactic.Ring

namespace B67H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r36 (u : ℤ) : ℤ :=
  u ^ 12 - u ^ 6 + 1

def p3_36 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * r36 u + 3 * u

def pi3_36 (u : ℤ) : ℤ × ℤ :=
  (u ^ 7 - u ^ 6 + u + 2, 2 * u ^ 7 - 2 * u ^ 6 - u + 1)

def ePow6 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  eMul x3 x3

/-- Universal `BLS36` (`k = 36, j = 0, D = 3`, `r_36(u) = Φ_36(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^6}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls36_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_36 u) = 3 * p3_36 u ∧
    2 * (pi3_36 u).1 - (pi3_36 u).2 = 3 * (u + 1) ∧
    p3_36 u - 3 * u = (u - 1) ^ 2 * r36 u ∧
    (r36 u ∣ (u ^ 18 + 1) ∧ r36 u ∣ (u ^ 36 - 1)) ∧
    r36 u ∣ eNorm ((ePow6 (pi3_36 u)).1 - 729, (ePow6 (pi3_36 u)).2) ∧
    r36 u ∣ eNorm ((ePow6 (pi3_36 u)).1, (ePow6 (pi3_36 u)).2 + 729) := by
  have hnorm : eNorm (pi3_36 u) = 3 * p3_36 u := by unfold eNorm pi3_36 p3_36 r36; ring
  have htr : 2 * (pi3_36 u).1 - (pi3_36 u).2 = 3 * (u + 1) := by unfold pi3_36; ring
  have hg1 : p3_36 u - 3 * u = (u - 1) ^ 2 * r36 u := by unfold p3_36; ring
  have hphi18 : r36 u ∣ (u ^ 18 + 1) := ⟨u ^ 6 + 1, by unfold r36; ring⟩
  have hphi36 : r36 u ∣ (u ^ 36 - 1) := ⟨(u ^ 18 - 1) * (u ^ 6 + 1), by unfold r36; ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      r36 u ∣ (x.1 - x'.1) → r36 u ∣ (x.2 - x'.2) →
      r36 u ∣ (y.1 - y'.1) → r36 u ∣ (y.2 - y'.2) →
      r36 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ r36 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + r36 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r36 u * k1 := by rw [h1]
    have hb : b = b' + r36 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r36 u * k2 := by rw [h2]
    have hc : c = c' + r36 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + r36 u * k3 := by rw [h3]
    have hd : d = d' + r36 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + r36 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + r36 u * k1 * k3 - (b' * k4 + k2 * d' + r36 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + r36 u * k1 * k4 + (b' * k3 + k2 * c' + r36 u * k2 * k3) -
             (b' * k4 + k2 * d' + r36 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      r36 u ∣ (x.1 - x'.1) → r36 u ∣ (x.2 - x'.2) → r36 u ∣ eNorm x' → r36 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + r36 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r36 u * k1 := by rw [h1]
    have hb : b = b' + r36 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r36 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r36 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + r36 u * k1) ^ 2 - (a' + r36 u * k1) * (b' + r36 u * k2) + (b' + r36 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          r36 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + r36 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = r36 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r36 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_36 u
  set r2 : ℤ × ℤ := (3 * u ^ 8 - 3 * u ^ 6 + 3 * u ^ 2 + 6, 6 * u ^ 8 - 6 * u ^ 6 - 3 * u ^ 2 + 3)
  set r3 : ℤ × ℤ := (9 * u ^ 9 - 9 * u ^ 6 + 9 * u ^ 3 + 18, 18 * u ^ 9 - 18 * u ^ 6 - 9 * u ^ 3 + 9)
  set r6 : ℤ × ℤ := (243 * u ^ 6 + 243, -243 * u ^ 6 - 243)
  have h2a : r36 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_36 r2 r36; ring⟩
  have h2b : r36 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_36 r2 r36; ring⟩
  have h3a_aux : r36 u ∣ ((eMul r2 p1).1 - r3.1) :=
    ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul r2 p1 pi3_36 r3 r36; ring⟩
  have h3b_aux : r36 u ∣ ((eMul r2 p1).2 - r3.2) :=
    ⟨0, by unfold eMul r2 p1 pi3_36 r3 r36; ring⟩
  have h3_mul := hcong_mul (eMul p1 p1) p1 r2 p1 h2a h2b (by simp) (by simp)
  have h3a : r36 u ∣ ((eMul (eMul p1 p1) p1).1 - r3.1) := by
    have := Int.dvd_add h3_mul.1 h3a_aux; simpa [sub_add_sub_cancel] using this
  have h3b : r36 u ∣ ((eMul (eMul p1 p1) p1).2 - r3.2) := by
    have := Int.dvd_add h3_mul.2 h3b_aux; simpa [sub_add_sub_cancel] using this
  have h6a_aux : r36 u ∣ ((eMul r3 r3).1 - r6.1) :=
    ⟨-243 * u ^ 6 + 486 * u ^ 3, by unfold eMul r3 r6 r36; ring⟩
  have h6b_aux : r36 u ∣ ((eMul r3 r3).2 - r6.2) :=
    ⟨486, by unfold eMul r3 r6 r36; ring⟩
  have h6_mul := hcong_mul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1) r3 r3 h3a h3b h3a h3b
  have h6a : r36 u ∣ ((ePow6 p1).1 - r6.1) := by
    unfold ePow6; dsimp only
    have := Int.dvd_add h6_mul.1 h6a_aux; simpa [sub_add_sub_cancel] using this
  have h6b : r36 u ∣ ((ePow6 p1).2 - r6.2) := by
    unfold ePow6; dsimp only
    have := Int.dvd_add h6_mul.2 h6b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r36 u ∣ eNorm ((ePow6 p1).1 - 729, (ePow6 p1).2) := by
    refine hcong_norm ((ePow6 p1).1 - 729, (ePow6 p1).2) (r6.1 - 729, r6.2) (by simpa using h6a) h6b ?_
    exact ⟨177147, by unfold eNorm r6 r36; ring⟩
  have hg2_mw : r36 u ∣ eNorm ((ePow6 p1).1, (ePow6 p1).2 + 729) := by
    refine hcong_norm ((ePow6 p1).1, (ePow6 p1).2 + 729) (r6.1, r6.2 + 729) h6a (by simpa using h6b) ?_
    exact ⟨177147, by unfold eNorm r6 r36; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi18, hphi36⟩, hg2_1, hg2_mw⟩

end B67H_1

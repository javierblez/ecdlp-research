import Mathlib.Tactic.Ring

namespace B65H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r30 (u : ℤ) : ℤ :=
  u ^ 8 + u ^ 7 - u ^ 5 - u ^ 4 - u ^ 3 + u + 1

def p3_30 (u : ℤ) : ℤ :=
  u ^ 12 - 2 * u ^ 11 + u ^ 10 - u ^ 7 + 2 * u ^ 6 - u ^ 5 + u ^ 2 + u + 1

def pi3_30 (u : ℤ) : ℤ × ℤ :=
  (u ^ 6 - u ^ 5 + u + 2, 2 * u ^ 6 - 2 * u ^ 5 - u + 1)

def ePow5 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  eMul x4 x

/-- Universal `BLS30` (`k = 30, j = 0, D = 3`, `r_30(u) = Φ_30(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^5}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls30_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_30 u) = 3 * p3_30 u ∧
    2 * (pi3_30 u).1 - (pi3_30 u).2 = 3 * (u + 1) ∧
    p3_30 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r30 u ∧
    (r30 u ∣ (u ^ 10 - u ^ 5 + 1) ∧ r30 u ∣ (u ^ 15 + 1)) ∧
    r30 u ∣ eNorm ((ePow5 (pi3_30 u)).1, (ePow5 (pi3_30 u)).2 + 243) ∧
    r30 u ∣ eNorm ((ePow5 (pi3_30 u)).1 - 243, (ePow5 (pi3_30 u)).2) := by
  have hnorm : eNorm (pi3_30 u) = 3 * p3_30 u := by unfold eNorm pi3_30 p3_30; ring
  have htr : 2 * (pi3_30 u).1 - (pi3_30 u).2 = 3 * (u + 1) := by unfold pi3_30; ring
  have hg1 : p3_30 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r30 u := by unfold p3_30 r30; ring
  have hphi10 : r30 u ∣ (u ^ 10 - u ^ 5 + 1) :=
    ⟨u ^ 2 - u + 1, by unfold r30; ring⟩
  have hphi15 : r30 u ∣ (u ^ 15 + 1) :=
    ⟨(u ^ 5 + 1) * (u ^ 2 - u + 1), by unfold r30; ring⟩
  -- Step-by-step congruence of ePow5 (pi3_30 u) mod r30 u:
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      r30 u ∣ (x.1 - x'.1) → r30 u ∣ (x.2 - x'.2) →
      r30 u ∣ (y.1 - y'.1) → r30 u ∣ (y.2 - y'.2) →
      r30 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ r30 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + r30 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r30 u * k1 := by rw [h1]
    have hb : b = b' + r30 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r30 u * k2 := by rw [h2]
    have hc : c = c' + r30 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + r30 u * k3 := by rw [h3]
    have hd : d = d' + r30 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + r30 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + r30 u * k1 * k3 - (b' * k4 + k2 * d' + r30 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + r30 u * k1 * k4 + (b' * k3 + k2 * c' + r30 u * k2 * k3) -
             (b' * k4 + k2 * d' + r30 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      r30 u ∣ (x.1 - x'.1) → r30 u ∣ (x.2 - x'.2) → r30 u ∣ eNorm x' → r30 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + r30 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r30 u * k1 := by rw [h1]
    have hb : b = b' + r30 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r30 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r30 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + r30 u * k1) ^ 2 - (a' + r30 u * k1) * (b' + r30 u * k2) + (b' + r30 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          r30 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + r30 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = r30 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r30 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_30 u
  set r2 : ℤ × ℤ := (3 * u ^ 7 - 3 * u ^ 5 + 3 * u ^ 2 + 6, 6 * u ^ 7 - 6 * u ^ 5 - 3 * u ^ 2 + 3)
  set r4 : ℤ × ℤ := (27 * u ^ 7 + 27 * u ^ 6 - 27 * u ^ 5 + 27 * u ^ 4 - 27 * u ^ 3 - 27 * u ^ 2 + 81,
                     54 * u ^ 7 + 54 * u ^ 6 - 54 * u ^ 5 - 27 * u ^ 4 - 54 * u ^ 3 - 54 * u ^ 2 + 81)
  set r5 : ℤ × ℤ := (81 * u ^ 5 + 81, -81 * u ^ 5 - 81)
  have h2a : r30 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 4 + 9 * u ^ 3 - 12 * u ^ 2 + 9 * u - 3, by unfold eMul p1 pi3_30 r2 r30; ring⟩
  have h2b : r30 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_30 r2 r30; ring⟩
  have h4a_aux : r30 u ∣ ((eMul r2 r2).1 - r4.1) :=
    ⟨-27 * u ^ 6 + 27 * u ^ 5 + 27 * u ^ 4 - 54 * u ^ 3 + 27 * u ^ 2 + 54 * u - 54, by unfold eMul r2 r4 r30; ring⟩
  have h4b_aux : r30 u ∣ ((eMul r2 r2).2 - r4.2) :=
    ⟨54 * u - 54, by unfold eMul r2 r4 r30; ring⟩
  have h4_mul := hcong_mul (eMul p1 p1) (eMul p1 p1) r2 r2 h2a h2b h2a h2b
  have h4a : r30 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).1 - r4.1) := by
    have := Int.dvd_add h4_mul.1 h4a_aux
    simpa [sub_add_sub_cancel] using this
  have h4b : r30 u ∣ ((eMul (eMul p1 p1) (eMul p1 p1)).2 - r4.2) := by
    have := Int.dvd_add h4_mul.2 h4b_aux
    simpa [sub_add_sub_cancel] using this
  have h5a_aux : r30 u ∣ ((eMul r4 p1).1 - r5.1) :=
    ⟨-81 * u ^ 5 + 81 * u ^ 4 + 81 * u ^ 3 - 162 * u ^ 2 + 162 * u, by unfold eMul r4 p1 pi3_30 r5 r30; ring⟩
  have h5b_aux : r30 u ∣ ((eMul r4 p1).2 - r5.2) :=
    ⟨81 * u ^ 2 - 162 * u + 243, by unfold eMul r4 p1 pi3_30 r5 r30; ring⟩
  have h5_mul := hcong_mul (eMul (eMul p1 p1) (eMul p1 p1)) p1 r4 p1 h4a h4b (by simp) (by simp)
  have h5a : r30 u ∣ ((ePow5 p1).1 - r5.1) := by
    unfold ePow5; dsimp only
    have := Int.dvd_add h5_mul.1 h5a_aux
    simpa [sub_add_sub_cancel] using this
  have h5b : r30 u ∣ ((ePow5 p1).2 - r5.2) := by
    unfold ePow5; dsimp only
    have := Int.dvd_add h5_mul.2 h5b_aux
    simpa [sub_add_sub_cancel] using this
  have hg2_w : r30 u ∣ eNorm ((ePow5 p1).1, (ePow5 p1).2 + 243) := by
    refine hcong_norm ((ePow5 p1).1, (ePow5 p1).2 + 243) (r5.1, r5.2 + 243) h5a ?_ ?_
    · simpa using h5b
    · exact ⟨19683 * u ^ 2 - 19683 * u + 19683, by unfold eNorm r5 r30; ring⟩
  have hg2_1 : r30 u ∣ eNorm ((ePow5 p1).1 - 243, (ePow5 p1).2) := by
    refine hcong_norm ((ePow5 p1).1 - 243, (ePow5 p1).2) (r5.1 - 243, r5.2) ?_ h5b ?_
    · simpa using h5a
    · exact ⟨19683 * u ^ 2 - 19683 * u + 19683, by unfold eNorm r5 r30; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi10, hphi15⟩, hg2_w, hg2_1⟩

end B65H_2

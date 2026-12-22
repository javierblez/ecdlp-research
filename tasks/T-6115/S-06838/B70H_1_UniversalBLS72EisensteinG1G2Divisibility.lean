import Mathlib.Tactic.Ring

namespace B70H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r72 (u : ℤ) : ℤ :=
  u ^ 24 - u ^ 12 + 1

def p3_72 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * r72 u + 3 * u

def pi3_72 (u : ℤ) : ℤ × ℤ :=
  (u ^ 13 - u ^ 12 + u + 2, 2 * u ^ 13 - 2 * u ^ 12 - u + 1)

def ePow12 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  eMul x6 x6

/-- Universal `BLS72` (`k = 72, j = 0, D = 3`, `r_72(u) = Φ_72(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^12}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls72_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_72 u) = 3 * p3_72 u ∧
    2 * (pi3_72 u).1 - (pi3_72 u).2 = 3 * (u + 1) ∧
    p3_72 u - 3 * u = (u - 1) ^ 2 * r72 u ∧
    (r72 u ∣ (u ^ 36 + 1) ∧ r72 u ∣ (u ^ 72 - 1)) ∧
    r72 u ∣ eNorm ((ePow12 (pi3_72 u)).1 - 531441, (ePow12 (pi3_72 u)).2) ∧
    r72 u ∣ eNorm ((ePow12 (pi3_72 u)).1, (ePow12 (pi3_72 u)).2 + 531441) := by
  have hnorm : eNorm (pi3_72 u) = 3 * p3_72 u := by unfold eNorm pi3_72 p3_72 r72; ring
  have htr : 2 * (pi3_72 u).1 - (pi3_72 u).2 = 3 * (u + 1) := by unfold pi3_72; ring
  have hg1 : p3_72 u - 3 * u = (u - 1) ^ 2 * r72 u := by unfold p3_72; ring
  have hphi36 : r72 u ∣ (u ^ 36 + 1) := ⟨u ^ 12 + 1, by unfold r72; ring⟩
  have hphi72 : r72 u ∣ (u ^ 72 - 1) := ⟨(u ^ 36 - 1) * (u ^ 12 + 1), by unfold r72; ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      r72 u ∣ (x.1 - x'.1) → r72 u ∣ (x.2 - x'.2) →
      r72 u ∣ (y.1 - y'.1) → r72 u ∣ (y.2 - y'.2) →
      r72 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ r72 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + r72 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r72 u * k1 := by rw [h1]
    have hb : b = b' + r72 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r72 u * k2 := by rw [h2]
    have hc : c = c' + r72 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + r72 u * k3 := by rw [h3]
    have hd : d = d' + r72 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + r72 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + r72 u * k1 * k3 - (b' * k4 + k2 * d' + r72 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + r72 u * k1 * k4 + (b' * k3 + k2 * c' + r72 u * k2 * k3) -
             (b' * k4 + k2 * d' + r72 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      r72 u ∣ (x.1 - x'.1) → r72 u ∣ (x.2 - x'.2) → r72 u ∣ eNorm x' → r72 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + r72 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + r72 u * k1 := by rw [h1]
    have hb : b = b' + r72 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + r72 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r72 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + r72 u * k1) ^ 2 - (a' + r72 u * k1) * (b' + r72 u * k2) + (b' + r72 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          r72 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + r72 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = r72 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + r72 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_72 u
  set r2 : ℤ × ℤ := (3 * u ^ 14 - 3 * u ^ 12 + 3 * u ^ 2 + 6, 6 * u ^ 14 - 6 * u ^ 12 - 3 * u ^ 2 + 3)
  set r3 : ℤ × ℤ := (9 * u ^ 15 - 9 * u ^ 12 + 9 * u ^ 3 + 18, 18 * u ^ 15 - 18 * u ^ 12 - 9 * u ^ 3 + 9)
  set r6 : ℤ × ℤ := (243 * u ^ 18 - 243 * u ^ 12 + 243 * u ^ 6 + 486, 486 * u ^ 18 - 486 * u ^ 12 - 243 * u ^ 6 + 243)
  set r12 : ℤ × ℤ := (177147 * u ^ 12 + 177147, -177147 * u ^ 12 - 177147)
  have h2a : r72 u ∣ ((eMul p1 p1).1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold eMul p1 pi3_72 r2 r72; ring⟩
  have h2b : r72 u ∣ ((eMul p1 p1).2 - r2.2) :=
    ⟨0, by unfold eMul p1 pi3_72 r2 r72; ring⟩
  have h3a_aux : r72 u ∣ ((eMul r2 p1).1 - r3.1) :=
    ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul r2 p1 pi3_72 r3 r72; ring⟩
  have h3b_aux : r72 u ∣ ((eMul r2 p1).2 - r3.2) :=
    ⟨0, by unfold eMul r2 p1 pi3_72 r3 r72; ring⟩
  have h3_mul := hcong_mul (eMul p1 p1) p1 r2 p1 h2a h2b (by simp) (by simp)
  have h3a : r72 u ∣ ((eMul (eMul p1 p1) p1).1 - r3.1) := by
    have := Int.dvd_add h3_mul.1 h3a_aux; simpa [sub_add_sub_cancel] using this
  have h3b : r72 u ∣ ((eMul (eMul p1 p1) p1).2 - r3.2) := by
    have := Int.dvd_add h3_mul.2 h3b_aux; simpa [sub_add_sub_cancel] using this
  have h6a_aux : r72 u ∣ ((eMul r3 r3).1 - r6.1) :=
    ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold eMul r3 r6 r72; ring⟩
  have h6b_aux : r72 u ∣ ((eMul r3 r3).2 - r6.2) :=
    ⟨0, by unfold eMul r3 r6 r72; ring⟩
  have h6_mul := hcong_mul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1) r3 r3 h3a h3b h3a h3b
  have h6a : r72 u ∣ ((eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)).1 - r6.1) := by
    have := Int.dvd_add h6_mul.1 h6a_aux; simpa [sub_add_sub_cancel] using this
  have h6b : r72 u ∣ ((eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)).2 - r6.2) := by
    have := Int.dvd_add h6_mul.2 h6b_aux; simpa [sub_add_sub_cancel] using this
  have h12a_aux : r72 u ∣ ((eMul r6 r6).1 - r12.1) :=
    ⟨-177147 * u ^ 12 + 354294 * u ^ 6, by unfold eMul r6 r12 r72; ring⟩
  have h12b_aux : r72 u ∣ ((eMul r6 r6).2 - r12.2) :=
    ⟨354294, by unfold eMul r6 r12 r72; ring⟩
  have h12_mul := hcong_mul
    (eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1))
    (eMul (eMul (eMul p1 p1) p1) (eMul (eMul p1 p1) p1)) r6 r6 h6a h6b h6a h6b
  have h12a : r72 u ∣ ((ePow12 p1).1 - r12.1) := by
    unfold ePow12; dsimp only
    have := Int.dvd_add h12_mul.1 h12a_aux; simpa [sub_add_sub_cancel] using this
  have h12b : r72 u ∣ ((ePow12 p1).2 - r12.2) := by
    unfold ePow12; dsimp only
    have := Int.dvd_add h12_mul.2 h12b_aux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r72 u ∣ eNorm ((ePow12 p1).1 - 531441, (ePow12 p1).2) := by
    refine hcong_norm ((ePow12 p1).1 - 531441, (ePow12 p1).2) (r12.1 - 531441, r12.2) (by simpa using h12a) h12b ?_
    exact ⟨94143178827, by unfold eNorm r12 r72; ring⟩
  have hg2_mw : r72 u ∣ eNorm ((ePow12 p1).1, (ePow12 p1).2 + 531441) := by
    refine hcong_norm ((ePow12 p1).1, (ePow12 p1).2 + 531441) (r12.1, r12.2 + 531441) h12a (by simpa using h12b) ?_
    exact ⟨94143178827, by unfold eNorm r12 r72; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi36, hphi72⟩, hg2_1, hg2_mw⟩

end B70H_1

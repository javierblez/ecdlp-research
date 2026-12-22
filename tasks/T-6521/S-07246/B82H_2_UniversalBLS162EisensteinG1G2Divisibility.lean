import Mathlib.Tactic.Ring

namespace B82H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r162 (u : ℤ) : ℤ :=
  u ^ 54 - u ^ 27 + 1

def R54 (u : ℤ) : ℤ :=
  u ^ 54 - u ^ 27 + 1

def p3_162 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R54 u + 3 * u

def pi3_162 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 28 + u ^ 27 + 2 * u + 1, -2 * u ^ 28 + 2 * u ^ 27 + u - 1)

def ePow27 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  let x12 := eMul x6 x6
  let x13 := eMul x12 x
  let x26 := eMul x13 x13
  eMul x26 x

/-- Universal `BLS162` (`k = 162, j = 0, D = 3`, `r_162(u) = Φ_162(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^27}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls162_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_162 u) = 3 * p3_162 u ∧
    2 * (pi3_162 u).1 - (pi3_162 u).2 = 3 * (u + 1) ∧
    p3_162 u - 3 * u = (u - 1) ^ 2 * (1) * r162 u ∧
    (r162 u ∣ (u ^ 81 + 1) ∧ r162 u ∣ (u ^ 162 - 1)) ∧
    r162 u ∣ eNorm ((ePow27 (pi3_162 u)).1 - 7625597484987, (ePow27 (pi3_162 u)).2) ∧
    r162 u ∣ eNorm ((ePow27 (pi3_162 u)).1 - 7625597484987, (ePow27 (pi3_162 u)).2 - 7625597484987) := by
  have hR_eq : R54 u = (1) * r162 u := by unfold R54 r162; ring
  have hdivR : r162 u ∣ R54 u := ⟨1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_162 u) = 3 * p3_162 u := by unfold eNorm pi3_162 p3_162 R54; ring
  have htr : 2 * (pi3_162 u).1 - (pi3_162 u).2 = 3 * (u + 1) := by unfold pi3_162; ring
  have hg1 : p3_162 u - 3 * u = (u - 1) ^ 2 * (1) * r162 u := by
    unfold p3_162; rw [hR_eq]; ring
  have hphi_mid : r162 u ∣ (u ^ 81 + 1) := dvd_trans hdivR ⟨u ^ 27 + 1, by unfold R54; ring⟩
  have hphi_k : r162 u ∣ (u ^ 162 - 1) := dvd_trans hphi_mid ⟨u ^ 81 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R54 u ∣ (x.1 - x'.1) → R54 u ∣ (x.2 - x'.2) →
      R54 u ∣ (y.1 - y'.1) → R54 u ∣ (y.2 - y'.2) →
      R54 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R54 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R54 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R54 u * k1 := by rw [h1]
    have hb : b = b' + R54 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R54 u * k2 := by rw [h2]
    have hc : c = c' + R54 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R54 u * k3 := by rw [h3]
    have hd : d = d' + R54 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R54 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R54 u * k1 * k3 - (b' * k4 + k2 * d' + R54 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R54 u * k1 * k4 + (b' * k3 + k2 * c' + R54 u * k2 * k3) -
             (b' * k4 + k2 * d' + R54 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R54 u ∣ (x.1 - x'.1) → R54 u ∣ (x.2 - x'.2) → R54 u ∣ eNorm x' → R54 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R54 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R54 u * k1 := by rw [h1]
    have hb : b = b' + R54 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R54 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R54 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R54 u * k1) ^ 2 - (a' + R54 u * k1) * (b' + R54 u * k2) + (b' + R54 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R54 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R54 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R54 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R54 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_162 u
  set x2 := eMul p1 p1
  set x3 := eMul x2 p1
  set x6 := eMul x3 x3
  set x12 := eMul x6 x6
  set x13 := eMul x12 p1
  set x26 := eMul x13 x13
  set r2 : ℤ × ℤ := (-3 * u ^ 29 + 3 * u ^ 27 + 6 * u ^ 2 + 3, -6 * u ^ 29 + 6 * u ^ 27 + 3 * u ^ 2 - 3)
  set r3 : ℤ × ℤ := (-9 * u ^ 30 + 9 * u ^ 27 + 18 * u ^ 3 + 9, -18 * u ^ 30 + 18 * u ^ 27 + 9 * u ^ 3 - 9)
  set r6 : ℤ × ℤ := (-243 * u ^ 33 + 243 * u ^ 27 + 486 * u ^ 6 + 243, -486 * u ^ 33 + 486 * u ^ 27 + 243 * u ^ 6 - 243)
  set r12 : ℤ × ℤ := (-177147 * u ^ 39 + 177147 * u ^ 27 + 354294 * u ^ 12 + 177147, -354294 * u ^ 39 + 354294 * u ^ 27 + 177147 * u ^ 12 - 177147)
  set r13 : ℤ × ℤ := (-531441 * u ^ 40 + 531441 * u ^ 27 + 1062882 * u ^ 13 + 531441, -1062882 * u ^ 40 + 1062882 * u ^ 27 + 531441 * u ^ 13 - 531441)
  set r26 : ℤ × ℤ := (-847288609443 * u ^ 53 + 847288609443 * u ^ 27 + 1694577218886 * u ^ 26 + 847288609443, -1694577218886 * u ^ 53 + 1694577218886 * u ^ 27 + 847288609443 * u ^ 26 - 847288609443)
  set r27 : ℤ × ℤ := (5083731656658 * u ^ 27 + 5083731656658, 2541865828329 * u ^ 27 + 2541865828329)
  have h2a : R54 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_162 r2 R54; ring⟩
  have h2b : R54 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_162 r2 R54; ring⟩
  have h3_mul := hcong_mul x2 p1 r2 p1 h2a h2b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h3a : R54 u ∣ (x3.1 - r3.1) := by
    have haux : R54 u ∣ ((eMul r2 p1).1 - r3.1) :=
      ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul p1 pi3_162 R54 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.1 haux; simpa [x3, sub_add_sub_cancel] using this
  have h3b : R54 u ∣ (x3.2 - r3.2) := by
    have haux : R54 u ∣ ((eMul r2 p1).2 - r3.2) :=
      ⟨0, by unfold eMul p1 pi3_162 R54 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.2 haux; simpa [x3, sub_add_sub_cancel] using this
  have h6_mul := hcong_mul x3 x3 r3 r3 h3a h3b h3a h3b
  have h6a : R54 u ∣ (x6.1 - r6.1) := by
    have haux : R54 u ∣ ((eMul r3 r3).1 - r6.1) :=
      ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold R54 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.1 haux; simpa [x6, sub_add_sub_cancel] using this
  have h6b : R54 u ∣ (x6.2 - r6.2) := by
    have haux : R54 u ∣ ((eMul r3 r3).2 - r6.2) :=
      ⟨0, by unfold R54 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.2 haux; simpa [x6, sub_add_sub_cancel] using this
  have h12_mul := hcong_mul x6 x6 r6 r6 h6a h6b h6a h6b
  have h12a : R54 u ∣ (x12.1 - r12.1) := by
    have haux : R54 u ∣ ((eMul r6 r6).1 - r12.1) :=
      ⟨-177147 * u ^ 12 + 354294 * u ^ 6 - 177147, by unfold R54 eMul r12 r6; ring⟩
    have := Int.dvd_add h12_mul.1 haux; simpa [x12, sub_add_sub_cancel] using this
  have h12b : R54 u ∣ (x12.2 - r12.2) := by
    have haux : R54 u ∣ ((eMul r6 r6).2 - r12.2) :=
      ⟨0, by unfold R54 eMul r12 r6; ring⟩
    have := Int.dvd_add h12_mul.2 haux; simpa [x12, sub_add_sub_cancel] using this
  have h13_mul := hcong_mul x12 p1 r12 p1 h12a h12b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h13a : R54 u ∣ (x13.1 - r13.1) := by
    have haux : R54 u ∣ ((eMul r12 p1).1 - r13.1) :=
      ⟨-531441 * u ^ 13 + 531441 * u ^ 12 + 531441 * u - 531441, by unfold eMul p1 pi3_162 R54 r12 r13; ring⟩
    have := Int.dvd_add h13_mul.1 haux; simpa [x13, sub_add_sub_cancel] using this
  have h13b : R54 u ∣ (x13.2 - r13.2) := by
    have haux : R54 u ∣ ((eMul r12 p1).2 - r13.2) :=
      ⟨0, by unfold eMul p1 pi3_162 R54 r12 r13; ring⟩
    have := Int.dvd_add h13_mul.2 haux; simpa [x13, sub_add_sub_cancel] using this
  have h26_mul := hcong_mul x13 x13 r13 r13 h13a h13b h13a h13b
  have h26a : R54 u ∣ (x26.1 - r26.1) := by
    have haux : R54 u ∣ ((eMul r13 r13).1 - r26.1) :=
      ⟨-847288609443 * u ^ 26 + 1694577218886 * u ^ 13 - 847288609443, by unfold R54 eMul r13 r26; ring⟩
    have := Int.dvd_add h26_mul.1 haux; simpa [x26, sub_add_sub_cancel] using this
  have h26b : R54 u ∣ (x26.2 - r26.2) := by
    have haux : R54 u ∣ ((eMul r13 r13).2 - r26.2) :=
      ⟨0, by unfold R54 eMul r13 r26; ring⟩
    have := Int.dvd_add h26_mul.2 haux; simpa [x26, sub_add_sub_cancel] using this
  have h27_mul := hcong_mul x26 p1 r26 p1 h26a h26b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R54 u ∣ ((ePow27 p1).1 - r27.1) := by
    have haux : R54 u ∣ ((eMul r26 p1).1 - r27.1) :=
      ⟨-2541865828329 * u ^ 27 + 2541865828329 * u ^ 26 + 2541865828329 * u - 5083731656658, by unfold eMul p1 pi3_162 R54 r26 r27; ring⟩
    have heq : ePow27 p1 = eMul x26 p1 := rfl
    rw [heq]; have := Int.dvd_add h27_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R54 u ∣ ((ePow27 p1).2 - r27.2) := by
    have haux : R54 u ∣ ((eMul r26 p1).2 - r27.2) :=
      ⟨-5083731656658, by unfold eMul p1 pi3_162 R54 r26 r27; ring⟩
    have heq : ePow27 p1 = eMul x26 p1 := rfl
    rw [heq]; have := Int.dvd_add h27_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r162 u ∣ eNorm ((ePow27 p1).1 - 7625597484987, (ePow27 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow27 p1).1 - 7625597484987, (ePow27 p1).2) (r27.1 - 7625597484987, r27.2) (by simpa using hma) hmb ?_
    exact ⟨19383245667680019896796723, by unfold eNorm r27 R54; ring⟩
  have hg2_2 : r162 u ∣ eNorm ((ePow27 (p1)).1 - 7625597484987, (ePow27 (p1)).2 - 7625597484987) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow27 (p1)).1 - 7625597484987, (ePow27 (p1)).2 - 7625597484987) (r27.1 - 7625597484987, r27.2 - 7625597484987) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨19383245667680019896796723, by unfold eNorm r27 R54; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B82H_2

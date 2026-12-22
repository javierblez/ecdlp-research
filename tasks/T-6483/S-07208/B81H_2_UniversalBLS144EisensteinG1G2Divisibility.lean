import Mathlib.Tactic.Ring

namespace B81H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r144 (u : ℤ) : ℤ :=
  u ^ 48 - u ^ 24 + 1

def R48 (u : ℤ) : ℤ :=
  u ^ 48 - u ^ 24 + 1

def p3_144 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R48 u + 3 * u

def pi3_144 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 25 + u ^ 24 + 2 * u + 1, -2 * u ^ 25 + 2 * u ^ 24 + u - 1)

def ePow24 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x3 := eMul x2 x
  let x6 := eMul x3 x3
  let x12 := eMul x6 x6
  eMul x12 x12

/-- Universal `BLS144` (`k = 144, j = 0, D = 3`, `r_144(u) = Φ_144(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^24}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls144_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_144 u) = 3 * p3_144 u ∧
    2 * (pi3_144 u).1 - (pi3_144 u).2 = 3 * (u + 1) ∧
    p3_144 u - 3 * u = (u - 1) ^ 2 * (1) * r144 u ∧
    (r144 u ∣ (u ^ 72 + 1) ∧ r144 u ∣ (u ^ 144 - 1)) ∧
    r144 u ∣ eNorm ((ePow24 (pi3_144 u)).1 - 282429536481, (ePow24 (pi3_144 u)).2) ∧
    r144 u ∣ eNorm ((ePow24 (pi3_144 u)).1 - 282429536481, (ePow24 (pi3_144 u)).2 - 282429536481) := by
  have hR_eq : R48 u = (1) * r144 u := by unfold R48 r144; ring
  have hdivR : r144 u ∣ R48 u := ⟨1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_144 u) = 3 * p3_144 u := by unfold eNorm pi3_144 p3_144 R48; ring
  have htr : 2 * (pi3_144 u).1 - (pi3_144 u).2 = 3 * (u + 1) := by unfold pi3_144; ring
  have hg1 : p3_144 u - 3 * u = (u - 1) ^ 2 * (1) * r144 u := by
    unfold p3_144; rw [hR_eq]; ring
  have hphi_mid : r144 u ∣ (u ^ 72 + 1) := dvd_trans hdivR ⟨u ^ 24 + 1, by unfold R48; ring⟩
  have hphi_k : r144 u ∣ (u ^ 144 - 1) := dvd_trans hphi_mid ⟨u ^ 72 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R48 u ∣ (x.1 - x'.1) → R48 u ∣ (x.2 - x'.2) →
      R48 u ∣ (y.1 - y'.1) → R48 u ∣ (y.2 - y'.2) →
      R48 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R48 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R48 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R48 u * k1 := by rw [h1]
    have hb : b = b' + R48 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R48 u * k2 := by rw [h2]
    have hc : c = c' + R48 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R48 u * k3 := by rw [h3]
    have hd : d = d' + R48 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R48 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R48 u * k1 * k3 - (b' * k4 + k2 * d' + R48 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R48 u * k1 * k4 + (b' * k3 + k2 * c' + R48 u * k2 * k3) -
             (b' * k4 + k2 * d' + R48 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R48 u ∣ (x.1 - x'.1) → R48 u ∣ (x.2 - x'.2) → R48 u ∣ eNorm x' → R48 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R48 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R48 u * k1 := by rw [h1]
    have hb : b = b' + R48 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R48 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R48 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R48 u * k1) ^ 2 - (a' + R48 u * k1) * (b' + R48 u * k2) + (b' + R48 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R48 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R48 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R48 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R48 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_144 u
  set x2 := eMul p1 p1
  set x3 := eMul x2 p1
  set x6 := eMul x3 x3
  set x12 := eMul x6 x6
  set r2 : ℤ × ℤ := (-3 * u ^ 26 + 3 * u ^ 24 + 6 * u ^ 2 + 3, -6 * u ^ 26 + 6 * u ^ 24 + 3 * u ^ 2 - 3)
  set r3 : ℤ × ℤ := (-9 * u ^ 27 + 9 * u ^ 24 + 18 * u ^ 3 + 9, -18 * u ^ 27 + 18 * u ^ 24 + 9 * u ^ 3 - 9)
  set r6 : ℤ × ℤ := (-243 * u ^ 30 + 243 * u ^ 24 + 486 * u ^ 6 + 243, -486 * u ^ 30 + 486 * u ^ 24 + 243 * u ^ 6 - 243)
  set r12 : ℤ × ℤ := (-177147 * u ^ 36 + 177147 * u ^ 24 + 354294 * u ^ 12 + 177147, -354294 * u ^ 36 + 354294 * u ^ 24 + 177147 * u ^ 12 - 177147)
  set r24 : ℤ × ℤ := (188286357654 * u ^ 24 + 188286357654, 94143178827 * u ^ 24 + 94143178827)
  have h2a : R48 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_144 r2 R48; ring⟩
  have h2b : R48 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_144 r2 R48; ring⟩
  have h3_mul := hcong_mul x2 p1 r2 p1 h2a h2b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h3a : R48 u ∣ (x3.1 - r3.1) := by
    have haux : R48 u ∣ ((eMul r2 p1).1 - r3.1) :=
      ⟨-9 * u ^ 3 + 9 * u ^ 2 + 9 * u - 9, by unfold eMul p1 pi3_144 R48 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.1 haux; simpa [x3, sub_add_sub_cancel] using this
  have h3b : R48 u ∣ (x3.2 - r3.2) := by
    have haux : R48 u ∣ ((eMul r2 p1).2 - r3.2) :=
      ⟨0, by unfold eMul p1 pi3_144 R48 r2 r3; ring⟩
    have := Int.dvd_add h3_mul.2 haux; simpa [x3, sub_add_sub_cancel] using this
  have h6_mul := hcong_mul x3 x3 r3 r3 h3a h3b h3a h3b
  have h6a : R48 u ∣ (x6.1 - r6.1) := by
    have haux : R48 u ∣ ((eMul r3 r3).1 - r6.1) :=
      ⟨-243 * u ^ 6 + 486 * u ^ 3 - 243, by unfold R48 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.1 haux; simpa [x6, sub_add_sub_cancel] using this
  have h6b : R48 u ∣ (x6.2 - r6.2) := by
    have haux : R48 u ∣ ((eMul r3 r3).2 - r6.2) :=
      ⟨0, by unfold R48 eMul r3 r6; ring⟩
    have := Int.dvd_add h6_mul.2 haux; simpa [x6, sub_add_sub_cancel] using this
  have h12_mul := hcong_mul x6 x6 r6 r6 h6a h6b h6a h6b
  have h12a : R48 u ∣ (x12.1 - r12.1) := by
    have haux : R48 u ∣ ((eMul r6 r6).1 - r12.1) :=
      ⟨-177147 * u ^ 12 + 354294 * u ^ 6 - 177147, by unfold R48 eMul r12 r6; ring⟩
    have := Int.dvd_add h12_mul.1 haux; simpa [x12, sub_add_sub_cancel] using this
  have h12b : R48 u ∣ (x12.2 - r12.2) := by
    have haux : R48 u ∣ ((eMul r6 r6).2 - r12.2) :=
      ⟨0, by unfold R48 eMul r12 r6; ring⟩
    have := Int.dvd_add h12_mul.2 haux; simpa [x12, sub_add_sub_cancel] using this
  have h24_mul := hcong_mul x12 x12 r12 r12 h12a h12b h12a h12b
  have hma : R48 u ∣ ((ePow24 p1).1 - r24.1) := by
    have haux : R48 u ∣ ((eMul r12 r12).1 - r24.1) :=
      ⟨-94143178827 * u ^ 24 + 188286357654 * u ^ 12 - 188286357654, by unfold R48 eMul r12 r24; ring⟩
    have heq : ePow24 p1 = eMul x12 x12 := rfl
    rw [heq]; have := Int.dvd_add h24_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R48 u ∣ ((ePow24 p1).2 - r24.2) := by
    have haux : R48 u ∣ ((eMul r12 r12).2 - r24.2) :=
      ⟨-188286357654, by unfold R48 eMul r12 r24; ring⟩
    have heq : ePow24 p1 = eMul x12 x12 := rfl
    rw [heq]; have := Int.dvd_add h24_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r144 u ∣ eNorm ((ePow24 p1).1 - 282429536481, (ePow24 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow24 p1).1 - 282429536481, (ePow24 p1).2) (r24.1 - 282429536481, r24.2) (by simpa using hma) hmb ?_
    exact ⟨26588814358957503287787, by unfold eNorm r24 R48; ring⟩
  have hg2_2 : r144 u ∣ eNorm ((ePow24 (p1)).1 - 282429536481, (ePow24 (p1)).2 - 282429536481) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow24 (p1)).1 - 282429536481, (ePow24 (p1)).2 - 282429536481) (r24.1 - 282429536481, r24.2 - 282429536481) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨26588814358957503287787, by unfold eNorm r24 R48; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B81H_2

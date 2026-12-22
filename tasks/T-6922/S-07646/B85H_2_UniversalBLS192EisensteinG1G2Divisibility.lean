import Mathlib.Tactic.Ring

namespace B85H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r192 (u : ℤ) : ℤ :=
  u ^ 64 - u ^ 32 + 1

def R64 (u : ℤ) : ℤ :=
  u ^ 64 - u ^ 32 + 1

def p3_192 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R64 u + 3 * u

def pi3_192 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 33 + u ^ 32 + 2 * u + 1, -2 * u ^ 33 + 2 * u ^ 32 + u - 1)

def ePow32 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x8 := eMul x4 x4
  let x16 := eMul x8 x8
  eMul x16 x16

/-- Universal `BLS192` (`k = 192, j = 0, D = 3`, `r_192(u) = Φ_192(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^32}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls192_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_192 u) = 3 * p3_192 u ∧
    2 * (pi3_192 u).1 - (pi3_192 u).2 = 3 * (u + 1) ∧
    p3_192 u - 3 * u = (u - 1) ^ 2 * (1) * r192 u ∧
    (r192 u ∣ (u ^ 96 + 1) ∧ r192 u ∣ (u ^ 192 - 1)) ∧
    r192 u ∣ eNorm ((ePow32 (pi3_192 u)).1 - 1853020188851841, (ePow32 (pi3_192 u)).2) ∧
    r192 u ∣ eNorm ((ePow32 (pi3_192 u)).1 - 1853020188851841, (ePow32 (pi3_192 u)).2 - 1853020188851841) := by
  have hR_eq : R64 u = (1) * r192 u := by unfold R64 r192; ring
  have hdivR : r192 u ∣ R64 u := ⟨1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_192 u) = 3 * p3_192 u := by unfold eNorm pi3_192 p3_192 R64; ring
  have htr : 2 * (pi3_192 u).1 - (pi3_192 u).2 = 3 * (u + 1) := by unfold pi3_192; ring
  have hg1 : p3_192 u - 3 * u = (u - 1) ^ 2 * (1) * r192 u := by
    unfold p3_192; rw [hR_eq]; ring
  have hphi_mid : r192 u ∣ (u ^ 96 + 1) := dvd_trans hdivR ⟨u ^ 32 + 1, by unfold R64; ring⟩
  have hphi_k : r192 u ∣ (u ^ 192 - 1) := dvd_trans hphi_mid ⟨u ^ 96 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R64 u ∣ (x.1 - x'.1) → R64 u ∣ (x.2 - x'.2) →
      R64 u ∣ (y.1 - y'.1) → R64 u ∣ (y.2 - y'.2) →
      R64 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R64 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R64 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R64 u * k1 := by rw [h1]
    have hb : b = b' + R64 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R64 u * k2 := by rw [h2]
    have hc : c = c' + R64 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R64 u * k3 := by rw [h3]
    have hd : d = d' + R64 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R64 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R64 u * k1 * k3 - (b' * k4 + k2 * d' + R64 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R64 u * k1 * k4 + (b' * k3 + k2 * c' + R64 u * k2 * k3) -
             (b' * k4 + k2 * d' + R64 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R64 u ∣ (x.1 - x'.1) → R64 u ∣ (x.2 - x'.2) → R64 u ∣ eNorm x' → R64 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R64 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R64 u * k1 := by rw [h1]
    have hb : b = b' + R64 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R64 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R64 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R64 u * k1) ^ 2 - (a' + R64 u * k1) * (b' + R64 u * k2) + (b' + R64 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R64 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R64 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R64 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R64 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_192 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x8 := eMul x4 x4
  set x16 := eMul x8 x8
  set r2 : ℤ × ℤ := (-3 * u ^ 34 + 3 * u ^ 32 + 6 * u ^ 2 + 3, -6 * u ^ 34 + 6 * u ^ 32 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (-27 * u ^ 36 + 27 * u ^ 32 + 54 * u ^ 4 + 27, -54 * u ^ 36 + 54 * u ^ 32 + 27 * u ^ 4 - 27)
  set r8 : ℤ × ℤ := (-2187 * u ^ 40 + 2187 * u ^ 32 + 4374 * u ^ 8 + 2187, -4374 * u ^ 40 + 4374 * u ^ 32 + 2187 * u ^ 8 - 2187)
  set r16 : ℤ × ℤ := (-14348907 * u ^ 48 + 14348907 * u ^ 32 + 28697814 * u ^ 16 + 14348907, -28697814 * u ^ 48 + 28697814 * u ^ 32 + 14348907 * u ^ 16 - 14348907)
  set r32 : ℤ × ℤ := (1235346792567894 * u ^ 32 + 1235346792567894, 617673396283947 * u ^ 32 + 617673396283947)
  have h2a : R64 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_192 r2 R64; ring⟩
  have h2b : R64 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_192 r2 R64; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R64 u ∣ (x4.1 - r4.1) := by
    have haux : R64 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold R64 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R64 u ∣ (x4.2 - r4.2) := by
    have haux : R64 u ∣ ((eMul r2 r2).2 - r4.2) :=
      ⟨0, by unfold R64 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h8_mul := hcong_mul x4 x4 r4 r4 h4a h4b h4a h4b
  have h8a : R64 u ∣ (x8.1 - r8.1) := by
    have haux : R64 u ∣ ((eMul r4 r4).1 - r8.1) :=
      ⟨-2187 * u ^ 8 + 4374 * u ^ 4 - 2187, by unfold R64 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.1 haux; simpa [x8, sub_add_sub_cancel] using this
  have h8b : R64 u ∣ (x8.2 - r8.2) := by
    have haux : R64 u ∣ ((eMul r4 r4).2 - r8.2) :=
      ⟨0, by unfold R64 eMul r4 r8; ring⟩
    have := Int.dvd_add h8_mul.2 haux; simpa [x8, sub_add_sub_cancel] using this
  have h16_mul := hcong_mul x8 x8 r8 r8 h8a h8b h8a h8b
  have h16a : R64 u ∣ (x16.1 - r16.1) := by
    have haux : R64 u ∣ ((eMul r8 r8).1 - r16.1) :=
      ⟨-14348907 * u ^ 16 + 28697814 * u ^ 8 - 14348907, by unfold R64 eMul r16 r8; ring⟩
    have := Int.dvd_add h16_mul.1 haux; simpa [x16, sub_add_sub_cancel] using this
  have h16b : R64 u ∣ (x16.2 - r16.2) := by
    have haux : R64 u ∣ ((eMul r8 r8).2 - r16.2) :=
      ⟨0, by unfold R64 eMul r16 r8; ring⟩
    have := Int.dvd_add h16_mul.2 haux; simpa [x16, sub_add_sub_cancel] using this
  have h32_mul := hcong_mul x16 x16 r16 r16 h16a h16b h16a h16b
  have hma : R64 u ∣ ((ePow32 p1).1 - r32.1) := by
    have haux : R64 u ∣ ((eMul r16 r16).1 - r32.1) :=
      ⟨-617673396283947 * u ^ 32 + 1235346792567894 * u ^ 16 - 1235346792567894, by unfold R64 eMul r16 r32; ring⟩
    have heq : ePow32 p1 = eMul x16 x16 := rfl
    rw [heq]; have := Int.dvd_add h32_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R64 u ∣ ((ePow32 p1).2 - r32.2) := by
    have haux : R64 u ∣ ((eMul r16 r16).2 - r32.2) :=
      ⟨-1235346792567894, by unfold R64 eMul r16 r32; ring⟩
    have heq : ePow32 p1 = eMul x16 x16 := rfl
    rw [heq]; have := Int.dvd_add h32_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r192 u ∣ eNorm ((ePow32 p1).1 - 1853020188851841, (ePow32 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow32 p1).1 - 1853020188851841, (ePow32 p1).2) (r32.1 - 1853020188851841, r32.2) (by simpa using hma) hmb ?_
    exact ⟨1144561273430837494885949696427, by unfold eNorm r32 R64; ring⟩
  have hg2_2 : r192 u ∣ eNorm ((ePow32 (p1)).1 - 1853020188851841, (ePow32 (p1)).2 - 1853020188851841) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow32 (p1)).1 - 1853020188851841, (ePow32 (p1)).2 - 1853020188851841) (r32.1 - 1853020188851841, r32.2 - 1853020188851841) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨1144561273430837494885949696427, by unfold eNorm r32 R64; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B85H_2

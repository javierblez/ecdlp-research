import Mathlib.Tactic.Ring

namespace B77H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r120 (u : ℤ) : ℤ :=
  u ^ 32 + u ^ 28 - u ^ 20 - u ^ 16 - u ^ 12 + u ^ 4 + 1

def R40 (u : ℤ) : ℤ :=
  u ^ 40 - u ^ 20 + 1

def p3_120 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R40 u + 3 * u

def pi3_120 (u : ℤ) : ℤ × ℤ :=
  (u ^ 21 - u ^ 20 + u + 2, 2 * u ^ 21 - 2 * u ^ 20 - u + 1)

def ePow20 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x5 := eMul x4 x
  let x10 := eMul x5 x5
  eMul x10 x10

/-- Universal `BLS120` (`k = 120, j = 0, D = 3`, `r_120(u) = Φ_120(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^20}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls120_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_120 u) = 3 * p3_120 u ∧
    2 * (pi3_120 u).1 - (pi3_120 u).2 = 3 * (u + 1) ∧
    p3_120 u - 3 * u = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) * r120 u ∧
    (r120 u ∣ (u ^ 60 + 1) ∧ r120 u ∣ (u ^ 120 - 1)) ∧
    r120 u ∣ eNorm ((ePow20 (pi3_120 u)).1 - 3486784401, (ePow20 (pi3_120 u)).2) ∧
    r120 u ∣ eNorm ((ePow20 (pi3_120 u)).1, (ePow20 (pi3_120 u)).2 + 3486784401) := by
  have hR40_eq : R40 u = (u ^ 8 - u ^ 4 + 1) * r120 u := by unfold R40 r120; ring
  have hdivR : r120 u ∣ R40 u := ⟨u ^ 8 - u ^ 4 + 1, by rw [hR40_eq]; ring⟩
  have hnorm : eNorm (pi3_120 u) = 3 * p3_120 u := by unfold eNorm pi3_120 p3_120 R40; ring
  have htr : 2 * (pi3_120 u).1 - (pi3_120 u).2 = 3 * (u + 1) := by unfold pi3_120; ring
  have hg1 : p3_120 u - 3 * u = (u - 1) ^ 2 * (u ^ 8 - u ^ 4 + 1) * r120 u := by
    unfold p3_120; rw [hR40_eq]; ring
  have hphi60 : r120 u ∣ (u ^ 60 + 1) := dvd_trans hdivR ⟨u ^ 20 + 1, by unfold R40; ring⟩
  have hphi120 : r120 u ∣ (u ^ 120 - 1) := dvd_trans hphi60 ⟨u ^ 60 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R40 u ∣ (x.1 - x'.1) → R40 u ∣ (x.2 - x'.2) →
      R40 u ∣ (y.1 - y'.1) → R40 u ∣ (y.2 - y'.2) →
      R40 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R40 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R40 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R40 u * k1 := by rw [h1]
    have hb : b = b' + R40 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R40 u * k2 := by rw [h2]
    have hc : c = c' + R40 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R40 u * k3 := by rw [h3]
    have hd : d = d' + R40 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R40 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R40 u * k1 * k3 - (b' * k4 + k2 * d' + R40 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R40 u * k1 * k4 + (b' * k3 + k2 * c' + R40 u * k2 * k3) -
             (b' * k4 + k2 * d' + R40 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R40 u ∣ (x.1 - x'.1) → R40 u ∣ (x.2 - x'.2) → R40 u ∣ eNorm x' → R40 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R40 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R40 u * k1 := by rw [h1]
    have hb : b = b' + R40 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R40 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R40 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R40 u * k1) ^ 2 - (a' + R40 u * k1) * (b' + R40 u * k2) + (b' + R40 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R40 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R40 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R40 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R40 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_120 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x5 := eMul x4 p1
  set x10 := eMul x5 x5
  set r2 : ℤ × ℤ := (3 * u ^ 22 - 3 * u ^ 20 + 3 * u ^ 2 + 6, 6 * u ^ 22 - 6 * u ^ 20 - 3 * u ^ 2 + 3)
  set r4 : ℤ × ℤ := (27 * u ^ 24 - 27 * u ^ 20 + 27 * u ^ 4 + 54, 54 * u ^ 24 - 54 * u ^ 20 - 27 * u ^ 4 + 27)
  set r5 : ℤ × ℤ := (81 * u ^ 25 - 81 * u ^ 20 + 81 * u ^ 5 + 162, 162 * u ^ 25 - 162 * u ^ 20 - 81 * u ^ 5 + 81)
  set r10 : ℤ × ℤ := (19683 * u ^ 30 - 19683 * u ^ 20 + 19683 * u ^ 10 + 39366,
                      39366 * u ^ 30 - 39366 * u ^ 20 - 19683 * u ^ 10 + 19683)
  set r20 : ℤ × ℤ := (1162261467 * u ^ 20 + 1162261467, -1162261467 * u ^ 20 - 1162261467)
  have h2a : R40 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_120 r2 R40; ring⟩
  have h2b : R40 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_120 r2 R40; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R40 u ∣ (x4.1 - r4.1) := by
    have haux : R40 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 R40; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R40 u ∣ (x4.2 - r4.2) := by
    have haux : R40 u ∣ ((eMul r2 r2).2 - r4.2) := ⟨0, by unfold eMul r2 r4 R40; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h5_mul := hcong_mul x4 p1 r4 p1 h4a h4b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h5a : R40 u ∣ (x5.1 - r5.1) := by
    have haux : R40 u ∣ ((eMul r4 p1).1 - r5.1) :=
      ⟨-81 * u ^ 5 + 81 * u ^ 4 + 81 * u - 81, by unfold eMul r4 p1 pi3_120 r5 R40; ring⟩
    have := Int.dvd_add h5_mul.1 haux; simpa [x5, sub_add_sub_cancel] using this
  have h5b : R40 u ∣ (x5.2 - r5.2) := by
    have haux : R40 u ∣ ((eMul r4 p1).2 - r5.2) := ⟨0, by unfold eMul r4 p1 pi3_120 r5 R40; ring⟩
    have := Int.dvd_add h5_mul.2 haux; simpa [x5, sub_add_sub_cancel] using this
  have h10_mul := hcong_mul x5 x5 r5 r5 h5a h5b h5a h5b
  have h10a : R40 u ∣ (x10.1 - r10.1) := by
    have haux : R40 u ∣ ((eMul r5 r5).1 - r10.1) :=
      ⟨-19683 * u ^ 10 + 39366 * u ^ 5 - 19683, by unfold eMul r5 r10 R40; ring⟩
    have := Int.dvd_add h10_mul.1 haux; simpa [x10, sub_add_sub_cancel] using this
  have h10b : R40 u ∣ (x10.2 - r10.2) := by
    have haux : R40 u ∣ ((eMul r5 r5).2 - r10.2) := ⟨0, by unfold eMul r5 r10 R40; ring⟩
    have := Int.dvd_add h10_mul.2 haux; simpa [x10, sub_add_sub_cancel] using this
  have h20_mul := hcong_mul x10 x10 r10 r10 h10a h10b h10a h10b
  have h20a : R40 u ∣ ((ePow20 p1).1 - r20.1) := by
    have haux : R40 u ∣ ((eMul r10 r10).1 - r20.1) :=
      ⟨-1162261467 * u ^ 20 + 2324522934 * u ^ 10, by unfold eMul r10 r20 R40; ring⟩
    have heq : ePow20 p1 = eMul x10 x10 := rfl
    rw [heq]; have := Int.dvd_add h20_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have h20b : R40 u ∣ ((ePow20 p1).2 - r20.2) := by
    have haux : R40 u ∣ ((eMul r10 r10).2 - r20.2) := ⟨2324522934, by unfold eMul r10 r20 R40; ring⟩
    have heq : ePow20 p1 = eMul x10 x10 := rfl
    rw [heq]; have := Int.dvd_add h20_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r120 u ∣ eNorm ((ePow20 p1).1 - 3486784401, (ePow20 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow20 p1).1 - 3486784401, (ePow20 p1).2) (r20.1 - 3486784401, r20.2) (by simpa using h20a) h20b ?_
    exact ⟨4052555153018976267, by unfold eNorm r20 R40; ring⟩
  have hg2_mw : r120 u ∣ eNorm ((ePow20 p1).1, (ePow20 p1).2 + 3486784401) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow20 p1).1, (ePow20 p1).2 + 3486784401) (r20.1, r20.2 + 3486784401) h20a (by simpa using h20b) ?_
    exact ⟨4052555153018976267, by unfold eNorm r20 R40; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi60, hphi120⟩, hg2_1, hg2_mw⟩

end B77H_2

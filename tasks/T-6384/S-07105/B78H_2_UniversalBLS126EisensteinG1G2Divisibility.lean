import Mathlib.Tactic.Ring

namespace B78H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r126 (u : ℤ) : ℤ :=
  u ^ 36 + u ^ 33 - u ^ 27 - u ^ 24 + u ^ 18 - u ^ 12 - u ^ 9 + u ^ 3 + 1

def R42 (u : ℤ) : ℤ :=
  u ^ 42 - u ^ 21 + 1

def p3_126 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R42 u + 3 * u

def pi3_126 (u : ℤ) : ℤ × ℤ :=
  (u ^ 22 - u ^ 21 + u + 2, 2 * u ^ 22 - 2 * u ^ 21 - u + 1)

def ePow21 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x5 := eMul x4 x
  let x10 := eMul x5 x5
  let x20 := eMul x10 x10
  eMul x20 x

/-- Universal `BLS126` (`k = 126, j = 0, D = 3`, `r_126(u) = Φ_126(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^21}` Sextic-Twist Divisibility Theorem. -/
theorem universal_bls126_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_126 u) = 3 * p3_126 u ∧
    2 * (pi3_126 u).1 - (pi3_126 u).2 = 3 * (u + 1) ∧
    p3_126 u - 3 * u = (u - 1) ^ 2 * (u ^ 6 - u ^ 3 + 1) * r126 u ∧
    (r126 u ∣ (u ^ 63 + 1) ∧ r126 u ∣ (u ^ 126 - 1)) ∧
    r126 u ∣ eNorm ((ePow21 (pi3_126 u)).1 - 10460353203, (ePow21 (pi3_126 u)).2) ∧
    r126 u ∣ eNorm ((ePow21 (pi3_126 u)).1, (ePow21 (pi3_126 u)).2 + 10460353203) := by
  have hR42_eq : R42 u = (u ^ 6 - u ^ 3 + 1) * r126 u := by unfold R42 r126; ring
  have hdivR : r126 u ∣ R42 u := ⟨u ^ 6 - u ^ 3 + 1, by rw [hR42_eq]; ring⟩
  have hnorm : eNorm (pi3_126 u) = 3 * p3_126 u := by unfold eNorm pi3_126 p3_126 R42; ring
  have htr : 2 * (pi3_126 u).1 - (pi3_126 u).2 = 3 * (u + 1) := by unfold pi3_126; ring
  have hg1 : p3_126 u - 3 * u = (u - 1) ^ 2 * (u ^ 6 - u ^ 3 + 1) * r126 u := by
    unfold p3_126; rw [hR42_eq]; ring
  have hphi63 : r126 u ∣ (u ^ 63 + 1) := dvd_trans hdivR ⟨u ^ 21 + 1, by unfold R42; ring⟩
  have hphi126 : r126 u ∣ (u ^ 126 - 1) := dvd_trans hphi63 ⟨u ^ 63 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R42 u ∣ (x.1 - x'.1) → R42 u ∣ (x.2 - x'.2) →
      R42 u ∣ (y.1 - y'.1) → R42 u ∣ (y.2 - y'.2) →
      R42 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R42 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R42 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R42 u * k1 := by rw [h1]
    have hb : b = b' + R42 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R42 u * k2 := by rw [h2]
    have hc : c = c' + R42 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R42 u * k3 := by rw [h3]
    have hd : d = d' + R42 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R42 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R42 u * k1 * k3 - (b' * k4 + k2 * d' + R42 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R42 u * k1 * k4 + (b' * k3 + k2 * c' + R42 u * k2 * k3) -
             (b' * k4 + k2 * d' + R42 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R42 u ∣ (x.1 - x'.1) → R42 u ∣ (x.2 - x'.2) → R42 u ∣ eNorm x' → R42 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R42 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R42 u * k1 := by rw [h1]
    have hb : b = b' + R42 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R42 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R42 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R42 u * k1) ^ 2 - (a' + R42 u * k1) * (b' + R42 u * k2) + (b' + R42 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R42 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R42 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R42 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R42 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_126 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x5 := eMul x4 p1
  set x10 := eMul x5 x5
  set x20 := eMul x10 x10
  set r2 : ℤ × ℤ := (3 * u ^ 23 - 3 * u ^ 21 + 3 * u ^ 2 + 6, 6 * u ^ 23 - 6 * u ^ 21 - 3 * u ^ 2 + 3)
  set r4 : ℤ × ℤ := (27 * u ^ 25 - 27 * u ^ 21 + 27 * u ^ 4 + 54, 54 * u ^ 25 - 54 * u ^ 21 - 27 * u ^ 4 + 27)
  set r5 : ℤ × ℤ := (81 * u ^ 26 - 81 * u ^ 21 + 81 * u ^ 5 + 162, 162 * u ^ 26 - 162 * u ^ 21 - 81 * u ^ 5 + 81)
  set r10 : ℤ × ℤ := (19683 * u ^ 31 - 19683 * u ^ 21 + 19683 * u ^ 10 + 39366,
                      39366 * u ^ 31 - 39366 * u ^ 21 - 19683 * u ^ 10 + 19683)
  set r20 : ℤ × ℤ := (1162261467 * u ^ 41 - 1162261467 * u ^ 21 + 1162261467 * u ^ 20 + 2324522934,
                      2324522934 * u ^ 41 - 2324522934 * u ^ 21 - 1162261467 * u ^ 20 + 1162261467)
  set r21 : ℤ × ℤ := (3486784401 * u ^ 21 + 3486784401, -3486784401 * u ^ 21 - 3486784401)
  have h2a : R42 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_126 r2 R42; ring⟩
  have h2b : R42 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_126 r2 R42; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R42 u ∣ (x4.1 - r4.1) := by
    have haux : R42 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold eMul r2 r4 R42; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R42 u ∣ (x4.2 - r4.2) := by
    have haux : R42 u ∣ ((eMul r2 r2).2 - r4.2) := ⟨0, by unfold eMul r2 r4 R42; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h5_mul := hcong_mul x4 p1 r4 p1 h4a h4b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h5a : R42 u ∣ (x5.1 - r5.1) := by
    have haux : R42 u ∣ ((eMul r4 p1).1 - r5.1) :=
      ⟨-81 * u ^ 5 + 81 * u ^ 4 + 81 * u - 81, by unfold eMul r4 p1 pi3_126 r5 R42; ring⟩
    have := Int.dvd_add h5_mul.1 haux; simpa [x5, sub_add_sub_cancel] using this
  have h5b : R42 u ∣ (x5.2 - r5.2) := by
    have haux : R42 u ∣ ((eMul r4 p1).2 - r5.2) := ⟨0, by unfold eMul r4 p1 pi3_126 r5 R42; ring⟩
    have := Int.dvd_add h5_mul.2 haux; simpa [x5, sub_add_sub_cancel] using this
  have h10_mul := hcong_mul x5 x5 r5 r5 h5a h5b h5a h5b
  have h10a : R42 u ∣ (x10.1 - r10.1) := by
    have haux : R42 u ∣ ((eMul r5 r5).1 - r10.1) :=
      ⟨-19683 * u ^ 10 + 39366 * u ^ 5 - 19683, by unfold eMul r5 r10 R42; ring⟩
    have := Int.dvd_add h10_mul.1 haux; simpa [x10, sub_add_sub_cancel] using this
  have h10b : R42 u ∣ (x10.2 - r10.2) := by
    have haux : R42 u ∣ ((eMul r5 r5).2 - r10.2) := ⟨0, by unfold eMul r5 r10 R42; ring⟩
    have := Int.dvd_add h10_mul.2 haux; simpa [x10, sub_add_sub_cancel] using this
  have h20_mul := hcong_mul x10 x10 r10 r10 h10a h10b h10a h10b
  have h20a : R42 u ∣ (x20.1 - r20.1) := by
    have haux : R42 u ∣ ((eMul r10 r10).1 - r20.1) :=
      ⟨-1162261467 * u ^ 20 + 2324522934 * u ^ 10 - 1162261467, by unfold eMul r10 r20 R42; ring⟩
    have := Int.dvd_add h20_mul.1 haux; simpa [x20, sub_add_sub_cancel] using this
  have h20b : R42 u ∣ (x20.2 - r20.2) := by
    have haux : R42 u ∣ ((eMul r10 r10).2 - r20.2) := ⟨0, by unfold eMul r10 r20 R42; ring⟩
    have := Int.dvd_add h20_mul.2 haux; simpa [x20, sub_add_sub_cancel] using this
  have h21_mul := hcong_mul x20 p1 r20 p1 h20a h20b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h21a : R42 u ∣ ((ePow21 p1).1 - r21.1) := by
    have haux : R42 u ∣ ((eMul r20 p1).1 - r21.1) :=
      ⟨-3486784401 * u ^ 21 + 3486784401 * u ^ 20 + 3486784401 * u,
       by unfold eMul r20 p1 pi3_126 r21 R42; ring⟩
    have heq : ePow21 p1 = eMul x20 p1 := rfl
    rw [heq]; have := Int.dvd_add h21_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have h21b : R42 u ∣ ((ePow21 p1).2 - r21.2) := by
    have haux : R42 u ∣ ((eMul r20 p1).2 - r21.2) :=
      ⟨6973568802, by unfold eMul r20 p1 pi3_126 r21 R42; ring⟩
    have heq : ePow21 p1 = eMul x20 p1 := rfl
    rw [heq]; have := Int.dvd_add h21_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r126 u ∣ eNorm ((ePow21 p1).1 - 10460353203, (ePow21 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow21 p1).1 - 10460353203, (ePow21 p1).2) (r21.1 - 10460353203, r21.2) (by simpa using h21a) h21b ?_
    exact ⟨36472996377170786403, by unfold eNorm r21 R42; ring⟩
  have hg2_mw : r126 u ∣ eNorm ((ePow21 p1).1, (ePow21 p1).2 + 10460353203) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow21 p1).1, (ePow21 p1).2 + 10460353203) (r21.1, r21.2 + 10460353203) h21a (by simpa using h21b) ?_
    exact ⟨36472996377170786403, by unfold eNorm r21 R42; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi63, hphi126⟩, hg2_1, hg2_mw⟩

end B78H_2

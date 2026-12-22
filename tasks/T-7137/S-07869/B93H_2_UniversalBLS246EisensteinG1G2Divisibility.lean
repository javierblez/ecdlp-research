import Mathlib.Tactic.Ring

namespace B93H_2

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def r246 (u : ℤ) : ℤ :=
  u ^ 80 + u ^ 79 - u ^ 77 - u ^ 76 + u ^ 74 + u ^ 73 - u ^ 71 - u ^ 70 + u ^ 68 + u ^ 67 - u ^ 65 - u ^ 64 + u ^ 62 + u ^ 61 - u ^ 59 - u ^ 58 + u ^ 56 + u ^ 55 - u ^ 53 - u ^ 52 + u ^ 50 + u ^ 49 - u ^ 47 - u ^ 46 + u ^ 44 + u ^ 43 - u ^ 41 - u ^ 40 - u ^ 39 + u ^ 37 + u ^ 36 - u ^ 34 - u ^ 33 + u ^ 31 + u ^ 30 - u ^ 28 - u ^ 27 + u ^ 25 + u ^ 24 - u ^ 22 - u ^ 21 + u ^ 19 + u ^ 18 - u ^ 16 - u ^ 15 + u ^ 13 + u ^ 12 - u ^ 10 - u ^ 9 + u ^ 7 + u ^ 6 - u ^ 4 - u ^ 3 + u + 1

def R82 (u : ℤ) : ℤ :=
  u ^ 82 - u ^ 41 + 1

def p3_246 (u : ℤ) : ℤ :=
  (u - 1) ^ 2 * R82 u + 3 * u

def pi3_246 (u : ℤ) : ℤ × ℤ :=
  (-u ^ 42 + u ^ 41 + 2 * u + 1, -2 * u ^ 42 + 2 * u ^ 41 + u - 1)

def ePow41 (x : ℤ × ℤ) : ℤ × ℤ :=
  let x2 := eMul x x
  let x4 := eMul x2 x2
  let x5 := eMul x4 x
  let x10 := eMul x5 x5
  let x20 := eMul x10 x10
  let x40 := eMul x20 x20
  eMul x40 x

/-- Universal `BLS246` (`k = 246, j = 0, D = 3`, `r_246(u) = Φ_246(u)`) Exact Eisenstein `G_1`/`G_2` &
    `F_{p^41}` Sextic Twist Divisibility Theorem. -/
theorem universal_bls246_eisenstein_g1_g2_divisibility (u : ℤ) :
    eNorm (pi3_246 u) = 3 * p3_246 u ∧
    2 * (pi3_246 u).1 - (pi3_246 u).2 = 3 * (u + 1) ∧
    p3_246 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r246 u ∧
    (r246 u ∣ (u ^ 123 + 1) ∧ r246 u ∣ (u ^ 246 - 1)) ∧
    r246 u ∣ eNorm ((ePow41 (pi3_246 u)).1 - 36472996377170786403, (ePow41 (pi3_246 u)).2) ∧
    r246 u ∣ eNorm ((ePow41 (pi3_246 u)).1 - 36472996377170786403, (ePow41 (pi3_246 u)).2 - 36472996377170786403) := by
  have hR_eq : R82 u = (u ^ 2 - u + 1) * r246 u := by unfold R82 r246; ring
  have hdivR : r246 u ∣ R82 u := ⟨u ^ 2 - u + 1, by rw [hR_eq]; ring⟩
  have hnorm : eNorm (pi3_246 u) = 3 * p3_246 u := by unfold eNorm pi3_246 p3_246 R82; ring
  have htr : 2 * (pi3_246 u).1 - (pi3_246 u).2 = 3 * (u + 1) := by unfold pi3_246; ring
  have hg1 : p3_246 u - 3 * u = (u - 1) ^ 2 * (u ^ 2 - u + 1) * r246 u := by
    unfold p3_246; rw [hR_eq]; ring
  have hphi_mid : r246 u ∣ (u ^ 123 + 1) := dvd_trans hdivR ⟨u ^ 41 + 1, by unfold R82; ring⟩
  have hphi_k : r246 u ∣ (u ^ 246 - 1) := dvd_trans hphi_mid ⟨u ^ 123 - 1, by ring⟩
  have hcong_mul : ∀ (x y x' y' : ℤ × ℤ),
      R82 u ∣ (x.1 - x'.1) → R82 u ∣ (x.2 - x'.2) →
      R82 u ∣ (y.1 - y'.1) → R82 u ∣ (y.2 - y'.2) →
      R82 u ∣ ((eMul x y).1 - (eMul x' y').1) ∧ R82 u ∣ ((eMul x y).2 - (eMul x' y').2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨a', b'⟩ ⟨c', d'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨k3, h3⟩ ⟨k4, h4⟩
    dsimp only at h1 h2 h3 h4
    have ha : a = a' + R82 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R82 u * k1 := by rw [h1]
    have hb : b = b' + R82 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R82 u * k2 := by rw [h2]
    have hc : c = c' + R82 u * k3 := by calc c = c' + (c - c') := by ring
      _ = c' + R82 u * k3 := by rw [h3]
    have hd : d = d' + R82 u * k4 := by calc d = d' + (d - d') := by ring
      _ = d' + R82 u * k4 := by rw [h4]
    unfold eMul; dsimp only
    rw [ha, hb, hc, hd]
    constructor
    · exact ⟨a' * k3 + k1 * c' + R82 u * k1 * k3 - (b' * k4 + k2 * d' + R82 u * k2 * k4), by ring⟩
    · exact ⟨a' * k4 + k1 * d' + R82 u * k1 * k4 + (b' * k3 + k2 * c' + R82 u * k2 * k3) -
             (b' * k4 + k2 * d' + R82 u * k2 * k4), by ring⟩
  have hcong_norm : ∀ (x x' : ℤ × ℤ),
      R82 u ∣ (x.1 - x'.1) → R82 u ∣ (x.2 - x'.2) → R82 u ∣ eNorm x' → R82 u ∣ eNorm x := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k1, h1⟩ ⟨k2, h2⟩ ⟨kn, hn⟩
    dsimp only at h1 h2
    have ha : a = a' + R82 u * k1 := by calc a = a' + (a - a') := by ring
      _ = a' + R82 u * k1 := by rw [h1]
    have hb : b = b' + R82 u * k2 := by calc b = b' + (b - b') := by ring
      _ = b' + R82 u * k2 := by rw [h2]
    unfold eNorm at hn ⊢; dsimp only at hn ⊢
    rw [ha, hb]
    refine ⟨kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R82 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2), ?_⟩
    calc (a' + R82 u * k1) ^ 2 - (a' + R82 u * k1) * (b' + R82 u * k2) + (b' + R82 u * k2) ^ 2
        = (a' ^ 2 - a' * b' + b' ^ 2) +
          R82 u * ((2 * a' - b') * k1 + (2 * b' - a') * k2 + R82 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by ring
      _ = R82 u * (kn + (2 * a' - b') * k1 + (2 * b' - a') * k2 + R82 u * (k1 ^ 2 - k1 * k2 + k2 ^ 2)) := by
            rw [hn]; ring
  set p1 := pi3_246 u
  set x2 := eMul p1 p1
  set x4 := eMul x2 x2
  set x5 := eMul x4 p1
  set x10 := eMul x5 x5
  set x20 := eMul x10 x10
  set x40 := eMul x20 x20
  set r2 : ℤ × ℤ := (-3 * u ^ 43 + 3 * u ^ 41 + 6 * u ^ 2 + 3, -6 * u ^ 43 + 6 * u ^ 41 + 3 * u ^ 2 - 3)
  set r4 : ℤ × ℤ := (-27 * u ^ 45 + 27 * u ^ 41 + 54 * u ^ 4 + 27, -54 * u ^ 45 + 54 * u ^ 41 + 27 * u ^ 4 - 27)
  set r5 : ℤ × ℤ := (-81 * u ^ 46 + 81 * u ^ 41 + 162 * u ^ 5 + 81, -162 * u ^ 46 + 162 * u ^ 41 + 81 * u ^ 5 - 81)
  set r10 : ℤ × ℤ := (-19683 * u ^ 51 + 19683 * u ^ 41 + 39366 * u ^ 10 + 19683, -39366 * u ^ 51 + 39366 * u ^ 41 + 19683 * u ^ 10 - 19683)
  set r20 : ℤ × ℤ := (-1162261467 * u ^ 61 + 1162261467 * u ^ 41 + 2324522934 * u ^ 20 + 1162261467, -2324522934 * u ^ 61 + 2324522934 * u ^ 41 + 1162261467 * u ^ 20 - 1162261467)
  set r40 : ℤ × ℤ := (-4052555153018976267 * u ^ 81 + 4052555153018976267 * u ^ 41 + 8105110306037952534 * u ^ 40 + 4052555153018976267, -8105110306037952534 * u ^ 81 + 8105110306037952534 * u ^ 41 + 4052555153018976267 * u ^ 40 - 4052555153018976267)
  set r41 : ℤ × ℤ := (24315330918113857602 * u ^ 41 + 24315330918113857602, 12157665459056928801 * u ^ 41 + 12157665459056928801)
  have h2a : R82 u ∣ (x2.1 - r2.1) :=
    ⟨-3 * u ^ 2 + 6 * u - 3, by unfold x2 eMul p1 pi3_246 r2 R82; ring⟩
  have h2b : R82 u ∣ (x2.2 - r2.2) :=
    ⟨0, by unfold x2 eMul p1 pi3_246 r2 R82; ring⟩
  have h4_mul := hcong_mul x2 x2 r2 r2 h2a h2b h2a h2b
  have h4a : R82 u ∣ (x4.1 - r4.1) := by
    have haux : R82 u ∣ ((eMul r2 r2).1 - r4.1) :=
      ⟨-27 * u ^ 4 + 54 * u ^ 2 - 27, by unfold R82 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.1 haux; simpa [x4, sub_add_sub_cancel] using this
  have h4b : R82 u ∣ (x4.2 - r4.2) := by
    have haux : R82 u ∣ ((eMul r2 r2).2 - r4.2) :=
      ⟨0, by unfold R82 eMul r2 r4; ring⟩
    have := Int.dvd_add h4_mul.2 haux; simpa [x4, sub_add_sub_cancel] using this
  have h5_mul := hcong_mul x4 p1 r4 p1 h4a h4b ⟨0, by ring⟩ ⟨0, by ring⟩
  have h5a : R82 u ∣ (x5.1 - r5.1) := by
    have haux : R82 u ∣ ((eMul r4 p1).1 - r5.1) :=
      ⟨-81 * u ^ 5 + 81 * u ^ 4 + 81 * u - 81, by unfold eMul p1 pi3_246 R82 r4 r5; ring⟩
    have := Int.dvd_add h5_mul.1 haux; simpa [x5, sub_add_sub_cancel] using this
  have h5b : R82 u ∣ (x5.2 - r5.2) := by
    have haux : R82 u ∣ ((eMul r4 p1).2 - r5.2) :=
      ⟨0, by unfold eMul p1 pi3_246 R82 r4 r5; ring⟩
    have := Int.dvd_add h5_mul.2 haux; simpa [x5, sub_add_sub_cancel] using this
  have h10_mul := hcong_mul x5 x5 r5 r5 h5a h5b h5a h5b
  have h10a : R82 u ∣ (x10.1 - r10.1) := by
    have haux : R82 u ∣ ((eMul r5 r5).1 - r10.1) :=
      ⟨-19683 * u ^ 10 + 39366 * u ^ 5 - 19683, by unfold R82 eMul r10 r5; ring⟩
    have := Int.dvd_add h10_mul.1 haux; simpa [x10, sub_add_sub_cancel] using this
  have h10b : R82 u ∣ (x10.2 - r10.2) := by
    have haux : R82 u ∣ ((eMul r5 r5).2 - r10.2) :=
      ⟨0, by unfold R82 eMul r10 r5; ring⟩
    have := Int.dvd_add h10_mul.2 haux; simpa [x10, sub_add_sub_cancel] using this
  have h20_mul := hcong_mul x10 x10 r10 r10 h10a h10b h10a h10b
  have h20a : R82 u ∣ (x20.1 - r20.1) := by
    have haux : R82 u ∣ ((eMul r10 r10).1 - r20.1) :=
      ⟨-1162261467 * u ^ 20 + 2324522934 * u ^ 10 - 1162261467, by unfold R82 eMul r10 r20; ring⟩
    have := Int.dvd_add h20_mul.1 haux; simpa [x20, sub_add_sub_cancel] using this
  have h20b : R82 u ∣ (x20.2 - r20.2) := by
    have haux : R82 u ∣ ((eMul r10 r10).2 - r20.2) :=
      ⟨0, by unfold R82 eMul r10 r20; ring⟩
    have := Int.dvd_add h20_mul.2 haux; simpa [x20, sub_add_sub_cancel] using this
  have h40_mul := hcong_mul x20 x20 r20 r20 h20a h20b h20a h20b
  have h40a : R82 u ∣ (x40.1 - r40.1) := by
    have haux : R82 u ∣ ((eMul r20 r20).1 - r40.1) :=
      ⟨-4052555153018976267 * u ^ 40 + 8105110306037952534 * u ^ 20 - 4052555153018976267, by unfold R82 eMul r20 r40; ring⟩
    have := Int.dvd_add h40_mul.1 haux; simpa [x40, sub_add_sub_cancel] using this
  have h40b : R82 u ∣ (x40.2 - r40.2) := by
    have haux : R82 u ∣ ((eMul r20 r20).2 - r40.2) :=
      ⟨0, by unfold R82 eMul r20 r40; ring⟩
    have := Int.dvd_add h40_mul.2 haux; simpa [x40, sub_add_sub_cancel] using this
  have h41_mul := hcong_mul x40 p1 r40 p1 h40a h40b ⟨0, by ring⟩ ⟨0, by ring⟩
  have hma : R82 u ∣ ((ePow41 p1).1 - r41.1) := by
    have haux : R82 u ∣ ((eMul r40 p1).1 - r41.1) :=
      ⟨-12157665459056928801 * u ^ 41 + 12157665459056928801 * u ^ 40 + 12157665459056928801 * u - 24315330918113857602, by unfold eMul p1 pi3_246 R82 r40 r41; ring⟩
    have heq : ePow41 p1 = eMul x40 p1 := rfl
    rw [heq]; have := Int.dvd_add h41_mul.1 haux; simpa [sub_add_sub_cancel] using this
  have hmb : R82 u ∣ ((ePow41 p1).2 - r41.2) := by
    have haux : R82 u ∣ ((eMul r40 p1).2 - r41.2) :=
      ⟨-24315330918113857602, by unfold eMul p1 pi3_246 R82 r40 r41; ring⟩
    have heq : ePow41 p1 = eMul x40 p1 := rfl
    rw [heq]; have := Int.dvd_add h41_mul.2 haux; simpa [sub_add_sub_cancel] using this
  have hg2_1 : r246 u ∣ eNorm ((ePow41 p1).1 - 36472996377170786403, (ePow41 p1).2) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow41 p1).1 - 36472996377170786403, (ePow41 p1).2) (r41.1 - 36472996377170786403, r41.2) (by simpa using hma) hmb ?_
    exact ⟨443426488243037769948249630619149892803, by unfold eNorm r41 R82; ring⟩
  have hg2_2 : r246 u ∣ eNorm ((ePow41 (p1)).1 - 36472996377170786403, (ePow41 (p1)).2 - 36472996377170786403) := by
    apply dvd_trans hdivR
    refine hcong_norm ((ePow41 (p1)).1 - 36472996377170786403, (ePow41 (p1)).2 - 36472996377170786403) (r41.1 - 36472996377170786403, r41.2 - 36472996377170786403) (by simpa using hma) (by simpa using hmb) ?_
    exact ⟨443426488243037769948249630619149892803, by unfold eNorm r41 R82; ring⟩
  exact ⟨hnorm, htr, hg1, ⟨hphi_mid, hphi_k⟩, hg2_1, hg2_2⟩

end B93H_2

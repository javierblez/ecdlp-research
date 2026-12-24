import Mathlib

namespace ECDLP.R898J0

/-- Eisenstein norm `x^2 - x y + y^2`. -/
def eNorm (x y : ℤ) : ℤ := x ^ 2 - x * y + y ^ 2

/-- Multiplication in `Z[omega]`, `omega^2 + omega + 1 = 0`. -/
def eMul (a b c d : ℤ) : ℤ × ℤ :=
  (a * c - b * d, a * d + b * c - b * d)

/-- Positive-definite quadratic form in the acute lattice basis. -/
def q2 (x y : ℝ) : ℝ := x ^ 2 + x * y + y ^ 2

lemma q2_neg (x y : ℝ) : q2 (-x) (-y) = q2 x y := by
  unfold q2
  ring

/-- Covering lemma for the unit equilateral triangle with vertices
`(0,0)`, `(1,0)`, `(0,1)`. -/
lemma triangle_cover (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y ≤ 1) :
    q2 X Y ≤ 1 / 3 ∨ q2 (X - 1) Y ≤ 1 / 3 ∨ q2 X (Y - 1) ≤ 1 / 3 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3⟩
  unfold q2 at h1 h2 h3
  nlinarith [hX, hY, hXY, h1, h2, h3, mul_nonneg hX hY,
    mul_nonneg (by linarith : 0 ≤ X + Y) (by linarith : 0 ≤ 1 - X - Y),
    sq_nonneg (X - 1 / 2), sq_nonneg (Y - 1 / 2), sq_nonneg (X - Y)]

/-- Lattice rounding: every real plane point is within quadratic distance
`≤ 1/3` of a point of the triangular lattice `Z + Z*zeta`. -/
lemma real_cover (x y : ℝ) :
    ∃ m n : ℤ, q2 (x - m) (y - n) ≤ 1 / 3 := by
  let F := Int.fract x
  let G := Int.fract y
  have hF0 : 0 ≤ F := Int.fract_nonneg x
  have hG0 : 0 ≤ G := Int.fract_nonneg y
  have hF1 : F < 1 := Int.fract_lt_one x
  have hG1 : G < 1 := Int.fract_lt_one y
  have hx0 : x - (Int.floor x : ℝ) = F := Int.self_sub_floor x
  have hy0 : y - (Int.floor y : ℝ) = G := Int.self_sub_floor y
  have hx1 : x - ((Int.floor x + 1 : ℤ) : ℝ) = F - 1 := by
    have h : x - ((Int.floor x + 1 : ℤ) : ℝ) = (x - (Int.floor x : ℝ)) - 1 := by
      push_cast
      ring
    rw [h, hx0]
  have hy1 : y - ((Int.floor y + 1 : ℤ) : ℝ) = G - 1 := by
    have h : y - ((Int.floor y + 1 : ℤ) : ℝ) = (y - (Int.floor y : ℝ)) - 1 := by
      push_cast
      ring
    rw [h, hy0]
  by_cases hsum : F + G ≤ 1
  · rcases triangle_cover F G hF0 hG0 hsum with h | h | h
    · refine ⟨Int.floor x, Int.floor y, ?_⟩
      rw [hx0, hy0]
      exact h
    · refine ⟨Int.floor x + 1, Int.floor y, ?_⟩
      rw [hx1, hy0]
      exact h
    · refine ⟨Int.floor x, Int.floor y + 1, ?_⟩
      rw [hx0, hy1]
      exact h
  · push Not at hsum
    let F' := 1 - F
    let G' := 1 - G
    have hF'0 : 0 ≤ F' := by dsimp [F']; linarith
    have hG'0 : 0 ≤ G' := by dsimp [G']; linarith
    have hF'G' : F' + G' ≤ 1 := by dsimp [F', G']; linarith
    rcases triangle_cover F' G' hF'0 hG'0 hF'G' with h | h | h
    · refine ⟨Int.floor x + 1, Int.floor y + 1, ?_⟩
      rw [hx1, hy1]
      have hh : q2 (F - 1) (G - 1) = q2 F' G' := by
        dsimp [F', G']
        rw [show (1 - F : ℝ) = -(F - 1) by ring,
          show (1 - G : ℝ) = -(G - 1) by ring]
        exact (q2_neg (F - 1) (G - 1)).symm
      rw [hh]
      exact h
    · refine ⟨Int.floor x, Int.floor y + 1, ?_⟩
      rw [hx0, hy1]
      have hh : q2 F (G - 1) = q2 (F' - 1) G' := by
        dsimp [F', G']
        have hneg := q2_neg F (G - 1)
        have h1 : (-F : ℝ) = F' - 1 := by dsimp [F']; ring
        have h2 : (-(G - 1) : ℝ) = G' := by dsimp [G']; ring
        rw [← hneg, h1, h2]
      rw [hh]
      exact h
    · refine ⟨Int.floor x + 1, Int.floor y, ?_⟩
      rw [hx1, hy0]
      have hh : q2 (F - 1) G = q2 F' (G' - 1) := by
        dsimp [F', G']
        have hneg := q2_neg (F - 1) G
        have h1 : (-(F - 1) : ℝ) = F' := by dsimp [F']; ring
        have h2 : (-G : ℝ) = G' - 1 := by dsimp [G']; ring
        rw [← hneg, h1, h2]
      rw [hh]
      exact h

/-- Sharp hexagonal Voronoi 1/3 division in `Z[omega]` (ECDLP.R898J0.H1). -/
theorem sharp_voronoi_division (a b c d : ℤ) (hN : 0 < eNorm c d) :
    ∃ q1 q2 : ℤ,
      3 * eNorm (a - (eMul q1 q2 c d).1) (b - (eMul q1 q2 c d).2) ≤ eNorm c d := by
  let Nr : ℝ := (eNorm c d : ℝ)
  have hNrpos : 0 < Nr := by
    dsimp [Nr]
    exact_mod_cast hN
  have hNrne : Nr ≠ 0 := ne_of_gt hNrpos
  have hNrval : Nr = (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 := by
    dsimp [Nr]
    unfold eNorm
    push_cast
    ring
  let x : ℝ := ((c : ℝ) * (a : ℝ) - (c : ℝ) * (b : ℝ) + (d : ℝ) * (b : ℝ)) / Nr
  let y : ℝ := ((c : ℝ) * (b : ℝ) - (d : ℝ) * (a : ℝ)) / Nr
  obtain ⟨m, n, hmn⟩ := real_cover x y
  refine ⟨m + n, n, ?_⟩
  let a' : ℤ := a - (eMul (m + n) n c d).1
  let b' : ℤ := b - (eMul (m + n) n c d).2
  have hres : (eNorm a' b' : ℝ) = Nr * q2 (x - m) (y - n) := by
    dsimp [a', b']
    unfold eNorm eMul q2 x y
    push_cast
    field_simp [hNrne]
    rw [hNrval]
    ring
  have hreal : ((3 * eNorm a' b' : ℤ) : ℝ) ≤ (eNorm c d : ℝ) := by
    have hNq_le : Nr * q2 (x - m) (y - n) ≤ Nr * (1 / 3) :=
      mul_le_mul_of_nonneg_left hmn (le_of_lt hNrpos)
    have hthree : 3 * (Nr * q2 (x - m) (y - n)) ≤ 3 * (Nr * (1 / 3)) :=
      mul_le_mul_of_nonneg_left hNq_le (by norm_num)
    calc
      ((3 * eNorm a' b' : ℤ) : ℝ) = 3 * (eNorm a' b' : ℝ) := by push_cast; ring
      _ = 3 * (Nr * q2 (x - m) (y - n)) := by rw [hres]
      _ ≤ 3 * (Nr * (1 / 3)) := hthree
      _ = Nr := by field_simp
      _ = (eNorm c d : ℝ) := rfl
  have hint : (3 * eNorm a' b' : ℤ) ≤ eNorm c d := by
    exact_mod_cast hreal
  exact hint

end ECDLP.R898J0

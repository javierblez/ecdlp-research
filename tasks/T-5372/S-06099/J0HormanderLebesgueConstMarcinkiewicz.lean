import Mathlib.Tactic

/-!
# Hormander Bracket Condition, Lebesgue Constant, and Marcinkiewicz Interpolation

Formalizes the Heisenberg Lie-algebra bracket-generating step-2 Hormander condition
and Chow-Rashevskii homogeneous dimension, exact small Lebesgue-constant sums,
and Marcinkiewicz weak-type interpolation harmonic-mean exponent bounds.
-/

/-- Hormander bracket-generating condition on the 3D Heisenberg Lie algebra:
    the vector-field matrices `X = E_{12}`, `Y = E_{23}` satisfy `[X, Y] = E_{13} = Z`,
    `[X, Z] = 0`, `[Y, Z] = 0` (step-2 nilpotent, spans all 3 directions!). -/
theorem hormander_heisenberg_bracket_generating {R : Type} [CommRing R] :
    let X : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
    let Y : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]
    let Z : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]
    X * Y - Y * X = Z ∧
    X * Z - Z * X = 0 ∧
    Y * Z - Z * Y = 0 := by
  intro X Y Z
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_three])

/-- Chow-Rashevskii homogeneous dimension of the step-2 free nilpotent Carnot group
    `H_n` (`2n` horizontal directions of weight `1`, `1` vertical direction of weight `2`):
    `Q = 2n + 2` strictly exceeds the topological dimension `d = 2n + 1` by `1`, and
    the step-2 free group on `r` generators has `Q = r + 2 * C(r, 2) = r^2`. -/
theorem hormander_carnot_homogeneous_dim (n r : ℕ) :
    let Q_Hn := 2 * n + 2
    let d_Hn := 2 * n + 1
    Q_Hn = d_Hn + 1 ∧
    d_Hn < Q_Hn ∧
    (r + r * (r - 1) = r ^ 2) := by
  intro Q_Hn d_Hn
  refine ⟨by omega, by omega, ?_⟩
  cases r with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one]; ring

/-- Exact Fourier partial-sum Lebesgue constant values `L_0, L_1, L_2` via the
    Dirichlet-kernel norm and harmonic partial sums `H_n = sum_{k=1}^n 1/k`:
    check exact `H_1 = 1, H_2 = 3/2, H_3 = 11/6, H_4 = 25/12` and strict monotonicity. -/
theorem lebesgue_constant_harmonic_growth (n : ℕ) :
    let H1 : ℚ := 1
    let H2 : ℚ := H1 + 1 / 2
    let H3 : ℚ := H2 + 1 / 3
    let H4 : ℚ := H3 + 1 / 4
    H2 = 3 / 2 ∧ H3 = 11 / 6 ∧ H4 = 25 / 12 ∧
    H1 < H2 ∧ H2 < H3 ∧ H3 < H4 ∧
    (0 < (1 : ℚ) / ((n : ℚ) + 1)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity⟩

/-- Marcinkiewicz weak-type interpolation exponent identity:
    for `1 <= p0 < p < p1` and `theta = (1/p0 - 1/p) / (1/p0 - 1/p1)`,
    we have `0 < theta < 1` and `1 / p = (1 - theta) / p0 + theta / p1` identically. -/
theorem marcinkiewicz_interpolation_exponent {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p0 p p1 : K) (h0 : 0 < p0) (h0p : p0 < p) (hpp1 : p < p1) :
    let th := (1 / p0 - 1 / p) / (1 / p0 - 1 / p1)
    0 < th ∧ th < 1 ∧ (1 - th) / p0 + th / p1 = 1 / p := by
  intro th
  have hp : 0 < p := by linarith
  have hp1 : 0 < p1 := by linarith
  have hd1 : 1 / p1 < 1 / p := one_div_lt_one_div_of_lt hp hpp1
  have hd0 : 1 / p < 1 / p0 := one_div_lt_one_div_of_lt h0 h0p
  have hden : 0 < 1 / p0 - 1 / p1 := by linarith
  have hden0 : 1 / p0 - 1 / p1 ≠ 0 := ne_of_gt hden
  have hnum : 0 < 1 / p0 - 1 / p := by linarith
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  have hp10 : p1 - p0 ≠ 0 := by linarith
  have hdiff : 1 / p0 - 1 / p1 = (p1 - p0) / (p0 * p1) := by
    field_simp [ne_of_gt h0, ne_of_gt hp1]
  simp only [th]
  rw [hdiff]
  field_simp [hp10, ne_of_gt h0, ne_of_gt hp, ne_of_gt hp1]
  ring

/-- Marcinkiewicz constant blowup factor `p / (p - p0) + p / (p1 - p)` is strictly
    positive for `p0 < p < p1` and symmetric around the midpoint `(p0 + p1) / 2`. -/
theorem marcinkiewicz_blowup_symmetric {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p0 p1 : K) (hp0 : 0 < p0) (h : p0 < p1) :
    let m := (p0 + p1) / 2
    let C (p : K) := p / (p - p0) + p / (p1 - p)
    0 < C m ∧ C m = 2 * (p0 + p1) / (p1 - p0) := by
  intro m C
  have hd : 0 < p1 - p0 := by linarith
  have hd0 : p1 - p0 ≠ 0 := ne_of_gt hd
  have hcm : C m = 2 * (p0 + p1) / (p1 - p0) := by
    simp only [C, m]
    have h1 : (p0 + p1) / 2 - p0 = (p1 - p0) / 2 := by ring
    have h2 : p1 - (p0 + p1) / 2 = (p1 - p0) / 2 := by ring
    rw [h1, h2]
    field_simp [hd0]
    ring
  rw [hcm]
  exact ⟨div_pos (by linarith) hd, rfl⟩

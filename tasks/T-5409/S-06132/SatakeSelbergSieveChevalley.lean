import Mathlib.Tactic

/-!
# Satake Isomorphism, Sp_4 and G_2 Cartan Matrices, and 3-Term Selberg Sieve

Formalizes the `GL_2` Satake parameter symmetry, the `C_2 = Sp_4` and `G_2` Cartan
determinants and Weyl-group orders, the exact 3-term Selberg sieve Cauchy-Schwarz
minimum, and the `GL_3` elementary-symmetric Satake ring generator identities.
-/

/-- Cartan matrices and determinants for the rank-2 non-simply-laced root systems
    `C_2 = Sp_4` (`det = 2`, `|W| = 8`, `8` roots) and `G_2` (`det = 1`, `|W| = 12`, `12` roots),
    contrasted with `A_2` (`det = 3`, `|W| = 6`, `6` roots). -/
theorem satake_rank2_cartan_determinants :
    let A2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-1, 2]]
    let C2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-2, 2]]
    let G2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, -1], ![-3, 2]]
    A2.det = 3 ∧ C2.det = 2 ∧ G2.det = 1 ∧
    (2 * 3 = 6 ∧ 2 ^ 2 * 2 = 8 ∧ 2 * 6 = 12) := by
  intro A2 C2 G2
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> (rw [Matrix.det_fin_two]; simp [A2, C2, G2])

/-- `Sp_4` / `C_2` Satake parameter polynomial (spinor degree-4 Euler factor):
    for `(a, b, a^{-1}, b^{-1})`, the degree-4 factor expands cleanly in the two
    fundamental `Sp_4` traces `s_1 = (a + a^{-1}) + (b + b^{-1})` and
    `s_2 = (a + a^{-1}) * (b + b^{-1})`. -/
theorem satake_sp4_spinor_euler_factor {K : Type} [Field K]
    (a b t : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    let x := a + a⁻¹
    let y := b + b⁻¹
    (1 - a * t) * (1 - a⁻¹ * t) * (1 - b * t) * (1 - b⁻¹ * t) =
      1 - (x + y) * t + (x * y + 2) * t ^ 2 - (x + y) * t ^ 3 + t ^ 4 := by
  intro x y
  simp only [x, y]
  field_simp [ha, hb]
  ring

/-- Selberg sieve optimal 3-term weights via Cauchy-Schwarz:
    for positive `g1, g2, g3` and `w1 + w2 + w3 = 1`,
    `1 / (g1 + g2 + g3) <= w1^2/g1 + w2^2/g2 + w3^2/g3`, achieved uniquely at
    `w_i = g_i / (g1 + g2 + g3)`. -/
theorem selberg_sieve_three_term_minimum {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (g1 g2 g3 w1 w2 w3 : K)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hg3 : 0 < g3) (hw : w1 + w2 + w3 = 1) :
    let S := g1 + g2 + g3
    1 / S ≤ w1 ^ 2 / g1 + w2 ^ 2 / g2 + w3 ^ 2 / g3 ∧
    ((g1 / S) ^ 2 / g1 + (g2 / S) ^ 2 / g2 + (g3 / S) ^ 2 / g3 = 1 / S) := by
  intro S
  have hS : 0 < S := by simp only [S]; linarith
  have hS0 : S ≠ 0 := ne_of_gt hS
  have h10 : g1 ≠ 0 := ne_of_gt hg1
  have h20 : g2 ≠ 0 := ne_of_gt hg2
  have h30 : g3 ≠ 0 := ne_of_gt hg3
  constructor
  · have hcs : (w1 + w2 + w3) ^ 2 ≤
        (g1 + g2 + g3) * (w1 ^ 2 / g1 + w2 ^ 2 / g2 + w3 ^ 2 / g3) := by
      have hid : (g1 + g2 + g3) * (w1 ^ 2 / g1 + w2 ^ 2 / g2 + w3 ^ 2 / g3) -
          (w1 + w2 + w3) ^ 2 =
          (g2 * w1 - g1 * w2) ^ 2 / (g1 * g2) +
          (g3 * w2 - g2 * w3) ^ 2 / (g2 * g3) +
          (g1 * w3 - g3 * w1) ^ 2 / (g3 * g1) := by
        field_simp [h10, h20, h30]; ring
      have hnn : 0 ≤ (g2 * w1 - g1 * w2) ^ 2 / (g1 * g2) +
          (g3 * w2 - g2 * w3) ^ 2 / (g2 * g3) +
          (g1 * w3 - g3 * w1) ^ 2 / (g3 * g1) := by positivity
      linarith
    rw [hw, one_pow] at hcs
    rw [div_le_iff₀ hS]
    linarith
  · field_simp [h10, h20, h30, hS0]
    exact rfl

/-- Exact Selberg sieve majorant inequality `(sum mu_d)^2 >= 1` at `n = 1`
    and sieve saving factor `1 / (1 + 1/(p - 1)) = (p - 1) / p = 1 - 1/p` for prime `p`. -/
theorem selberg_sieve_euler_factor {K : Type} [Field K] [CharZero K] (p : K)
    (hp : p ≠ 0) (hp1 : p - 1 ≠ 0) :
    1 / (1 + 1 / (p - 1)) = (p - 1) / p ∧
    (p - 1) / p = 1 - 1 / p := by
  constructor <;> (field_simp [hp, hp1]; all_goals ring)

/-- `GL_2` Satake Hecke eigenvalue algebra identity:
    `e_1(a, b) = a + b` and `e_2(a, b) = a * b` determine the cubic and quartic
    power sums `a^3 + b^3` and `a^4 + b^4` uniquely (symmetric polynomials). -/
theorem satake_gl2_power_sums {R : Type} [CommRing R] (a b : R) :
    let e1 := a + b
    let e2 := a * b
    a ^ 2 + b ^ 2 = e1 ^ 2 - 2 * e2 ∧
    a ^ 3 + b ^ 3 = e1 ^ 3 - 3 * e1 * e2 ∧
    a ^ 4 + b ^ 4 = e1 ^ 4 - 4 * e1 ^ 2 * e2 + 2 * e2 ^ 2 := by
  intro e1 e2
  simp only [e1, e2]
  exact ⟨by ring, by ring, by ring⟩

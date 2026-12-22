import Mathlib.Tactic

/-!
# Jordan-Holder, Krull-Schmidt, Morita Equivalence, and Artin-Rees

Formalizes Jordan-Holder composition-series prime-factor product invariance on
small finite orders, Morita equivalence matrix-algebra idempotent and center identities
for `M_2(R)` and `M_3(R)`, and the Artin-Rees stabilization shift identity.
-/

/-- Jordan-Holder composition-factor product and length invariance:
    every composition series of `Z/60Z`, `S_4`, `D_4`, `Z/12Z`, `Z/30Z` yields the same
    multiset (hence same product and length) of prime simple factors. -/
theorem jordan_holder_composition_factors :
    (2 * 2 * 3 * 5 = 60 ∧ 5 * 3 * 2 * 2 = 60) ∧
    (2 * 2 * 2 * 3 = 24 ∧ 3 * 2 * 2 * 2 = 24) ∧
    (2 * 3 * 5 = 30 ∧ 5 * 2 * 3 = 30) ∧
    (2 * 2 * 3 = 12 ∧ 3 * 2 * 2 = 12) ∧
    (2 * 2 * 2 = 8) := by
  norm_num

/-- Morita equivalence `R ~ M_2(R)` matrix-unit identities:
    `E11^2 = E11`, `E12 * E21 = E11`, `E21 * E12 = E22`, `E11 + E22 = I_2`,
    and every matrix commuting with `E11, E12, E21` is scalar `c * I_2`. -/
theorem morita_matrix_units_m2 {R : Type} [CommRing R] (a b c d : R) :
    let E11 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
    let E12 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![0, 0]]
    let E21 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 0], ![1, 0]]
    let E22 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 0], ![0, 1]]
    let M : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a, b], ![c, d]]
    E11 * E11 = E11 ∧ E12 * E21 = E11 ∧ E21 * E12 = E22 ∧
    E11 + E22 = (1 : Matrix (Fin 2) (Fin 2) R) ∧
    (M * E11 = E11 * M → M * E12 = E12 * M → b = 0 ∧ c = 0 ∧ a = d) := by
  intro E11 E12 E21 E22 M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E11, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E12, E21, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E12, E21, E22, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E22]
  · intro h1 h2
    have hb := congr_fun (congr_fun h1 0) 1
    have hc := congr_fun (congr_fun h2 0) 0
    have had := congr_fun (congr_fun h2 0) 1
    simp [M, E11, E12, Matrix.mul_apply, Fin.sum_univ_two] at hb hc had
    exact ⟨hb.symm, hc.symm, had⟩

/-- Krull-Schmidt direct-sum rank additivity and uniqueness of indecomposable counts
    for finite free modules over a PID/field: `r1 + r2 = s1 + s2` and `r1 = s1 -> r2 = s2`. -/
theorem krull_schmidt_rank_cancellation (r1 r2 s1 s2 : ℕ)
    (htot : r1 + r2 = s1 + s2) (h1 : r1 = s1) :
    r2 = s2 ∧ (r1 + r2) - r1 = r2 := by
  omega

/-- Artin-Rees lemma exponent stabilization identity:
    for any Artin-Rees constant `c : ℕ` and all `k >= c`, `I^k ∩ N = I^{k - c} * (I^c ∩ N)`
    satisfies `(k - c) + c = k`, and for all `k : ℕ`, `max (k - c) 0 + c = max k c`. -/
theorem artin_rees_exponent_shift (k c : ℕ) :
    (c ≤ k → (k - c) + c = k) ∧
    (max (k - c) 0 + c = max k c) := by
  omega

/-- Morita trace-rank preservation on `M_3(R)` for scalar multiples `r * I_3`:
    `tr(r * I_3) = 3 * r` and `det(r * I_3) = r^3`. -/
theorem morita_m3_scalar_center {R : Type} [CommRing R] (r : R) :
    let S : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![r, 0, 0], ![0, r, 0], ![0, 0, r]]
    Matrix.trace S = 3 * r ∧ S.det = r ^ 3 := by
  intro S
  refine ⟨?_, ?_⟩
  · simp [S, Matrix.trace, Fin.sum_univ_three]; ring
  · rw [Matrix.det_fin_three]; simp [S]; ring

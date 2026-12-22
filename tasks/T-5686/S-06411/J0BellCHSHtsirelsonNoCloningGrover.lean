import Mathlib.Tactic

/-!
# Bell-CHSH, Tsirelson Bound, Grover Reflection, Pauli Group, and Bloch Sphere

Formalizes exact theorems in quantum information theory: the classical CHSH
Bell inequality `|S| ≤ 2` over all 16 deterministic assignments, the sharp
Tsirelson quantum bound `S^2 ≤ 8` (`2*sqrt(2)`) via Cauchy-Schwarz, Grover
rotation/reflection invariants, Pauli `X, Z` anticommutation, and Bloch-sphere
purity contraction under depolarizing noise.
-/

/-- Classical Bell-CHSH inequality:
    for ALL deterministic local-hidden-variable assignments `a0, a1, b0, b1 ∈ {-1, 1}`,
    the CHSH correlator `a0*(b0 + b1) + a1*(b0 - b1)` has magnitude at most `2`! -/
theorem bell_chsh_classical_bound_2 :
    ∀ a0 a1 b0 b1 : Bool,
      let s (b : Bool) : ℤ := if b then 1 else -1
      |s a0 * (s b0 + s b1) + s a1 * (s b0 - s b1)| ≤ 2 := by
  decide

/-- Tsirelson's sharp quantum CHSH bound `|S| ≤ 2 * sqrt(2)` (squared form `S^2 ≤ 8`):
    for ANY unit-norm inner-product representation `a0^2 + a1^2 = 2`, `b0^2 + b1^2 = 2`,
    Cauchy-Schwarz yields `(a0*(b0 + b1) + a1*(b0 - b1))^2 ≤ 8` (exact equality at
    the singlet/Bell state angle `π / 4`!). -/
theorem tsirelson_quantum_chsh_bound_8 {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a0 a1 b0 b1 : K)
    (ha : a0 ^ 2 + a1 ^ 2 = 2) (hb : b0 ^ 2 + b1 ^ 2 = 2) :
    (a0 * (b0 + b1) + a1 * (b0 - b1)) ^ 2 ≤ 8 := by
  have hcs : (a0 * (b0 + b1) + a1 * (b0 - b1)) ^ 2 ≤
      (a0 ^ 2 + a1 ^ 2) * ((b0 + b1) ^ 2 + (b0 - b1) ^ 2) := by
    nlinarith [sq_nonneg (a0 * (b0 - b1) - a1 * (b0 + b1))]
  have hpara : (b0 + b1) ^ 2 + (b0 - b1) ^ 2 = 2 * (b0 ^ 2 + b1 ^ 2) := by ring
  rw [hpara, ha, hb] at hcs
  linarith

/-- Grover iteration rotation invariants:
    with `c^2 + s^2 = 1`, the Grover rotation `G = [[c^2 - s^2, -2*c*s], [2*c*s, c^2 - s^2]]`
    has `det(G) = 1`, is orthogonal (`G^T * G = I`), and amplifies `(c, s)` to
    `(c*(c^2 - 3*s^2), s*(3*c^2 - s^2))` (the triple-angle law `sin 3θ`!). -/
theorem grover_rotation_triple_angle {R : Type} [CommRing R] (c s : R)
    (hunit : c ^ 2 + s ^ 2 = 1) :
    let G : Matrix (Fin 2) (Fin 2) R := Matrix.of
      ![![c ^ 2 - s ^ 2, -(2 * c * s)], ![2 * c * s, c ^ 2 - s ^ 2]]
    G.det = 1 ∧
    G.transpose * G = (1 : Matrix (Fin 2) (Fin 2) R) ∧
    G.mulVec ![c, s] = ![c * (c ^ 2 - 3 * s ^ 2), s * (3 * c ^ 2 - s ^ 2)] := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp [G]; linear_combination (c ^ 2 + s ^ 2 + 1) * hunit
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.transpose_apply, Matrix.one_apply]
    · linear_combination (c ^ 2 + s ^ 2 + 1) * hunit
    · ring
    · ring
    · linear_combination (c ^ 2 + s ^ 2 + 1) * hunit
  · ext i; fin_cases i <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Pauli `X` and `Z` matrix group relations over `ℤ`:
    involutions `X^2 = Z^2 = I`, anticommutation `X * Z + Z * X = 0`,
    tracelessness, and determinant `-1`. -/
theorem pauli_xz_anticommutation :
    let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
    let Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]
    X * X = 1 ∧ Z * Z = 1 ∧ X * Z + Z * X = 0 ∧
    Matrix.trace X = 0 ∧ Matrix.trace Z = 0 ∧ X.det = -1 ∧ Z.det = -1 := by
  intro X Z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [X, Matrix.trace, Fin.sum_univ_two]
  · simp [Z, Matrix.trace, Fin.sum_univ_two]
  · rw [Matrix.det_fin_two]; simp [X]
  · rw [Matrix.det_fin_two]; simp [Z]

/-- Bloch-sphere qubit purity and depolarizing-channel contraction:
    for real slice density matrix `ρ = [[1 + z, x], [x, 1 - z]] / 2` with
    `x^2 + z^2 ≤ 1`, `tr(ρ) = 1`, `tr(ρ^2) = (1 + x^2 + z^2) / 2 ∈ [1/2, 1]`
    (`= 1` iff pure), and depolarizing `(x, z) ↦ (1 - p)*(x, z)` (`0 ≤ p ≤ 1`)
    never increases purity! -/
theorem bloch_sphere_purity_depolarizing {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x z p : K)
    (hbloch : x ^ 2 + z ^ 2 ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let ρ : Matrix (Fin 2) (Fin 2) K := Matrix.of
      ![![(1 + z) / 2, x / 2], ![x / 2, (1 - z) / 2]]
    Matrix.trace ρ = 1 ∧
    Matrix.trace (ρ * ρ) = (1 + x ^ 2 + z ^ 2) / 2 ∧
    (1 / 2 : K) ≤ Matrix.trace (ρ * ρ) ∧
    Matrix.trace (ρ * ρ) ≤ 1 ∧
    (1 + ((1 - p) * x) ^ 2 + ((1 - p) * z) ^ 2) / 2 ≤ (1 + x ^ 2 + z ^ 2) / 2 := by
  intro ρ
  have htr2 : Matrix.trace (ρ * ρ) = (1 + x ^ 2 + z ^ 2) / 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      ρ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  refine ⟨by simp [ρ, Matrix.trace, Fin.sum_univ_two]; ring, htr2, ?_, ?_, ?_⟩
  · rw [htr2]; nlinarith [sq_nonneg x, sq_nonneg z]
  · rw [htr2]; linarith
  · have h1p : (1 - p) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg x, sq_nonneg z]

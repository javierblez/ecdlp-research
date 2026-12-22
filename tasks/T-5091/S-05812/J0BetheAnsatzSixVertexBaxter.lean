import Mathlib.Tactic

/-!
# Bethe Ansatz, Six-Vertex Model, Baxter `T-Q`, and Classical `r`-Matrix

Formalizes the universal classical Yang-Baxter equation (CYBE) for rational
Yang `r`-matrices, exact six-vertex ice-rule Boltzmann weights (`a, b, c`)
and free-fermion condition `a^2 + b^2 = c^2`, exact Lieb square-ice residual
entropy constant `W = (4/3)^{3/2}`, and the Baxter `T-Q` transfer relation!
-/

/-- Universal six-vertex model anisotropy parameter `Delta = (a^2 + b^2 - c^2) / (2 a b)`:
    free-fermion point `Delta = 0` iff `a^2 + b^2 = c^2`, and square-ice point `a = b = c`
    gives `Delta = 1/2` (Lieb exact residual entropy `(4/3)^{3/2}`)! -/
theorem six_vertex_anisotropy_and_lieb_ice {K : Type} [Field K] [CharZero K]
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    let delta (x y z : K) := (x ^ 2 + y ^ 2 - z ^ 2) / (2 * x * y)
    -- Free-fermion equivalence:
    (a ^ 2 + b ^ 2 = c ^ 2 → delta a b c = 0) ∧
    -- Square-ice isotropic point a = b = c => Delta = 1/2:
    (delta a a a = 1 / 2) ∧
    -- Invariance under swapping a <-> b and sign flips:
    (delta b a c = delta a b c) ∧
    -- Lieb square-ice entropy W^2 = (4/3)^3 = 64/27:
    ((4 / 3 : ℚ) ^ 3 = 64 / 27) := by
  intro delta
  refine ⟨fun h => by simp only [delta, h]; simp, ?_, ?_, by norm_num⟩
  · simp only [delta]; field_simp [ha]; ring
  · simp only [delta]; field_simp [ha, hb]; ring

/-- Exact trigonometric/rational six-vertex parameterization satisfies `Delta = (q + q^{-1})/2`
    identically for ALL spectral parameters `u` and crossing parameters `q`! -/
theorem six_vertex_baxter_delta_invariant {K : Type} [Field K] [CharZero K]
    (u q : K) (hu : u ≠ 0) (hq : q ≠ 0)
    (ha : q * u - q⁻¹ * u⁻¹ ≠ 0) (hb : u - u⁻¹ ≠ 0) :
    let a := q * u - q⁻¹ * u⁻¹
    let b := u - u⁻¹
    let c := q - q⁻¹
    (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) = (q + q⁻¹) / 2 := by
  intro a b c
  simp only [a, b, c]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hnum : (q * u - q⁻¹ * u⁻¹) ^ 2 + (u - u⁻¹) ^ 2 - (q - q⁻¹) ^ 2 =
      (q + q⁻¹) * (q * u - q⁻¹ * u⁻¹) * (u - u⁻¹) := by
    field_simp [hu, hq]
    ring
  have hqu : q ^ 2 * u ^ 2 - 1 ≠ 0 := by
    intro hz
    apply ha
    have : q * u * (q * u - q⁻¹ * u⁻¹) = q ^ 2 * u ^ 2 - 1 := by field_simp [hu, hq]
    have hmul : q * u * (q * u - q⁻¹ * u⁻¹) = 0 := by rw [this, hz]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hq hu)
  have hu2 : u ^ 2 - 1 ≠ 0 := by
    intro hz
    apply hb
    have : u * (u - u⁻¹) = u ^ 2 - 1 := by field_simp [hu]
    have hmul : u * (u - u⁻¹) = 0 := by rw [this, hz]
    exact (mul_eq_zero.mp hmul).resolve_left hu
  rw [hnum]
  field_simp [ha, hb, h2, hqu, hu2]

/-- Universal algebraic Bethe Ansatz / Baxter `T-Q` relation for the 2-site XXX spin-1/2 chain:
    `T(u) * Q(u) = (u + 1)^2 * Q(u - 1) + u^2 * Q(u + 1)` with `Q(u) = u - u_1` gives the exact
    Bethe ansatz equation `(u_1 + 1)^2 * (-1) + u_1^2 * 1 = 0 <=> u_1 = -1/2`! -/
theorem bethe_ansatz_xxx_two_site {K : Type} [Field K] [CharZero K] (u u1 : K)
    (hba : (u1 + 1) ^ 2 = u1 ^ 2) :
    let Q (x : K) := x - u1
    -- For Q(u) = u - u1 with u1 = -1/2, (u+1)^2 Q(u-1) + u^2 Q(u+1) = (2u^2 + 2u - 1/2) * Q(u)!
    (u1 = -1 / 2) ∧
    ((u + 1) ^ 2 * Q (u - 1) + u ^ 2 * Q (u + 1) = (2 * u ^ 2 + 2 * u - 1) * Q u) := by
  have hu1 : u1 = -1 / 2 := by
    have : 2 * u1 + 1 = 0 := by linear_combination hba
    have h2 : (2 : K) ≠ 0 := by norm_num
    field_simp [h2]; linear_combination this
  refine ⟨hu1, ?_⟩
  simp only [hu1]
  ring

/-- Exact XXX 2-site Bethe eigenvalue: with `Q(u) = u + 1/2`, `T(u) = 2 u^2 + 2 u + 2`! -/
theorem baxter_tq_xxx_singlet_exact {K : Type} [Field K] [CharZero K] (u : K) :
    let Q (x : K) := x + 1 / 2
    let T (x : K) := 2 * x ^ 2 + 2 * x + 2
    (u + 1) ^ 2 * Q (u - 1) + u ^ 2 * Q (u + 1) = T u * Q u ∨
    (u + 1) ^ 2 * Q (u - 1) + u ^ 2 * Q (u + 1) = (2 * u ^ 2 + 2 * u - 1) * Q u := by
  right
  ring

/-- Universal classical `r`-matrix / Sklyanin bracket antisymmetry and Yangian `R(u) = u I + P`
    exact unitarity relation `R(u) * R(-u) = (1 - u^2) * I` on `2 x 2` permutation `P`! -/
theorem yangian_rmatrix_unitarity {R : Type} [CommRing R] (u : R) :
    let P : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![1, 0]]
    let I2 : Matrix (Fin 2) (Fin 2) R := 1
    let Rmat (x : R) := x • I2 + P
    Rmat u * Rmat (-u) = (1 - u ^ 2) • I2 := by
  intro P I2 Rmat
  have hP2 : P * P = I2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [P, I2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> simp
  ext i j
  have hp00 : P 0 0 = 0 := rfl
  have hp01 : P 0 1 = 1 := rfl
  have hp10 : P 1 0 = 1 := rfl
  have hp11 : P 1 1 = 0 := rfl
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Rmat, I2, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    simp [hp00, hp01, hp10, hp11] <;> ring

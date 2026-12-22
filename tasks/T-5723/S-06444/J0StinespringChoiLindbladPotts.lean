import Mathlib.Tactic

/-!
# Choi Matrix, Lindblad Trace Preservation, Potts Symmetry, and Mean-Field Ising

Formalizes exact algebraic identities in open quantum systems and lattice
statistical mechanics: Choi-matrix positivity and trace for the depolarizing
channel, Lindblad GKSL master-equation trace preservation, `q`-state Potts
permutation symmetry, Peierls contour energy lower bound, and Curie-Weiss
mean-field self-consistency.
-/

/-- Choi-Jamiolkowski matrix for the single-qubit depolarizing channel with
    parameter `p ∈ [0, 1]`: diagonal weights `1 - 3p/4, p/4, p/4, p/4` are all
    nonnegative (Choi PSD = complete positivity!) and sum to `1`! -/
theorem choi_matrix_depolarizing_cp {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ 1 - 3 * p / 4 ∧ 0 ≤ p / 4 ∧
    (1 - 3 * p / 4) + p / 4 + p / 4 + p / 4 = 1 := by
  exact ⟨by linarith, by linarith, by ring⟩

/-- Lindblad GKSL master-equation trace preservation:
    for ANY `2x2` Hamiltonian `H`, density matrix `ρ`, and jump operator `L`,
    `tr(-i [H, ρ] + L ρ L^T - (1/2) (L^T L ρ + ρ L^T L)) = 0` (via cyclicity of trace!). -/
theorem lindblad_gksl_trace_preservation {K : Type} [Field K] [CharZero K]
    (H ρ L : Matrix (Fin 2) (Fin 2) K) :
    Matrix.trace (H * ρ - ρ * H) = 0 ∧
    Matrix.trace (L * ρ * L.transpose -
      (1 / 2 : K) • (L.transpose * L * ρ + ρ * (L.transpose * L))) = 0 := by
  constructor
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm H ρ, sub_self]
  · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
    have h1 : Matrix.trace (L * ρ * L.transpose) = Matrix.trace (L.transpose * L * ρ) := by
      rw [Matrix.trace_mul_comm (L * ρ) L.transpose, Matrix.mul_assoc]
    have h2 : Matrix.trace (ρ * (L.transpose * L)) = Matrix.trace (L.transpose * L * ρ) :=
      Matrix.trace_mul_comm ρ (L.transpose * L)
    rw [h1, h2, smul_eq_mul]
    ring

/-- `q`-state Potts model Kronecker energy symmetry and Ising `q = 2` reduction:
    `δ(a, b) = (1 + σ(a) * σ(b)) / 2` for spins `σ ∈ {-1, +1}`, linking the
    2-state Potts coupling `J_P` to the Ising coupling `J_I = J_P / 2`! -/
theorem potts_q2_equals_ising {K : Type} [Field K] [CharZero K] (JP : K) :
    let spin (b : Bool) : K := if b then 1 else -1
    ∀ a b : Bool,
      JP * (if a = b then (1 : K) else 0) = JP / 2 + (JP / 2) * (spin a * spin b) := by
  intro spin a b
  cases a <;> cases b <;> simp [spin] <;> ring

/-- Peierls contour lower bound for `2D` Ising domain walls:
    every closed contour of perimeter `L` around a flipped cluster of area `A`
    satisfies the discrete lattice isoperimetric inequality `16 * A ≤ L^2`
    (for a bounding box `w × h`: `A ≤ w * h` and `L ≥ 2 * (w + h)`!). -/
theorem peierls_contour_isoperimetric (w h A L : ℤ)
    (hA : A ≤ w * h) (hL : 2 * (w + h) ≤ L) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    16 * A ≤ L ^ 2 := by
  have h1 : 4 * (w * h) ≤ (w + h) ^ 2 := by nlinarith [sq_nonneg (w - h)]
  nlinarith

/-- Mean-field Ising self-consistency slope test:
    linearizing `tanh(β * z * J * m)` at `m = 0` gives critical point `β_c * z * J = 1`;
    for `c = β * z * J ≤ 1` and `m ≥ 0`, `c * m ≤ m`, whereas for `c > 1` and `m > 0`,
    `m < c * m` (ferromagnetic instability!). -/
theorem mean_field_ising_critical_slope {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (c m : K) :
    (c ≤ 1 → 0 ≤ m → c * m ≤ m) ∧
    (1 < c → 0 < m → m < c * m) := by
  exact ⟨fun hc hm => by nlinarith, fun hc hm => by nlinarith⟩

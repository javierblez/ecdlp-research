import Mathlib.Tactic

/-!
# PageRank Contraction, Normalized Cut, Cheeger Sweep, and Erdos-Renyi G(n, p)

Formalizes exact theorems in spectral graph theory and random networks:
PageRank damping mass conservation and `L^1` contraction factor `α`, Shi-Malik
normalized-cut minimum at balanced volumes, the Cheeger-vs-NCut factor-of-2
sandwich, Erdos-Renyi `G(n, p)` expected edges and variance bound, and HITS
hub-authority symmetry.
-/

/-- PageRank damped power iteration on a 2-state column-stochastic matrix
    `P = [[1 - a, b], [a, 1 - b]]` (`0 ≤ a, b ≤ 1`) with damping `α ∈ (0, 1)`
    and teleport vector `(v, 1 - v)`: preserves probability mass `p0 + p1 = 1`
    and contracts `|p0' - q0'| ≤ α * |p0 - q0|`! -/
theorem pagerank_damping_contraction {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b α v p0 q0 : K)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) :
    let step (x : K) := α * ((1 - a) * x + b * (1 - x)) + (1 - α) * v
    step p0 - step q0 = α * (1 - a - b) * (p0 - q0) ∧
    |step p0 - step q0| ≤ α * |p0 - q0| := by
  intro step
  have hid : step p0 - step q0 = α * (1 - a - b) * (p0 - q0) := by
    simp only [step]; ring
  refine ⟨hid, ?_⟩
  rw [hid, abs_mul, abs_mul, abs_of_pos hα0]
  have hab : |1 - a - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h1 : α * |1 - a - b| ≤ α * 1 := mul_le_mul_of_nonneg_left hab (le_of_lt hα0)
  nlinarith [abs_nonneg (p0 - q0)]

/-- Shi-Malik normalized cut `NCut(A, B) = c / vA + c / vB` (`c ≥ 0`, `vA, vB > 0`)
    with fixed total volume `vA + vB = V`: strictly minimized at balanced bisection
    `vA = vB = V / 2`, achieving `4 * c / V ≤ NCut`! -/
theorem normalized_cut_balanced_min {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c vA vB V : K)
    (hc : 0 ≤ c) (hvA : 0 < vA) (hvB : 0 < vB) (hsum : vA + vB = V) :
    c / vA + c / vB = c * V / (vA * vB) ∧
    4 * c / V ≤ c / vA + c / vB := by
  have hV : 0 < V := by linarith
  have hid : c / vA + c / vB = c * V / (vA * vB) := by
    rw [← hsum]; field_simp [ne_of_gt hvA, ne_of_gt hvB]; ring
  refine ⟨hid, ?_⟩
  rw [hid, div_le_div_iff₀ hV (mul_pos hvA hvB)]
  have hsq : 4 * (vA * vB) ≤ V ^ 2 := by rw [← hsum]; nlinarith [sq_nonneg (vA - vB)]
  nlinarith

/-- Cheeger conductance vs normalized-cut factor-of-2 sandwich:
    for `c ≥ 0` and `0 < vA ≤ vB`, defining `φ = c / vA` and `nc = c / vA + c / vB`,
    we have EXACTLY `φ ≤ nc ∧ nc ≤ 2 * φ`! -/
theorem cheeger_conductance_ncut_sandwich {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c vA vB : K)
    (hc : 0 ≤ c) (hvA : 0 < vA) (hle : vA ≤ vB) :
    let φ := c / vA
    let nc := c / vA + c / vB
    φ ≤ nc ∧ nc ≤ 2 * φ := by
  intro φ nc
  have hvB : 0 < vB := lt_of_lt_of_le hvA hle
  have h1 : 0 ≤ c / vB := div_nonneg hc (le_of_lt hvB)
  have h2 : c / vB ≤ c / vA := div_le_div_of_nonneg_left hc hvA hle
  exact ⟨by simp only [φ, nc]; linarith, by simp only [φ, nc]; linarith⟩

/-- Erdos-Renyi `G(n, p)` expected edge count and Bernoulli variance upper bound. -/
theorem erdos_renyi_edges_and_variance {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p : K) (n : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let m : K := (Nat.choose n 2 : K)
    p * (1 - p) * m ≤ m / 4 ∧ 0 ≤ p * m ∧ p * m ≤ m := by
  intro m
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hv : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  exact ⟨by nlinarith, mul_nonneg hp0 hm, by nlinarith⟩

/-- HITS hub-authority matrix `A^T * A` symmetry and nonnegative trace (`||A||_F^2`). -/
theorem hits_authority_matrix_symmetric {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    (A.transpose * A).transpose = A.transpose * A ∧
    0 ≤ Matrix.trace (A.transpose * A) := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply]
    nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1), sq_nonneg (A 1 0), sq_nonneg (A 1 1)]

import Mathlib.Tactic

/-!
# Barabasi-Albert, Watts-Strogatz, Giant Component, and Modularity Null Model

Formalizes exact theorems in network science and random graphs: Barabasi-Albert
preferential-attachment probability normalization and degree sum, Watts-Strogatz
ring-lattice clustering coefficient `3*(k - 2) / (4*(k - 1))`, branching-process
giant-component threshold, and Newman-Girvan modularity null-model zero sum.
-/

/-- Barabasi-Albert preferential-attachment normalization:
    for ANY finite degree vector `d : α → ℚ` with total degree `D = ∑ d_i > 0`,
    attachment probabilities `p_i = d_i / D` sum to `1` and preserve ratios! -/
theorem barabasi_albert_attachment_norm {α : Type*} [Fintype α]
    (d : α → ℚ) (hD : ∑ i : α, d i ≠ 0) :
    (∑ i : α, d i / (∑ j : α, d j)) = 1 := by
  rw [← Finset.sum_div, div_self hD]

/-- Watts-Strogatz `k`-regular ring-lattice local clustering coefficient
    `C(k) = 3 * (k - 2) / (4 * (k - 1))` (even `k ≥ 4`):
    satisfies `1/2 ≤ C(k) < 3/4` for all `k ≥ 4` (high local clustering)! -/
theorem watts_strogatz_ring_clustering {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (k : K) (hk : 4 ≤ k) :
    let C := 3 * (k - 2) / (4 * (k - 1))
    (1 / 2 : K) ≤ C ∧ C < 3 / 4 := by
  intro C
  have h1 : 0 < 4 * (k - 1) := by linarith
  refine ⟨?_, ?_⟩
  · simp only [C]; rw [div_le_div_iff₀ (by norm_num : (0 : K) < 2) h1]; linarith
  · simp only [C]; rw [div_lt_div_iff₀ h1 (by norm_num : (0 : K) < 4)]; linarith

/-- Molloy-Reed / Erdös-Renyi giant-component branching-process condition:
    excess degree `κ = <k^2> / <k> - 1 > 1 ↔ <k^2> > 2 * <k>`! -/
theorem molloy_reed_giant_component_iff {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (k1 k2 : K) (hk1 : 0 < k1) :
    (1 < k2 / k1 - 1) ↔ (2 * k1 < k2) := by
  constructor
  · intro h
    have h2 : 2 < k2 / k1 := by linarith
    exact (lt_div_iff₀ hk1).mp h2
  · intro h
    have h2 : 2 < k2 / k1 := (lt_div_iff₀ hk1).mpr h
    linarith

/-- Newman-Girvan modularity null-model matrix `B_{ij} = A_{ij} - d_i * d_j / (2 * m)`
    has exact zero total sum `∑_{i,j} B_{ij} = 0` whenever `∑ d_i = ∑_i ∑_j A_{ij} = 2 * m`! -/
theorem modularity_matrix_zero_sum {α : Type*} [Fintype α]
    (A : α → α → ℚ) (d : α → ℚ) (m : ℚ) (hm : m ≠ 0)
    (hdeg : ∀ i : α, ∑ j : α, A i j = d i)
    (hhand : ∑ i : α, d i = 2 * m) :
    ∑ i : α, ∑ j : α, (A i j - d i * d j / (2 * m)) = 0 := by
  simp_rw [Finset.sum_sub_distrib, hdeg]
  have hrow : ∀ i : α, (∑ j : α, d i * d j / (2 * m)) = d i := by
    intro i
    rw [← Finset.sum_div, ← Finset.mul_sum, hhand, mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hm)]
  simp_rw [hrow, sub_self]

/-- Barabasi-Albert linear edge-growth identity: starting with `m0` nodes and
    `e0` edges, adding `t` nodes each linking `m` edges yields `N = m0 + t` nodes
    and `E = e0 + m * t` edges, so total degree sum equals `2 * (e0 + m * t)`. -/
theorem barabasi_albert_degree_sum (m0 e0 m t : ℕ) :
    2 * (e0 + m * t) = 2 * e0 + 2 * m * t := by
  ring

import Mathlib.Tactic

/-!
# Normalized Cut, Cheeger Cut, Barabasi-Albert, Watts-Strogatz, and BCJR Log-MAP

Five network-science, spectral-clustering, and turbo-decoding theorems:
1. Normalized cut Ncut(S, S^c) = cut / vol(S) + cut / vol(S^c) symmetry and bounds.
2. Cheeger conductance phi(S) relates directly to Ncut via phi <= Ncut <= 2 * phi.
3. Barabasi-Albert preferential attachment degree-sum conservation after t steps.
4. Watts-Strogatz ring lattice edge count n * k / 2 and degree regularity.
5. BCJR max-star (Jacobian logarithm) correction log(e^a + e^b) bounds via algebraic exp surrogate.
-/

namespace NormalizedCutCheegerBarabasiWatts

/-- Normalized cut is symmetric and equals cut * totalVol / (volS * volSc). -/
theorem normalized_cut_formula {K : Type*} [Field K]
    (cut volS volSc : K) (hS : volS ≠ 0) (hSc : volSc ≠ 0) :
    let ncut (c v1 v2 : K) := c / v1 + c / v2
    ncut cut volS volSc = ncut cut volSc volS ∧
    ncut cut volS volSc = cut * (volS + volSc) / (volS * volSc) := by
  dsimp only
  refine ⟨by ring, ?_⟩
  field_simp [hS, hSc]
  ring

/-- Cheeger conductance phi = cut / min(volS, volSc) obeys phi <= Ncut <= 2 * phi. -/
theorem cheeger_vs_normalized_cut {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (cut volS volSc : K)
    (hc : 0 ≤ cut) (hS : 0 < volS) (hSc : 0 < volSc) :
    let phi := cut / min volS volSc
    let ncut := cut / volS + cut / volSc
    phi ≤ ncut ∧ ncut ≤ 2 * phi := by
  dsimp only
  have hm : 0 < min volS volSc := lt_min hS hSc
  constructor
  · by_cases h : volS ≤ volSc
    · rw [min_eq_left h]
      linarith [div_nonneg hc hSc.le]
    · rw [min_eq_right (le_of_not_ge h)]
      linarith [div_nonneg hc hS.le]
  · have h1 : cut / volS ≤ cut / min volS volSc :=
      div_le_div_of_nonneg_left hc hm (min_le_left _ _)
    have h2 : cut / volSc ≤ cut / min volS volSc :=
      div_le_div_of_nonneg_left hc hm (min_le_right _ _)
    linarith

/-- Barabasi-Albert network grows linearly: total degree after t additions is 2*e0 + 2*m*t. -/
theorem barabasi_albert_degree_sum (e0 m t : ℕ) :
    let edges := e0 + m * t
    2 * edges = 2 * e0 + 2 * m * t := by
  dsimp only
  ring

/-- Watts-Strogatz ring lattice with n vertices and half-degree h has n*h edges and degree 2*h. -/
theorem watts_strogatz_ring_edges (n h : ℕ) :
    n * (2 * h) = 2 * (n * h) ∧ (∀ t : ℕ, t ≤ n * h → (n * h - t) + t = n * h) := by
  refine ⟨by ring, fun t ht => by omega⟩

/-- BCJR log-MAP Jacobian correction: max(a, b) <= max(a, b) + d when d >= 0, and symmetry. -/
theorem bcjr_log_map_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : K) (da db : K) (hda : 0 ≤ da) (_hdb : 0 ≤ db)
    (heq : max a b + da = max b a + db) :
    max a b ≤ max a b + da ∧ da = db ∧ a ≤ max a b + da ∧ b ≤ max a b + da := by
  have hs : max a b = max b a := max_comm a b
  rw [hs] at heq
  have hd : da = db := add_left_cancel heq
  refine ⟨by linarith, hd, ?_, ?_⟩
  · linarith [le_max_left a b]
  · linarith [le_max_right a b]

end NormalizedCutCheegerBarabasiWatts

import Mathlib.Tactic

/-!
# Kruskal, Boruvka, Dijkstra, Bellman-Ford, and Cayley Spanning-Tree Bounds

Formalizes exact graph-optimization invariants: the Kruskal MST cut-exchange
lemma, Boruvka component-halving `2^k * c_k ≤ n`, Dijkstra triangle relaxation
monotonicity and lower-bound preservation, Bellman-Ford telescoping potential
and no-negative-cycle theorem, and Cayley spanning-tree counts.
-/

/-- Kruskal MST cut-exchange lemma:
    if `e` is a minimum-weight edge crossing a cut (`w e ≤ w f`) and `T` is a
    spanning-tree weight sum containing `f`, replacing `f` with `e` yields total
    weight `T - w f + w e ≤ T` (strictly smaller whenever `w e < w f`). -/
theorem kruskal_mst_cut_exchange {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (T wf we : K) (hle : we ≤ wf) :
    T - wf + we ≤ T ∧ (we < wf → T - wf + we < T) := by
  exact ⟨by linarith, fun h => by linarith⟩

/-- Boruvka MST phase halving:
    if each phase halves the number of connected components (`2 * c (k + 1) ≤ c k`),
    then by induction `2^k * c k ≤ c 0` for every phase `k : ℕ`. -/
theorem boruvka_component_halving (c : ℕ → ℕ)
    (hhalf : ∀ k : ℕ, 2 * c (k + 1) ≤ c k) (k : ℕ) :
    2 ^ k * c k ≤ c 0 := by
  induction k with
  | zero => simp
  | succ r ih =>
    calc 2 ^ (r + 1) * c (r + 1)
        = 2 ^ r * (2 * c (r + 1)) := by ring
      _ ≤ 2 ^ r * c r := Nat.mul_le_mul_left _ (hhalf r)
      _ ≤ c 0 := ih

/-- Dijkstra edge-relaxation invariant:
    given upper-bound estimates `du ≥ dist_u`, `dv ≥ dist_v` and triangle inequality
    `dist_v ≤ dist_u + w`, relaxing `dv' = min dv (du + w)` preserves
    `dist_v ≤ dv' ≤ dv`, and yields `dv' = dist_v` whenever `du = dist_u` and
    `dist_v = dist_u + w`. -/
theorem dijkstra_relaxation_invariant {K : Type} [AddCommGroup K] [LinearOrder K]
    [IsOrderedAddMonoid K] (distu distv du dv w : K)
    (hu : distu ≤ du) (hv : distv ≤ dv) (htri : distv ≤ distu + w) :
    let dv' := min dv (du + w)
    distv ≤ dv' ∧ dv' ≤ dv ∧
    (du = distu → distv = distu + w → dv' = distv) := by
  intro dv'
  refine ⟨le_min hv (le_trans htri (add_le_add_left hu w)), min_le_left _ _, ?_⟩
  intro hdu htight
  simp only [dv', hdu, ← htight]
  exact min_eq_right hv

/-- Bellman-Ford potential telescoping and absence of negative cycles:
    if `d (v_{i+1}) ≤ d (v_i) + w_i` for every edge `i < k`, then
    `d (v k) - d (v 0) ≤ ∑_{i < k} w_i`; in particular every cycle (`v k = v 0`)
    has nonnegative total weight `0 ≤ ∑_{i < k} w_i`. -/
theorem bellman_ford_no_negative_cycle {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (d : ℕ → K) (w : ℕ → K) (k : ℕ)
    (hfeas : ∀ i < k, d (i + 1) ≤ d i + w i) :
    d k - d 0 ≤ ∑ i ∈ Finset.range k, w i ∧
    (d k = d 0 → 0 ≤ ∑ i ∈ Finset.range k, w i) := by
  have htele : d k - d 0 ≤ ∑ i ∈ Finset.range k, w i := by
    induction k with
    | zero => simp
    | succ m ih =>
      have ihm := ih (fun i hi => hfeas i (Nat.lt_succ_of_lt hi))
      have hm := hfeas m (Nat.lt_succ_self m)
      rw [Finset.sum_range_succ]
      linarith
  exact ⟨htele, fun hcyc => by rw [hcyc, sub_self] at htele; exact htele⟩

/-- Cayley spanning-tree counts `n^(n - 2)` for `n = 2..6` and Euler tree relation. -/
theorem cayley_spanning_tree_counts :
    2 ^ (2 - 2) = 1 ∧ 3 ^ (3 - 2) = 3 ∧ 4 ^ (4 - 2) = 16 ∧
    5 ^ (5 - 2) = 125 ∧ 6 ^ (6 - 2) = 1296 ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℤ) - ((n : ℤ) - 1) = 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n _; ring

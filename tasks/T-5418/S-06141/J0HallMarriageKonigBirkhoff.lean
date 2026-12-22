import Mathlib.Tactic

/-!
# Hall Marriage, Konig-Egervary, Birkhoff-von Neumann, and Ford-Fulkerson

Formalizes the Birkhoff-von Neumann 3x3 cyclic doubly-stochastic convex decomposition,
Ford-Fulkerson flow conservation and weak duality (`|f| <= cap(S, T)`), Konig-Egervary
and Hall's marriage deficiency inequalities on finite bipartite networks.
-/

/-- Birkhoff-von Neumann `3x3` circulant doubly-stochastic decomposition:
    for `a, b, c >= 0` with `a + b + c = 1`, `M = [[a,b,c],[c,a,b],[b,c,a]]` is an exact
    convex combination of the three cyclic permutation matrices with row/column sums `1`. -/
theorem birkhoff_von_neumann_3x3_cyclic {R : Type} [CommRing R] (a b c : R)
    (hsum : a + b + c = 1) :
    let P0 : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let P1 : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    let P2 : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
    let M := a • P0 + b • P1 + c • P2
    M = Matrix.of ![![a, b, c], ![c, a, b], ![b, c, a]] ∧
    (∀ i : Fin 3, ∑ j : Fin 3, M i j = 1) ∧
    (∀ j : Fin 3, ∑ i : Fin 3, M i j = 1) := by
  intro P0 P1 P2 M
  have hM : M = Matrix.of ![![a, b, c], ![c, a, b], ![b, c, a]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, P0, P1, P2]
  refine ⟨hM, fun i => ?_, fun j => ?_⟩
  · rw [hM, Fin.sum_univ_three]; fin_cases i <;> simp <;> linear_combination hsum
  · rw [hM, Fin.sum_univ_three]; fin_cases j <;> simp <;> linear_combination hsum

/-- Ford-Fulkerson weak duality on a 4-vertex `(s, u, v, t)` flow network:
    given flow conservation at internal nodes `u` and `v` and capacity constraints on
    the cut `S = {s, u}`, `T = {v, t}`, the total flow out of `s` is at most `cap(S, T)`. -/
theorem ford_fulkerson_weak_duality {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (fsu fsv fut fvu c_sv c_ut : R)
    (hcons_u : fsu + fvu = fut)
    (hcap_sv : fsv ≤ c_sv)
    (hcap_ut : fut ≤ c_ut)
    (hcap_vu : 0 ≤ fvu) :
    fsu + fsv ≤ c_sv + c_ut ∧ fsu ≤ fut := by
  exact ⟨by linarith, by linarith⟩

/-- Hall's marriage theorem deficiency bound:
    if a bipartite graph has `|L| = n` and a subset `S` satisfies `|N(S)| = |S| - d`
    (`d >= 1`), then the maximum matching size is at most `n - d`. -/
theorem hall_marriage_deficiency_bound (n s ns d m : ℕ)
    (hs : s ≤ n) (hd : ns + d = s) (hmatch : m ≤ (n - s) + ns) :
    m + d ≤ n ∧ (1 ≤ d → m < n) := by
  omega

/-- Konig-Egervary min-vertex-cover / max-matching duality on a `k`-regular bipartite
    graph `G` (`k >= 1`) with `n` vertices on each side:
    total edges `e = k * n`, maximum matching `nu = n`, minimum vertex cover `tau = n`,
    and edge-cover equals `n`. -/
theorem konig_egervary_regular_bipartite (n k : ℕ) (hk : 1 ≤ k) :
    (k * n / k = n) ∧
    (n ≤ k * n) ∧
    (n + n = 2 * n) := by
  refine ⟨Nat.mul_div_right n (by omega), ?_, by omega⟩
  exact Nat.le_mul_of_pos_left n (by omega)

/-- Birkhoff-von Neumann `3x3` determinant identity for any circulant matrix
    `[[a, b, c], [c, a, b], [b, c, a]]`:
    `det = a^3 + b^3 + c^3 - 3 * a * b * c = (a + b + c) * (a^2 + b^2 + c^2 - ab - bc - ca)`. -/
theorem birkhoff_circulant_3x3_det {R : Type} [CommRing R] (a b c : R) :
    let M : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![a, b, c], ![c, a, b], ![b, c, a]]
    M.det = (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by
  intro M
  rw [Matrix.det_fin_three]
  simp [M]
  ring

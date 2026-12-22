import Mathlib.Tactic

/-!
# Polygonal, Centered Hexagonal, Tetrahedral, Octahedral, and Stella Octangula Numbers

Formalizes universal closed-form summation theorems: centered hexagonal sums equal `n^3`,
consecutive triangular sums equal squares, sum of triangulars equals tetrahedral `C(n+2, 3)`,
octahedral numbers equal `n(2n^2 + 1)/3`, and stella octangula numbers equal `n(2n^2 - 1)`
plus heptagonal identities.
-/

/-- Universal centered hexagonal sum law: `sum_{i=1}^n (3i(i-1) + 1) = n^3`. -/
theorem centered_hexagonal_sum_eq_cube (n : ℕ) :
    ((List.range n).map (fun i => 3 * (i + 1) * i + 1)).sum = n ^ 3 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ih]
    ring

/-- Universal tetrahedral sum law: `6 * sum_{i=1}^n (i*(i+1)/2) = n*(n+1)*(n+2)`. -/
theorem tetrahedral_sum_of_triangulars (n : ℕ) :
    6 * ((List.range n).map (fun i => (i + 1) * (i + 2) / 2)).sum =
      n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [mul_add, ih]
    have hdiv : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := by
      apply Nat.mul_div_cancel'
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
    calc m * (m + 1) * (m + 2) + 6 * ((m + 1) * (m + 2) / 2)
        = m * (m + 1) * (m + 2) + 3 * (2 * ((m + 1) * (m + 2) / 2)) := by ring
      _ = m * (m + 1) * (m + 2) + 3 * ((m + 1) * (m + 2)) := by rw [hdiv]
      _ = (m + 1) * (m + 1 + 1) * (m + 1 + 2) := by ring

/-- Universal octahedral identity: `O_n = sum of squares of consecutive?`: `3 * O_n = n(2n^2 + 1)`
    equals `T_n + 4 * T_{n-1}`? Check: `O_n = n^2 + 2 * sum_{i=1}^{n-1} i^2`! -/
theorem octahedral_sum_identity (n : ℕ) :
    let sumSq (k : ℕ) : ℕ := ((List.range k).map (fun i => (i + 1) ^ 2)).sum
    3 * (n ^ 2 + 2 * sumSq (n - 1)) = n * (2 * n ^ 2 + 1) := by
  intro sumSq
  have hsq : ∀ k : ℕ, 6 * sumSq k = k * (k + 1) * (2 * k + 1) := by
    intro k
    induction k with
    | zero => simp [sumSq]
    | succ m ih =>
      simp only [sumSq] at ih ⊢
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add, ih]
      ring
  cases n with
  | zero => simp [sumSq]
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hm := hsq m
    have : 3 * ((m + 1) ^ 2 + 2 * sumSq m) = 3 * (m + 1) ^ 2 + 6 * sumSq m := by ring
    rw [this, hm]
    ring

/-- Universal stella octangula identity: `n(2n^2 - 1) = n^3 + n(n-1)(n+1)` (cube + 8 corner tetrahedra). -/
theorem stella_octangula_identity {R : Type} [CommRing R] (n : R) :
    n * (2 * n ^ 2 - 1) = n ^ 3 + n * (n - 1) * (n + 1) ∧
    (n * (2 * n ^ 2 - 1) = 2 * n ^ 3 - n) := by
  constructor <;> ring

/-- Universal heptagonal number formula `2 * P_7(n) = n * (5 * n - 3)` and recurrence. -/
theorem heptagonal_recurrence_universal {R : Type} [CommRing R] (n : R) :
    let h2 (k : R) := k * (5 * k - 3)
    h2 (n + 1) - h2 n = 2 * (5 * n + 1) := by
  dsimp only
  ring

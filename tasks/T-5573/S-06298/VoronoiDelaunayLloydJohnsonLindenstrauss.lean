import Mathlib.Tactic

/-!
# Voronoi Bisectors, Delaunay Lifting, Lloyd k-Means, and Johnson-Lindenstrauss

Formalizes exact algebraic identities in computational geometry and randomized
embeddings: Voronoi cell half-space equivalence in `R^2`, the Delaunay
paraboloid-lifting equivalence, exact Lloyd k-means centroid variance optimality,
k-means assignment monotonicity, and Rademacher Johnson-Lindenstrauss moments.
-/

/-- Voronoi bisector half-space equivalence in `K^2`:
    `||x - p||^2 ≤ ||x - q||^2 ↔ 2 * ((q1 - p1) * x1 + (q2 - p2) * x2) ≤ (q1^2 + q2^2) - (p1^2 + p2^2)`. -/
theorem voronoi_bisector_halfspace_r2 {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (x1 x2 p1 p2 q1 q2 : K) :
    (x1 - p1) ^ 2 + (x2 - p2) ^ 2 ≤ (x1 - q1) ^ 2 + (x2 - q2) ^ 2 ↔
    2 * ((q1 - p1) * x1 + (q2 - p2) * x2) ≤ (q1 ^ 2 + q2 ^ 2) - (p1 ^ 2 + p2 ^ 2) := by
  constructor <;> intro h <;> linarith

/-- Delaunay paraboloid-lifting equivalence:
    a point `(x1, x2)` lies inside/on the circle centered at `(c1, c2)` with radius `R`
    if and only if its lifted point `(x1, x2, x1^2 + x2^2)` lies below/on the affine
    plane `z = 2*c1*x1 + 2*c2*x2 + (R^2 - c1^2 - c2^2)` in `K^3`. -/
theorem delaunay_paraboloid_lifting {R : Type} [CommRing R]
    (x1 x2 c1 c2 rad : R) :
    (x1 - c1) ^ 2 + (x2 - c2) ^ 2 - rad ^ 2 =
      (x1 ^ 2 + x2 ^ 2) - (2 * c1 * x1 + 2 * c2 * x2 + (rad ^ 2 - c1 ^ 2 - c2 ^ 2)) := by
  ring

/-- Lloyd k-means centroid optimality on any nonempty finite cluster `S : Finset α`:
    the cluster mean `μ = (∑_{i ∈ S} x i) / |S|` minimizes within-cluster squared
    error with exact parallel-axis decomposition
    `∑_{i ∈ S} (x i - c)^2 = ∑_{i ∈ S} (x i - μ)^2 + |S| * (μ - c)^2`. -/
theorem lloyd_kmeans_variance_descent {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (x : α → ℚ) (c : ℚ) :
    let m : ℚ := S.card
    let μ := (∑ i ∈ S, x i) / m
    (∑ i ∈ S, (x i - c) ^ 2) = (∑ i ∈ S, (x i - μ) ^ 2) + m * (μ - c) ^ 2 ∧
    (∑ i ∈ S, (x i - μ) ^ 2) ≤ ∑ i ∈ S, (x i - c) ^ 2 := by
  intro m μ
  have hm_pos : 0 < m := by
    simp only [m]
    exact_mod_cast hS.card_pos
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hzero : ∑ i ∈ S, (x i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [μ, m]
    field_simp [hm_ne]
    ring
  have hexp : ∀ i ∈ S,
      (x i - c) ^ 2 = (x i - μ) ^ 2 + 2 * (μ - c) * (x i - μ) + (μ - c) ^ 2 := by
    intro i _; ring
  have hdecomp : (∑ i ∈ S, (x i - c) ^ 2) = (∑ i ∈ S, (x i - μ) ^ 2) + m * (μ - c) ^ 2 := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hzero, Finset.sum_const, nsmul_eq_mul]
    simp only [m]
    ring
  refine ⟨hdecomp, ?_⟩
  rw [hdecomp]
  nlinarith [sq_nonneg (μ - c)]

/-- Johnson-Lindenstrauss exact Rademacher 2-coordinate moments:
    averaging over the 4 sign vectors `(s1, s2) ∈ {±1}^2`, the projected squared norm
    `(s1*x1 + s2*x2)^2` is strictly unbiased (`E = x1^2 + x2^2`) with exact variance
    `Var = 4 * x1^2 * x2^2 ≤ (x1^2 + x2^2)^2`. -/
theorem johnson_lindenstrauss_rademacher_moments {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x1 x2 : K) :
    let q (s1 s2 : K) := (s1 * x1 + s2 * x2) ^ 2
    let n2 := x1 ^ 2 + x2 ^ 2
    (q 1 1 + q 1 (-1) + q (-1) 1 + q (-1) (-1)) / 4 = n2 ∧
    ((q 1 1 - n2) ^ 2 + (q 1 (-1) - n2) ^ 2 + (q (-1) 1 - n2) ^ 2 + (q (-1) (-1) - n2) ^ 2) / 4 =
      4 * x1 ^ 2 * x2 ^ 2 ∧
    4 * x1 ^ 2 * x2 ^ 2 ≤ n2 ^ 2 := by
  intro q n2
  refine ⟨by simp only [q, n2]; ring, by simp only [q, n2]; ring, ?_⟩
  simp only [n2]
  nlinarith [sq_nonneg (x1 ^ 2 - x2 ^ 2)]

/-- k-means assignment-step monotonicity: reassigning every point `i ∈ S` to its
    nearest cluster center never increases total squared distortion. -/
theorem kmeans_assignment_monotonicity {α : Type*} (S : Finset α)
    (d1 d2 : α → ℚ) (assign : α → Bool) :
    (∑ i ∈ S, min (d1 i) (d2 i)) ≤
      ∑ i ∈ S, if assign i then d1 i else d2 i := by
  apply Finset.sum_le_sum
  intro i _
  cases assign i <;> simp

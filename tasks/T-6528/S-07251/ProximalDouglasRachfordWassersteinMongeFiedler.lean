import Mathlib.Tactic

/-!
# Proximal Operator, Douglas-Rachford, Wasserstein-1, Monge, and Fiedler Value

Five optimization, optimal-transport, and spectral-graph theorems:
1. Quadratic proximal optimality.
2. Douglas-Rachford reflection identity.
3. 1D Wasserstein-1 metric properties.
4. 2x2 Monge monotone transport optimality.
5. Fiedler Laplacian quadratic form nonnegativity.
-/

namespace ProximalDouglasRachfordWassersteinMongeFiedler

theorem prox_quad_min {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x u lam : K) (hlam : 0 < lam) :
    let opt := x / (1 + lam)
    (opt - x) ^ 2 + lam * opt ^ 2 ≤ (u - x) ^ 2 + lam * u ^ 2 := by
  dsimp only
  have hd : 0 < 1 + lam := by linarith
  have hdiff : ((u - x) ^ 2 + lam * u ^ 2) - ((x / (1 + lam) - x) ^ 2 + lam * (x / (1 + lam)) ^ 2) =
      (1 + lam) * (u - x / (1 + lam)) ^ 2 := by
    field_simp [hd.ne']; ring
  linarith [mul_nonneg hd.le (sq_nonneg (u - x / (1 + lam)))]

theorem dr_reflect_sum {K : Type*} [CommRing K] (p : K → K) (x : K) :
    let R (u : K) := 2 * p u - u
    R x + x = 2 * p x := by
  dsimp only; ring

theorem w1_metric_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y z : K) :
    0 ≤ |x - y| ∧ |x - y| = |y - x| ∧ |x - z| ≤ |x - y| + |y - z| :=
  ⟨abs_nonneg _, abs_sub_comm x y, abs_sub_le x y z⟩

theorem monge_monotone_opt {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x1 x2 y1 y2 : K) (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ (x1 - y2) ^ 2 + (x2 - y1) ^ 2 := by
  nlinarith

theorem fiedler_quad_nonneg {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w a b : ι → K) (hw : ∀ e ∈ s, 0 ≤ w e) (c : K) :
    0 ≤ ∑ e ∈ s, w e * (a e - b e) ^ 2 ∧
      ∑ e ∈ s, w e * (c - c) ^ 2 = 0 :=
  ⟨Finset.sum_nonneg (fun e he => mul_nonneg (hw e he) (sq_nonneg _)), by simp⟩

end ProximalDouglasRachfordWassersteinMongeFiedler

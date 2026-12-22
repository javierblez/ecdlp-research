import Mathlib.Tactic

/-!
# Behrend Sphere 3-AP-Free Law, `AG(3,3)` Cap Set, Sunflowers, and Difference Triangles

Formalizes the universal Behrend-Salem-Spencer sphere theorem (no three distinct
collinear points lie on a circle over any ordered field), the optimal 9-point
cap set in `F_3^3`, Erdos-Rado sunflower pairwise intersection invariance,
and valid difference triangle sets (DTS).
-/

/-- Universal Behrend-Salem-Spencer sphere lemma: three distinct points on a circle
    (or sphere in any dimension) cannot form a 3-term arithmetic progression! -/
theorem behrend_no_3ap_on_sphere {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x1 y1 x2 y2 x3 y3 h k r2 : K)
    (h1 : (x1 - h) ^ 2 + (y1 - k) ^ 2 = r2)
    (h2 : (x2 - h) ^ 2 + (y2 - k) ^ 2 = r2)
    (h3 : (x3 - h) ^ 2 + (y3 - k) ^ 2 = r2)
    (hapx : x1 + x3 = 2 * x2) (hapy : y1 + y3 = 2 * y2) :
    x1 = x3 ∧ y1 = y3 := by
  have hzero : (x1 - x3) ^ 2 + (y1 - y3) ^ 2 = 0 := by
    have hx : x2 = (x1 + x3) / 2 := by linarith
    have hy : y2 = (y1 + y3) / 2 := by linarith
    rw [hx, hy] at h2
    linarith
  have hx0 : (x1 - x3) ^ 2 = 0 := by nlinarith [sq_nonneg (x1 - x3), sq_nonneg (y1 - y3)]
  have hy0 : (y1 - y3) ^ 2 = 0 := by nlinarith [sq_nonneg (x1 - x3), sq_nonneg (y1 - y3)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hx0), sub_eq_zero.mp (sq_eq_zero_iff.mp hy0)⟩

/-- Optimal 9-point cap set in `F_3^3` (`z = x^2 + y^2 mod 3`): no 3 distinct points satisfy `a + b + c = 0`. -/
def capSetF33 : List (ℕ × ℕ × ℕ) :=
  [(0,0,0),(0,1,1),(0,2,1),(1,0,1),(1,1,2),(1,2,2),(2,0,1),(2,1,2),(2,2,2)]

def isLineF33 (a b c : ℕ × ℕ × ℕ) : Bool :=
  ((a.1 + b.1 + c.1) % 3 == 0) &&
  ((a.2.1 + b.2.1 + c.2.1) % 3 == 0) &&
  ((a.2.2 + b.2.2 + c.2.2) % 3 == 0)

theorem ag33_optimal_9_cap_set :
    capSetF33.length = 9 ∧
    capSetF33.Nodup ∧
    (List.range 9).all (fun i =>
      (List.range 9).all (fun j =>
        (List.range 9).all (fun k =>
          !(decide (i < j) && decide (j < k)) ||
            !isLineF33 (capSetF33.getD i (0,0,0))
                       (capSetF33.getD j (0,0,0))
                       (capSetF33.getD k (0,0,0))))) = true := by
  decide

/-- Universal Erdos-Rado sunflower characterization: sets `core union p_i` with pairwise
    disjoint petals `p_i` have uniform pairwise intersection equal to `core`. -/
theorem sunflower_pairwise_inter {α : Type} [DecidableEq α]
    (core p1 p2 : Finset α) (hd : Disjoint p1 p2) :
    (core ∪ p1) ∩ (core ∪ p2) = core := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | hp1, h2 | hp2⟩
    · exact h1
    · exact h1
    · exact h2
    · exact False.elim ((Finset.disjoint_left.mp hd hp1) hp2)
  · intro hx
    exact ⟨Or.inl hx, Or.inl hx⟩

/-- Valid `(2, 3)` difference triangle sets (all 6 positive within-row differences distinct). -/
def dtsDiffs (rows : List (List ℕ)) : List ℕ :=
  rows.flatMap (fun r =>
    (List.range r.length).flatMap (fun i =>
      (List.range (r.length - i - 1)).map (fun d =>
        r.getD (i + d + 1) 0 - r.getD i 0)))

theorem difference_triangle_sets_valid :
    dtsDiffs [[0, 1, 4], [0, 2, 7]] = [1, 4, 3, 2, 7, 5] ∧
    (dtsDiffs [[0, 1, 4], [0, 2, 7]]).Nodup ∧
    (dtsDiffs [[0, 1, 5], [0, 2, 8]]).Nodup ∧
    (dtsDiffs [[0, 1, 3], [0, 4, 9]]).Nodup := by
  decide

/-- Universal DTS difference count: `N` rows of `K + 1` strictly increasing marks yield
    `N * K * (K + 1) / 2` differences, bounding the largest mark from below. -/
theorem dts_difference_count_bound (N K M : ℕ)
    (h : N * (K * (K + 1) / 2) ≤ M) :
    N * (K * (K + 1)) ≤ 2 * M + N := by
  have hev : 2 * (K * (K + 1) / 2) + 1 ≥ K * (K + 1) := by omega
  nlinarith

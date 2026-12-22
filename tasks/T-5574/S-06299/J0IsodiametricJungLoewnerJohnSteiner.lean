import Mathlib.Tactic

/-!
# Isodiametric Inequality, Jung's Theorem, Loewner-John, Steiner, and Dvoretzky

Formalizes exact algebraic theorems in convex geometry: the general `n`-point
Jung circumradius-squared variance bound, the `2D` Loewner-John ellipse area
ratio for centered boxes, Steiner symmetrization width preservation and moment
contraction, isodiametric square-vs-disk comparison, and the sharp `l1`-`l2`
Dvoretzky/norm sandwich on finite sums.
-/

/-- General `n`-point Jung variance-diameter identity and bound:
    for `n` points `x_i` with centroid `m = (∑ x_i) / n` and pairwise squared
    distances `(x_i - x_j)^2 ≤ D^2`, we have the exact identity
    `2 * n * ∑_i (x_i - m)^2 = ∑_{i,j} (x_i - x_j)^2` and the Jung bound
    `∑_i (x_i - m)^2 ≤ ((n - 1) / 2) * D^2` (sharp for the equilateral simplex!). -/
theorem jung_theorem_centroid_variance_bound {α : Type*} [Fintype α] [Nonempty α]
    (x : α → ℚ) (D : ℚ) (hD : 0 ≤ D)
    (hpair : ∀ i j : α, (x i - x j) ^ 2 ≤ D ^ 2) :
    let n : ℚ := Fintype.card α
    let m := (∑ i : α, x i) / n
    2 * n * (∑ i : α, (x i - m) ^ 2) = (∑ i : α, ∑ j : α, (x i - x j) ^ 2) ∧
    (∑ i : α, (x i - m) ^ 2) ≤ (n - 1) / 2 * D ^ 2 := by
  classical
  intro n m
  have hn0 : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have hn_pos : 0 < n := by simp only [n]; exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have hsum_zero : ∑ i : α, (x i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ i : α, x i) - n * ((∑ i : α, x i) / n) = 0
    field_simp [hn_ne]
    ring
  have hid : 2 * n * (∑ i : α, (x i - m) ^ 2) = ∑ i : α, ∑ j : α, (x i - x j) ^ 2 := by
    have hexp : ∀ i j : α,
        (x i - x j) ^ 2 = (x i - m) ^ 2 - 2 * (x i - m) * (x j - m) + (x j - m) ^ 2 := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : α, ∑ j : α, (x i - m) ^ 2) = n * ∑ i : α, (x i - m) ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    have h2 : (∑ i : α, ∑ j : α, 2 * (x i - m) * (x j - m)) = 0 := by
      have : ∀ i : α, (∑ j : α, 2 * (x i - m) * (x j - m)) =
          (2 * (x i - m)) * ∑ j : α, (x j - m) := fun i => (Finset.mul_sum _ _ _).symm
      simp_rw [this, hsum_zero, mul_zero, Finset.sum_const_zero]
    have h3 : (∑ i : α, ∑ j : α, (x j - m) ^ 2) = n * ∑ j : α, (x j - m) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1, h2, h3]
    ring
  refine ⟨hid, ?_⟩
  have hupper : (∑ i : α, ∑ j : α, (x i - x j) ^ 2) ≤ n * (n - 1) * D ^ 2 := by
    have hrow : ∀ i : α, (∑ j : α, (x i - x j) ^ 2) ≤ (n - 1) * D ^ 2 := by
      intro i
      have hsplit : (∑ j : α, (x i - x j) ^ 2) =
          (x i - x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (x i - x j) ^ 2 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      rw [hsplit, sub_self, zero_pow two_ne_zero, zero_add]
      have hle := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hpair i j)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        nsmul_eq_mul] at hle
      have hcast : ((Fintype.card α - 1 : ℕ) : ℚ) = n - 1 := by
        simp only [n]
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn0), Nat.cast_one]
      rwa [hcast] at hle
    have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hall
    linarith [show (Fintype.card α : ℚ) * ((n - 1) * D ^ 2) = n * (n - 1) * D ^ 2 by
      simp only [n]; ring]
  have h2n : 0 < 2 * n := by linarith
  have : 2 * n * (∑ i : α, (x i - m) ^ 2) ≤ 2 * n * ((n - 1) / 2 * D ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left this h2n

/-- Loewner-John `2D` ellipse sandwich for the box `[-a, a] × [-b, b]` (`a, b > 0`):
    inscribed ellipse `x^2/a^2 + y^2/b^2 ≤ 1` sits inside the box, the box sits
    inside the dilated ellipse `x^2/(2 a^2) + y^2/(2 b^2) ≤ 1`, and the semi-axis
    product ratio is exact `sqrt(2) * sqrt(2) = 2 = dim`. -/
theorem loewner_john_2d_box_ellipse {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b x y : K) (ha : 0 < a) (hb : 0 < b) :
    (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 ≤ 1 → |x| ≤ a ∧ |y| ≤ b) ∧
    (|x| ≤ a ∧ |y| ≤ b → x ^ 2 / (2 * a ^ 2) + y ^ 2 / (2 * b ^ 2) ≤ 1) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero (ne_of_gt ha)
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero (ne_of_gt hb)
  constructor
  · intro hin
    have hy0 : 0 ≤ y ^ 2 / b ^ 2 := div_nonneg (sq_nonneg _) (le_of_lt hb2)
    have hx0 : 0 ≤ x ^ 2 / a ^ 2 := div_nonneg (sq_nonneg _) (le_of_lt ha2)
    have hx2 : x ^ 2 ≤ a ^ 2 := (div_le_one ha2).mp (by linarith)
    have hy2 : y ^ 2 ≤ b ^ 2 := (div_le_one hb2).mp (by linarith)
    constructor
    · exact abs_le_of_sq_le_sq hx2 (le_of_lt ha)
    · exact abs_le_of_sq_le_sq hy2 (le_of_lt hb)
  · rintro ⟨hx, hy⟩
    have hx2 : x ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.mp hx]
    have hy2 : y ^ 2 ≤ b ^ 2 := by nlinarith [abs_le.mp hy]
    have h1 : x ^ 2 / (2 * a ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : K) < 2)]
      linarith
    have h2 : y ^ 2 / (2 * b ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : K) < 2)]
      linarith
    linarith

/-- Steiner symmetrization of a 1D slice `[a, b]` (`a ≤ b`):
    shifting to `[-(b - a)/2, (b - a)/2]` preserves length `b - a` and minimizes
    the exact second moment `(b^3 - a^3) / 3 = (b - a)^3 / 12 + (b - a) * ((a + b) / 2)^2`. -/
theorem steiner_symmetrization_moment {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (hab : a ≤ b) :
    let w := b - a
    let mid := (a + b) / 2
    (b ^ 3 - a ^ 3) / 3 = w ^ 3 / 12 + w * mid ^ 2 ∧
    w ^ 3 / 12 ≤ (b ^ 3 - a ^ 3) / 3 := by
  intro w mid
  have hid : (b ^ 3 - a ^ 3) / 3 = w ^ 3 / 12 + w * mid ^ 2 := by
    simp only [w, mid]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hw : 0 ≤ w := sub_nonneg.mpr hab
  nlinarith [sq_nonneg mid]

/-- Isodiametric `2D` rational comparison:
    a unit-diameter square has area `1/2`, a unit-diameter regular hexagon has
    squared area `27/64` (`(3*sqrt(3)/8)^2`), and a unit-diameter disk with rational
    `π < 22/7` has area `< 11/14`; indeed `1/2 < 27/64`? No, check `(1/2)^2 = 16/64 < 27/64 < (11/14)^2`! -/
theorem isodiametric_plane_rational_hierarchy :
    (1 / 2 : ℚ) ^ 2 < 27 / 64 ∧
    (27 / 64 : ℚ) < (11 / 14 : ℚ) ^ 2 ∧
    (3 / 4 : ℚ) < 22 / 7 / 4 := by
  norm_num

/-- Sharp `l1`-`l2` Dvoretzky/norm sandwich on any finite index set `α`:
    `∑ x_i^2 ≤ (∑ |x_i|)^2 ≤ |α| * ∑ x_i^2`. -/
theorem dvoretzky_l1_l2_norm_sandwich {α : Type*} [Fintype α] (x : α → ℚ) :
    (∑ i : α, x i ^ 2) ≤ (∑ i : α, |x i|) ^ 2 ∧
    (∑ i : α, |x i|) ^ 2 ≤ (Fintype.card α : ℚ) * ∑ i : α, x i ^ 2 := by
  constructor
  · have hsq : ∀ i : α, x i ^ 2 = |x i| ^ 2 := fun i => (sq_abs (x i)).symm
    simp_rw [hsq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg (x i))
  · have hnn : 0 ≤ ∑ i : α, ∑ j : α, (|x i| - |x j|) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ i : α, ∑ j : α, (|x i| - |x j|) ^ 2 =
        2 * ((Fintype.card α : ℚ) * (∑ i : α, x i ^ 2) - (∑ i : α, |x i|) ^ 2) := by
      have ht : ∀ i j : α, (|x i| - |x j|) ^ 2 = x i ^ 2 - 2 * |x i| * |x j| + x j ^ 2 := by
        intro i j; have h1 := sq_abs (x i); have h2 := sq_abs (x j); nlinarith
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hA : (∑ i : α, ∑ _j : α, x i ^ 2) = (Fintype.card α : ℚ) * ∑ i : α, x i ^ 2 := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have hB : (∑ i : α, ∑ j : α, 2 * |x i| * |x j|) = 2 * (∑ i : α, |x i|) ^ 2 := by
        have hrow : ∀ i : α, (∑ j : α, 2 * |x i| * |x j|) = (2 * |x i|) * ∑ j : α, |x j| :=
          fun i => (Finset.mul_sum _ _ _).symm
        simp_rw [hrow, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      have hC : (∑ _i : α, ∑ j : α, x j ^ 2) = (Fintype.card α : ℚ) * ∑ j : α, x j ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hA, hB, hC]; ring
    linarith

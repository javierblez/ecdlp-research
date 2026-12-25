import Mathlib.Tactic

namespace ECDLP.T9293.CMBetaOrbit

section PrimitiveCubeRoot

variable {F : Type*} [Field F]

/-- Over a field `F` with `char(F) ≠ 3` (expressed as `(3 : F) ≠ 0`),
`β` is a primitive cube root of unity (`β^3 = 1` and `β ≠ 1`) iff `β^2 + β + 1 = 0`. -/
theorem primitive_cube_root_iff {beta : F} (hchar3 : (3 : F) ≠ 0) :
    beta ^ 2 + beta + 1 = 0 ↔ beta ^ 3 = 1 ∧ beta ≠ 1 := by
  constructor
  · intro h
    refine ⟨by linear_combination (beta - 1) * h, ?_⟩
    intro h1
    rw [h1] at h
    have h3 : (3 : F) = 0 := by linear_combination h
    exact hchar3 h3
  · rintro ⟨h3, hne⟩
    have hfac : (beta - 1) * (beta ^ 2 + beta + 1) = 0 := by
      linear_combination h3
    have hsub : beta - 1 ≠ 0 := sub_ne_zero.mpr hne
    exact (mul_eq_zero.mp hfac).resolve_left hsub

/-- Any primitive cube root of unity (`β^3 = 1`, `β ≠ 1`) is nonzero and its powers
`1, β, β^2` are pairwise distinct. -/
theorem beta_powers_distinct {beta : F} (h3 : beta ^ 3 = 1) (hne : beta ≠ 1) :
    beta ≠ 0 ∧ beta ^ 2 ≠ 1 ∧ beta ^ 2 ≠ beta := by
  have hb0 : beta ≠ 0 := by
    intro h0
    rw [h0] at h3
    simp at h3
  have hb2_ne_1 : beta ^ 2 ≠ 1 := by
    intro h2
    have h1 : beta = 1 := by
      calc
        beta = beta * 1 := (mul_one beta).symm
        _ = beta * beta ^ 2 := by rw [h2]
        _ = beta ^ 3 := by ring
        _ = 1 := h3
    exact hne h1
  have hb2_ne_b : beta ^ 2 ≠ beta := by
    intro h2
    have hfac : beta * (beta - 1) = 0 := by
      linear_combination h2
    have hsub : beta - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hb0
    exact hne (sub_eq_zero.mp hsub)
  exact ⟨hb0, hb2_ne_1, hb2_ne_b⟩

/-- Exact cubic factorization `y^3 - x^3 = (y - x) * (y - β * x) * (y - β^2 * x)`
for any primitive cube root of unity `β` (`β^3 = 1`, `β ≠ 1`). -/
theorem cube_sub_factor {beta : F} (h3 : beta ^ 3 = 1) (hne : beta ≠ 1) (x y : F) :
    y ^ 3 - x ^ 3 = (y - x) * (y - beta * x) * (y - beta ^ 2 * x) := by
  have hfac : (beta - 1) * (beta ^ 2 + beta + 1) = 0 := by linear_combination h3
  have hcycl : beta ^ 2 + beta + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  linear_combination (x * y ^ 2 - beta * x ^ 2 * y) * hcycl + x ^ 3 * h3

end PrimitiveCubeRoot

section CMEndomorphismAndOrbits

variable {F : Type*} [Field F]

/-- Affine equation `y^2 = x^3 + b` for a `j = 0` elliptic curve over `F`. -/
def onJ0Curve (b : F) (P : F × F) : Prop :=
  P.2 ^ 2 = P.1 ^ 3 + b

/-- The order-3 CM endomorphism `φ(x, y) = (β * x, y)` on `y^2 = x^3 + b`. -/
def phi (beta : F) (P : F × F) : F × F :=
  (beta * P.1, P.2)

/-- `φ(x, y) = (β * x, y)` preserves `y^2 = x^3 + b` whenever `β^3 = 1`. -/
theorem phi_preserves_curve {beta b : F} (h3 : beta ^ 3 = 1) {P : F × F}
    (hP : onJ0Curve b P) : onJ0Curve b (phi beta P) := by
  unfold onJ0Curve phi at *
  dsimp only
  calc
    P.2 ^ 2 = P.1 ^ 3 + b := hP
    _ = 1 * P.1 ^ 3 + b := by ring
    _ = beta ^ 3 * P.1 ^ 3 + b := by rw [h3]
    _ = (beta * P.1) ^ 3 + b := by ring

/-- Exact curve-preservation equivalence `onJ0Curve b (φ P) ↔ onJ0Curve b P`. -/
theorem phi_preserves_curve_iff {beta b : F} (h3 : beta ^ 3 = 1) (P : F × F) :
    onJ0Curve b (phi beta P) ↔ onJ0Curve b P := by
  unfold onJ0Curve phi
  dsimp only
  have hcube : (beta * P.1) ^ 3 = P.1 ^ 3 := by
    calc
      (beta * P.1) ^ 3 = beta ^ 3 * P.1 ^ 3 := by ring
      _ = 1 * P.1 ^ 3 := by rw [h3]
      _ = P.1 ^ 3 := by ring
  rw [hcube]

/-- Exact order-3 identity: `φ(φ(φ(P))) = P` whenever `β^3 = 1`. -/
theorem phi_order_three {beta : F} (h3 : beta ^ 3 = 1) (P : F × F) :
    phi beta (phi beta (phi beta P)) = P := by
  rcases P with ⟨x, y⟩
  unfold phi
  dsimp only
  apply Prod.ext
  · calc
      beta * (beta * (beta * x)) = beta ^ 3 * x := by ring
      _ = 1 * x := by rw [h3]
      _ = x := one_mul x
  · rfl

/-- Fixed points of `φ` (and of `φ^2`) are precisely the `x = 0` (`3`-torsion) points. -/
theorem phi_fixed_iff {beta : F} (hne : beta ≠ 1) (P : F × F) :
    phi beta P = P ↔ P.1 = 0 := by
  rcases P with ⟨x, y⟩
  unfold phi
  simp only [Prod.mk.injEq, and_true]
  constructor
  · intro h
    have hfac : (beta - 1) * x = 0 := by linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  · intro hx
    rw [hx, mul_zero]

theorem phi_sq_fixed_iff {beta : F} (h3 : beta ^ 3 = 1) (hne : beta ≠ 1) (P : F × F) :
    phi beta (phi beta P) = P ↔ P.1 = 0 := by
  rcases P with ⟨x, y⟩
  unfold phi
  simp only [Prod.mk.injEq, and_true]
  have hdist := beta_powers_distinct h3 hne
  constructor
  · intro h
    have hfac : (beta ^ 2 - 1) * x = 0 := by linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hdist.2.1)
  · intro hx
    rw [hx, mul_zero, mul_zero]

/-- In `char(F) ≠ 2`, any non-singular curve `y^2 = x^3 + b` (`b ≠ 0`) has distinct
negatives `(0, y) ≠ (0, -y)` at the `x = 0` 3-torsion fixed points of `φ`. -/
theorem three_torsion_neg_distinct {b y : F} (hchar2 : (2 : F) ≠ 0) (hb : b ≠ 0)
    (hP : onJ0Curve b (0, y)) : y ≠ 0 ∧ -y ≠ y := by
  unfold onJ0Curve at hP
  dsimp only at hP
  have hy2 : y ^ 2 = b := by simpa using hP
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy2
    exact hb (by simpa using hy2.symm)
  have hny : -y ≠ y := by
    intro h
    have h2y : (2 : F) * y = 0 := by linear_combination -h
    exact hy0 ((mul_eq_zero.mp h2y).resolve_left hchar2)
  exact ⟨hy0, hny⟩

end CMEndomorphismAndOrbits

section XOrbitPartition

variable {F : Type*} [Field F] [DecidableEq F]

/-- The `⟨φ⟩`-orbit of an `x`-coordinate: `{x, β * x, β^2 * x}`. -/
def xOrbit (beta x : F) : Finset F :=
  {x, beta * x, beta ^ 2 * x}

/-- Every element of `xOrbit β x` has the same cube `x^3` (the `x^3`-symmetry). -/
theorem xOrbit_cube_invariant {beta : F} (h3 : beta ^ 3 = 1) (x : F) :
    ∀ u ∈ xOrbit beta x, u ^ 3 = x ^ 3 := by
  intro u hu
  unfold xOrbit at hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · rfl
  · calc
      (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = 1 * x ^ 3 := by rw [h3]
      _ = x ^ 3 := one_mul _
  · calc
      (beta ^ 2 * x) ^ 3 = (beta ^ 3) ^ 2 * x ^ 3 := by ring
      _ = 1 ^ 2 * x ^ 3 := by rw [h3]
      _ = x ^ 3 := by ring

/-- Exact membership characterization: `y ∈ xOrbit β x ↔ y^3 = x^3`. -/
theorem mem_xOrbit_iff_cube_eq {beta : F} (h3 : beta ^ 3 = 1) (hne : beta ≠ 1) (x y : F) :
    y ∈ xOrbit beta x ↔ y ^ 3 = x ^ 3 := by
  constructor
  · exact fun hy => xOrbit_cube_invariant h3 x y hy
  · intro hcube
    have hsub : y ^ 3 - x ^ 3 = 0 := sub_eq_zero.mpr hcube
    rw [cube_sub_factor h3 hne x y] at hsub
    have h1 := mul_eq_zero.mp hsub
    unfold xOrbit
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with h12 | h3f
    · rcases mul_eq_zero.mp h12 with h1f | h2f
      · exact Or.inl (sub_eq_zero.mp h1f)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2f))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3f))

/-- The `x`-orbits form an exact partition of `F` indexed by `x^3`:
two orbits are equal iff their cubes match, and otherwise they are disjoint. -/
theorem xOrbit_eq_iff_cube_eq {beta : F} (h3 : beta ^ 3 = 1) (hne : beta ≠ 1) (x y : F) :
    xOrbit beta x = xOrbit beta y ↔ x ^ 3 = y ^ 3 := by
  constructor
  · intro heq
    have hx : x ∈ xOrbit beta y := by
      rw [← heq]
      unfold xOrbit
      simp
    exact (mem_xOrbit_iff_cube_eq h3 hne y x).mp hx
  · intro hcube
    ext z
    rw [mem_xOrbit_iff_cube_eq h3 hne x z, mem_xOrbit_iff_cube_eq h3 hne y z, hcube]

theorem xOrbit_partition_disjoint_or_eq {beta : F} (h3 : beta ^ 3 = 1) (hne : beta ≠ 1)
    (x y : F) :
    xOrbit beta x = xOrbit beta y ∨ Disjoint (xOrbit beta x) (xOrbit beta y) := by
  by_cases hcube : x ^ 3 = y ^ 3
  · exact Or.inl ((xOrbit_eq_iff_cube_eq h3 hne x y).mpr hcube)
  · right
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have h1 : z ^ 3 = x ^ 3 := (mem_xOrbit_iff_cube_eq h3 hne x z).mp hzx
    have h2 : z ^ 3 = y ^ 3 := (mem_xOrbit_iff_cube_eq h3 hne y z).mp hzy
    exact hcube (h1.symm.trans h2)

/-- For every `x ≠ 0`, the orbit `{x, β * x, β^2 * x}` has exact cardinality `3`. -/
theorem xOrbit_card_eq_three {beta : F} (h3 : beta ^ 3 = 1) (hne : beta ≠ 1)
    {x : F} (hx : x ≠ 0) :
    (xOrbit beta x).card = 3 := by
  have hdist := beta_powers_distinct h3 hne
  have h12 : x ≠ beta * x := by
    intro h
    have hfac : (beta - 1) * x = 0 := by linear_combination -h
    exact hx ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
  have h13 : x ≠ beta ^ 2 * x := by
    intro h
    have hfac : (beta ^ 2 - 1) * x = 0 := by linear_combination -h
    exact hx ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hdist.2.1))
  have h23 : beta * x ≠ beta ^ 2 * x := by
    intro h
    have hfac : (beta ^ 2 - beta) * x = 0 := by linear_combination -h
    exact hx ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hdist.2.2))
  unfold xOrbit
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

/-- At the `3`-torsion case `x = 0`, the orbit collapses to `{0}` of cardinality `1`. -/
theorem xOrbit_card_eq_one_zero (beta : F) :
    (xOrbit beta 0).card = 1 := by
  unfold xOrbit
  simp

/-- Complete orbit-size dichotomy: `(xOrbit β x).card = 3` iff `x ≠ 0`, and `= 1` iff `x = 0`. -/
theorem xOrbit_card_dichotomy {beta : F} (h3 : beta ^ 3 = 1) (hne : beta ≠ 1) (x : F) :
    (x = 0 ∧ (xOrbit beta x).card = 1) ∨ (x ≠ 0 ∧ (xOrbit beta x).card = 3) := by
  by_cases hx : x = 0
  · exact Or.inl ⟨hx, by rw [hx]; exact xOrbit_card_eq_one_zero beta⟩
  · exact Or.inr ⟨hx, xOrbit_card_eq_three h3 hne hx⟩

/-- Bundled main theorem matching all requirements of T-9293 over any field `F` with
`char(F) ≠ 2, 3` and primitive cube root `β` (`β^3 = 1`, `β ≠ 1`). -/
theorem cm_beta_order3_and_orbit_partition
    {beta b : F} (_hchar2 : (2 : F) ≠ 0) (hchar3 : (3 : F) ≠ 0)
    (h3 : beta ^ 3 = 1) (hne : beta ≠ 1) :
    beta ^ 2 + beta + 1 = 0 ∧
    (∀ P : F × F, onJ0Curve b P → onJ0Curve b (phi beta P)) ∧
    (∀ P : F × F, phi beta (phi beta (phi beta P)) = P) ∧
    (∀ x : F, x ≠ 0 → (xOrbit beta x).card = 3) ∧
    (xOrbit beta 0).card = 1 ∧
    (∀ x y : F, xOrbit beta x = xOrbit beta y ∨ Disjoint (xOrbit beta x) (xOrbit beta y)) :=
  ⟨(primitive_cube_root_iff hchar3).mpr ⟨h3, hne⟩,
   fun _ hP => phi_preserves_curve h3 hP,
   fun P => phi_order_three h3 P,
   fun _ hx => xOrbit_card_eq_three h3 hne hx,
   xOrbit_card_eq_one_zero beta,
   fun x y => xOrbit_partition_disjoint_or_eq h3 hne x y⟩

end XOrbitPartition

end ECDLP.T9293.CMBetaOrbit

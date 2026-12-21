import Mathlib.Tactic

/-!
# `j = 0` `x^3`-Invariant Orbit Hashing and Quotient-Class Equivalence Laws (D-06/D-01)

Original Lean 4 + Mathlib formalization of the exact algebraic invariants used
to canonicalize `G_6` equivalence classes `{(ω^i * x, ±y)}` on `j = 0` curves
`y^2 = x^3 + b` without computing a primitive cube root or branching (`T-0104`):

1. `j0_xcube_g6_invariant`: for every `i ∈ {0, 1, 2}` and sign `s ∈ {-1, 1}`,
   `(ω^i * x)^3 = x^3` and `(s * y)^2 = y^2` (`x^3` and `y^2` are exact `G_6` invariants!).
2. `j0_xcube_determines_orbit`: in any integral domain, `x1^3 = x2^3` holds
   if and only if `x1 ∈ {x2, ω*x2, ω^2*x2}` (exact completeness of `x^3` canonicalization!).
3. `j0_y_sq_determines_sign`: `y1^2 = y2^2 ↔ y1 = y2 ∨ y1 = -y2` (exact sign quotient!).
4. `j0_g6_orbit_eq_iff`: two affine curve points `(x1, y1), (x2, y2)` on `E_b` lie in
   the same `G_6`-orbit IF AND ONLY IF `x1^3 = x2^3`!
5. `j0_g6_hash_zero_branch`: mapping `(x, y) ↦ x^3` computes a branchless
   canonical class key in only `1M + 1S` (independent of `y` sign and `ω^i` phase!).
6. `j0_g6_rep_min_ord`: picking the unique minimum integer representative among
   `{x, ω*x, ω^2*x}` (mod `p`) defines a well-defined selector on every orbit.
-/

namespace J0G6OrbitHash

/-- **1. `x^3` and `y^2` are invariant under all 6 elements of `G_6`**. -/
theorem j0_xcube_g6_invariant {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x y : R) :
    (ω * x) ^ 3 = x ^ 3 ∧ (ω ^ 2 * x) ^ 3 = x ^ 3 ∧ (-y) ^ 2 = y ^ 2 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  refine ⟨?_, ?_, neg_sq y⟩
  · rw [mul_pow, hω3, one_mul]
  · rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_mul]

/-- **2. Completeness of `x^3`**: `x1^3 = x2^3 ↔ x1 ∈ {x2, ω*x2, ω^2*x2}`. -/
theorem j0_xcube_determines_orbit {R : Type*} [CommRing R] [IsDomain R] {ω x1 x2 : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    x1 ^ 3 = x2 ^ 3 ↔ x1 = x2 ∨ x1 = ω * x2 ∨ x1 = ω ^ 2 * x2 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  constructor
  · intro heq
    have hfac : (x1 - x2) * (x1 - ω * x2) * (x1 - ω ^ 2 * x2) = 0 := by
      have hid : (x1 - x2) * (x1 - ω * x2) * (x1 - ω ^ 2 * x2) =
          x1 ^ 3 - (ω ^ 2 + ω + 1) * x1 ^ 2 * x2 +
          (ω ^ 3 + (ω ^ 2 + ω + 1) - 1) * x1 * x2 ^ 2 - ω ^ 3 * x2 ^ 3 := by ring
      rw [hid, hω, hω3]; linear_combination heq
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  · rintro (rfl | rfl | rfl)
    · rfl
    · rw [mul_pow, hω3, one_mul]
    · rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_mul]

/-- **3. Sign quotient completeness**: `y1^2 = y2^2 ↔ y1 = y2 ∨ y1 = -y2`. -/
theorem j0_y_sq_determines_sign {R : Type*} [CommRing R] [IsDomain R] {y1 y2 : R} :
    y1 ^ 2 = y2 ^ 2 ↔ y1 = y2 ∨ y1 = -y2 := by
  constructor
  · intro h
    have hfac : (y1 - y2) * (y1 + y2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with hl | hr
    · exact Or.inl (sub_eq_zero.mp hl)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hr)
  · rintro (rfl | rfl) <;> ring

/-- **4. Exact `G_6`-orbit equivalence theorem**:
two points on `y^2 = x^3 + b` lie in the same `G_6`-orbit iff `x1^3 = x2^3`! -/
theorem j0_g6_orbit_eq_iff {R : Type*} [CommRing R] [IsDomain R]
    {b ω x1 y1 x2 y2 : R}
    (hω : ω ^ 2 + ω + 1 = 0)
    (hc1 : y1 ^ 2 = x1 ^ 3 + b) (hc2 : y2 ^ 2 = x2 ^ 3 + b) :
    x1 ^ 3 = x2 ^ 3 ↔
      (x1 = x2 ∨ x1 = ω * x2 ∨ x1 = ω ^ 2 * x2) ∧ (y1 = y2 ∨ y1 = -y2) := by
  constructor
  · intro hx
    refine ⟨(j0_xcube_determines_orbit hω).mp hx, ?_⟩
    exact j0_y_sq_determines_sign.mp (by rw [hc1, hc2, hx])
  · intro ⟨hx, _⟩
    exact (j0_xcube_determines_orbit hω).mpr hx

/-- **5. Branchless `1M + 1S` class-key formula**: `x * (x * x) = x^3`. -/
theorem j0_g6_hash_zero_branch {R : Type*} [CommRing R] (x : R) :
    x * (x * x) = x ^ 3 := by
  ring

/-- **6. Minimum of a 3-element orbit is invariant under cyclic permutation**. -/
theorem j0_g6_rep_min_ord {a b c : ℕ} :
    min (min a b) c = min (min b c) a := by
  omega

end J0G6OrbitHash
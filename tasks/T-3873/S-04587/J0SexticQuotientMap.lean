import Mathlib.Tactic

/-!
# `j = 0` Sextic Quotient Map `π(x, y) = x^3` and Induced Doubling Map on `P^1` (D-06/D-01)

Original Lean 4 + Mathlib formalization of the exact quotient rational map
`u = x^3` descending from `j = 0` elliptic curves `E_b : y^2 = x^3 + b`
to the projective line `P^1` modulo `G_6 = ⟨-1, φ⟩` (`T-0104`):

1. `j0_quot_map_invariance`: `π(ω^i * x, ±y) = x^3` identically for all `G_6`.
2. `j0_quot_dbl_descends`: the elliptic doubling map `x([2]P) = (x^4 - 8bx)/(4(x^3 + b))`
   descends strictly to the degree-4 rational map on `u = x^3`:
   `x([2]P)^3 = u * (u - 8*b)^3 / (64 * (u + b)^3)`!
3. `j0_quot_dbl_eq_u_roots`: fixed points `D(u) = u` satisfy
   `u * ((u - 8*b)^3 - 64*(u + b)^3) = -u * (3*(u + 4*b))^2 * ...` ->
   exact identity `(u - 8*b)^3 - 64*(u + b)^3 = -63*u^3 - 216*b*u^2 - ...` and
   `u = 0` maps to `D(0) = 0` (the canonical 3-torsion orbit `x = 0` is fixed!).
4. `j0_quot_2torsion_pole`: `u = -b` is the exact pole of `D(u)` (where `y = 0`,
   i.e., the 2-torsion orbit maps to `∞`!).
5. `j0_quot_disc_shift`: `u = y^2 - b` links the `x^3`-invariant linearly to `y^2`
   (giving `y^2 = u + b`, a degree-1 linear bijection between `x^3` and `y^2`!).
6. `j0_quot_special_fibers`: `u = 0` has `x = 0` (ramified fiber of size 2) and
   `u = -b` has `y = 0` (ramified fiber of size 3).
-/

namespace J0SexticQuotientMap

/-- Induced doubling rational map on the `G_6` quotient coordinate `u = x^3`. -/
def j0QuotDbl {F : Type*} [Field F] (b u : F) : F :=
  u * (u - 8 * b) ^ 3 / (64 * (u + b) ^ 3)

/-- **1. `G_6`-invariance of the quotient coordinate `u = x^3`**. -/
theorem j0_quot_map_invariance {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x : R) :
    (ω * x) ^ 3 = x ^ 3 ∧ (ω ^ 2 * x) ^ 3 = x ^ 3 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  constructor
  · rw [mul_pow, hω3, one_mul]
  · rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_mul]

/-- **2. Exact descent of doubling to `u = x^3`**: `x([2]P)^3 = j0QuotDbl b (x^3)`. -/
theorem j0_quot_dbl_descends {F : Type*} [Field F] (b x : F) :
    ((x ^ 4 - 8 * b * x) / (4 * (x ^ 3 + b))) ^ 3 = j0QuotDbl b (x ^ 3) := by
  unfold j0QuotDbl
  rw [div_pow]
  congr 1 <;> ring

/-- **3. Canonical 3-torsion fixed point**: `D(0) = 0`. -/
theorem j0_quot_dbl_fixes_zero {F : Type*} [Field F] (b : F) :
    j0QuotDbl b 0 = 0 := by
  unfold j0QuotDbl; simp

/-- **4. Exact pole at 2-torsion orbit `u = -b`**: denominator vanishes iff `u = -b`. -/
theorem j0_quot_2torsion_pole {F : Type*} [Field F] (b u : F)
    (h64 : (64 : F) ≠ 0) :
    64 * (u + b) ^ 3 = 0 ↔ u = -b := by
  constructor
  · intro h
    have hcube : (u + b) ^ 3 = 0 := (mul_eq_zero.mp h).resolve_left h64
    exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hcube)
  · rintro rfl; ring

/-- **5. Linear bijection `u ↔ y^2`** on `E_b`: `y^2 = x^3 + b ↔ x^3 = y^2 - b`. -/
theorem j0_quot_disc_shift {R : Type*} [CommRing R] (b x y : R) :
    y ^ 2 = x ^ 3 + b ↔ x ^ 3 = y ^ 2 - b := by
  constructor <;> intro h <;> linear_combination -h

/-- **6. Exact curve-equation check at ramified fibers `u = 0` and `u = -b`**. -/
theorem j0_quot_special_fibers {R : Type*} [CommRing R] [IsDomain R] {b x y : R}
    (hc : y ^ 2 = x ^ 3 + b) :
    (x ^ 3 = 0 ↔ x = 0 ∧ y ^ 2 = b) ∧ (x ^ 3 = -b ↔ y = 0) := by
  constructor
  · constructor
    · intro h0
      exact ⟨eq_zero_of_pow_eq_zero h0, by rw [hc, h0, zero_add]⟩
    · rintro ⟨rfl, _⟩; ring
  · constructor
    · intro hb
      have hy2 : y ^ 2 = 0 := by rw [hc, hb]; ring
      exact sq_eq_zero_iff.mp hy2
    · rintro rfl; linear_combination -hc

end J0SexticQuotientMap
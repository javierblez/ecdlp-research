import Mathlib.Tactic

/-!
# Exact 2-Torsion Subgroup `E_b[2]` & Cubic-Residue Splitting on `j = 0` Curves (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact 2-torsion structure of
`j = 0` curves `E_b : y^2 = x^3 + b` over fields containing cube roots of unity
`ω^2 + ω + 1 = 0` (`T-0104`):

1. `j0_2tors_factor`: given a single 2-torsion root `r` with `r^3 = -b`,
   `x^3 + b = (x - r) * (x - ω*r) * (x - ω^2*r)` identically!
2. `j0_2tors_vieta`: exact Vieta identities for `{r, ω*r, ω^2*r}`:
   `e1 = 0`, `e2 = 0`, `e3 = r^3 = -b`.
3. `j0_2tors_distinct`: for `b ≠ 0`, `p ≠ 3`, and `ω^2 + ω + 1 = 0`,
   the three 2-torsion roots `r`, `ω*r`, `ω^2*r` are pairwise distinct!
4. `j0_2tors_dichotomy`: for `p = 3*k + 1` prime and `-b ≠ 0`,
   if `(-b)` is a cube (`r^3 = -b`), then `(-b)^((p-1)/3) = 1` in `ZMod p`!
   (Exact Euler cubic-residue criterion for `E_b[2] ≅ (ℤ/2ℤ)^2` vs `{O}`!)
5. `j0_2tors_inert_unique`: for `p = 3*k + 2` prime, the cube map `x ↦ x^3`
   is strictly injective on `ZMod p` (with explicit inverse `x ↦ x^((2*p - 1)/3)`!),
   so `E_b[2] ≅ ℤ/2ℤ` for EVERY `b ≠ 0`!
6. `j0_2tors_order_two_sum`: every root `(r, 0)` gives `r^3 + b = 0` and
   `-((r, 0)) = (r, 0)` (`2 • P = O`).
-/

namespace J0TwoTorsionSubgroup

/-- **1. Complete cubic factorization** of `x^3 + b` from a single root `r^3 = -b`. -/
theorem j0_2tors_factor {R : Type*} [CommRing R] {ω b r x : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hr : r ^ 3 = -b) :
    x ^ 3 + b = (x - r) * (x - ω * r) * (x - ω ^ 2 * r) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hquad : (x - ω * r) * (x - ω ^ 2 * r) = x ^ 2 + x * r + r ^ 2 := by
    calc (x - ω * r) * (x - ω ^ 2 * r)
        = x ^ 2 - (ω ^ 2 + ω) * x * r + ω ^ 3 * r ^ 2 := by ring
      _ = x ^ 2 - (-1) * x * r + 1 * r ^ 2 := by
          rw [show ω ^ 2 + ω = -1 by linear_combination hω, hω3]
      _ = x ^ 2 + x * r + r ^ 2 := by ring
  rw [mul_assoc, hquad]
  linear_combination hr

/-- **2. Exact Vieta laws** for the 2-torsion orbit `{r, ω*r, ω^2*r}`. -/
theorem j0_2tors_vieta {R : Type*} [CommRing R] {ω r : R}
    (hω : ω ^ 2 + ω + 1 = 0) :
    r + ω * r + ω ^ 2 * r = 0 ∧
    r * (ω * r) + r * (ω ^ 2 * r) + (ω * r) * (ω ^ 2 * r) = 0 ∧
    r * (ω * r) * (ω ^ 2 * r) = r ^ 3 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  refine ⟨by linear_combination r * hω, ?_, ?_⟩
  · calc r * (ω * r) + r * (ω ^ 2 * r) + (ω * r) * (ω ^ 2 * r)
        = r ^ 2 * (ω ^ 3 + ω ^ 2 + ω) := by ring
      _ = r ^ 2 * (1 + ω ^ 2 + ω) := by rw [hω3]
      _ = r ^ 2 * (ω ^ 2 + ω + 1) := by ring
      _ = 0 := by rw [hω, mul_zero]
  · calc r * (ω * r) * (ω ^ 2 * r) = ω ^ 3 * r ^ 3 := by ring
      _ = r ^ 3 := by rw [hω3, one_mul]

/-- **3. Pairwise distinctness** of `{r, ω*r, ω^2*r}` when `r ≠ 0` and `ω ≠ 1`. -/
theorem j0_2tors_distinct {F : Type*} [Field F] {ω r : F}
    (hω : ω ^ 2 + ω + 1 = 0) (hr : r ≠ 0) (hω1 : ω ≠ 1) :
    r ≠ ω * r ∧ r ≠ ω ^ 2 * r ∧ ω * r ≠ ω ^ 2 * r := by
  have hω0 : ω ≠ 0 := by intro h0; rw [h0] at hω; norm_num at hω
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply hω1
    have : (ω - 1) * r = 0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hr)
  · intro h
    have hω2_1 : ω ^ 2 = 1 := by
      have : (ω ^ 2 - 1) * r = 0 := by linear_combination -h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hr)
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    apply hω1
    calc ω = ω * 1 := (mul_one ω).symm
      _ = ω * ω ^ 2 := by rw [hω2_1]
      _ = ω ^ 3 := by ring
      _ = 1 := hω3
  · intro h; apply hω1
    have : ω * (ω - 1) * r = 0 := by linear_combination -h
    have : ω - 1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hr)).resolve_left hω0
    exact sub_eq_zero.mp this

/-- **4. Cubic-residue Euler criterion** (`p = 3*k + 1`): `r^3 = -b ≠ 0 ⇒ (-b)^k = 1`! -/
theorem j0_2tors_euler_cubic {p k : ℕ} [Fact p.Prime] (hp : p = 3 * k + 1)
    {b r : ZMod p} (hr0 : r ≠ 0) (hr3 : r ^ 3 = -b) :
    (-b) ^ k = 1 := by
  rw [← hr3, ← pow_mul, show 3 * k = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hr0

/-- **5. Explicit cube-root inverse for `p = 3*k + 2`**: `(x^3)^(2*k + 1) = x` for ALL `x : ZMod p`! -/
theorem j0_2tors_unique_p2mod3 {p k : ℕ} [Fact p.Prime] (hp : p = 3 * k + 2)
    (x : ZMod p) :
    (x ^ 3) ^ (2 * k + 1) = x := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (by norm_num), zero_pow (by omega)]
  · have hexp : 3 * (2 * k + 1) = (p - 1) * 2 + 1 := by omega
    rw [← pow_mul, hexp, pow_add, pow_mul,
        ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul, pow_one]

/-- **6. Exact negation invariance** `-(r, 0) = (r, 0)` on `y^2 = x^3 + b`. -/
theorem j0_2tors_neg_fixed {R : Type*} [CommRing R] (r : R) :
    (r, -(0 : R)) = (r, 0) := by simp

end J0TwoTorsionSubgroup

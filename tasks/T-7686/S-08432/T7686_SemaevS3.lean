import Mathlib

/-!
# T-7686: Semaev S3 Factorization and Point-Sum Vanishing Criteria on Short Weierstrass Curves

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) of the evaluated three-variable Semaev polynomial `S3eval` on short Weierstrass
curves `y^2 = x^3 + a * x + b` over any field `F`:

1. `S3eval_factor_distinct`: for curve points `(u, y1)`, `(v, y2)` with `u ≠ v`,
   `S3eval a b u v w = (u - v)^2 * (w - xPlus u y1 v y2) * (w - xMinus u y1 v y2)`.
2. `S3eval_xPlus_eq_zero` & `S3eval_xMinus_eq_zero`: both `P + Q` and `P - Q` x-coordinates
   make `S3eval` vanish.
3. `S3eval_factor_double`, `S3eval_xDouble_eq_zero`, and `S3eval_double_eq_zero_iff`:
   when `(2 : F) ≠ 0` and `y ≠ 0`, `S3eval a b x x w = -(4 * y^2) * (w - xDouble a x y)`,
   hence `xDouble a x y = ((3 * x^2 + a) / (2 * y))^2 - 2 * x` is the unique root of
   `S3eval a b x x w = 0`.
4. `S3eval_eq_zero_iff`: exact zero criterion for distinct-x points (`u ≠ v`):
   `S3eval a b u v w = 0 ↔ w = xPlus u y1 v y2 ∨ w = xMinus u y1 v y2`.
5. `S3eval_symm_uv` & `S3eval_symm_vw`: total `S_3` permutation symmetry.

Scope: pure algebraic curve identity formalization; no named curves and no security/attack claim.
-/

namespace ECDLP.SemaevS3

/-- Evaluated three-variable Semaev polynomial `S_3(a, b; u, v, w)` for `y^2 = x^3 + a*x + b`. -/
def S3eval {R : Type*} [CommRing R] (a b u v w : R) : R :=
  (u - v) ^ 2 * w ^ 2
    - 2 * ((u + v) * (u * v + a) + 2 * b) * w
    + ((u * v - a) ^ 2 - 4 * b * (u + v))

/-- Affine addition x-coordinate `x(P + Q)` for `P = (u, y1)`, `Q = (v, y2)` with `u ≠ v`. -/
def xPlus {F : Type*} [Field F] (u y1 v y2 : F) : F :=
  ((y2 - y1) / (v - u)) ^ 2 - u - v

/-- Affine difference x-coordinate `x(P - Q)` for `P = (u, y1)`, `Q = (v, y2)` with `u ≠ v`. -/
def xMinus {F : Type*} [Field F] (u y1 v y2 : F) : F :=
  ((-y2 - y1) / (v - u)) ^ 2 - u - v

/-- Affine tangent/doubling x-coordinate `x([2]P)` for `P = (x, y)` with `2 * y ≠ 0`. -/
def xDouble {F : Type*} [Field F] (a x y : F) : F :=
  ((3 * x ^ 2 + a) / (2 * y)) ^ 2 - 2 * x

/-- Symmetry of `S3eval` in `(u, v)`. -/
theorem S3eval_symm_uv {R : Type*} [CommRing R] (a b u v w : R) :
    S3eval a b u v w = S3eval a b v u w := by
  unfold S3eval; ring

/-- Symmetry of `S3eval` in `(v, w)`. -/
theorem S3eval_symm_vw {R : Type*} [CommRing R] (a b u v w : R) :
    S3eval a b u v w = S3eval a b u w v := by
  unfold S3eval; ring

/-- **(1) Distinct-x Factorization Identity**:
For any affine points `(u, y1)` and `(v, y2)` on `y^2 = x^3 + a*x + b` with `u ≠ v`,
`S3eval a b u v w = (u - v)^2 * (w - xPlus u y1 v y2) * (w - xMinus u y1 v y2)`. -/
theorem S3eval_factor_distinct {F : Type*} [Field F]
    (a b u y1 v y2 w : F)
    (h1 : y1 ^ 2 = u ^ 3 + a * u + b)
    (h2 : y2 ^ 2 = v ^ 3 + a * v + b)
    (huv : u ≠ v) :
    S3eval a b u v w =
      (u - v) ^ 2 * (w - xPlus u y1 v y2) * (w - xMinus u y1 v y2) := by
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  unfold S3eval xPlus xMinus
  field_simp [hvu]
  have h1' : y1 ^ 4 = (u ^ 3 + a * u + b) ^ 2 := by
    calc y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
      _ = (u ^ 3 + a * u + b) ^ 2 := by rw [h1]
  have h2' : y2 ^ 4 = (v ^ 3 + a * v + b) ^ 2 := by
    calc y2 ^ 4 = (y2 ^ 2) ^ 2 := by ring
      _ = (v ^ 3 + a * v + b) ^ 2 := by rw [h2]
  ring_nf
  rw [h1', h2', h1, h2]
  ring

/-- **(2a) Addition Vanishing**: `x(P + Q)` makes `S3eval` vanish. -/
theorem S3eval_xPlus_eq_zero {F : Type*} [Field F]
    (a b u y1 v y2 : F)
    (h1 : y1 ^ 2 = u ^ 3 + a * u + b)
    (h2 : y2 ^ 2 = v ^ 3 + a * v + b)
    (huv : u ≠ v) :
    S3eval a b u v (xPlus u y1 v y2) = 0 := by
  rw [S3eval_factor_distinct a b u y1 v y2 (xPlus u y1 v y2) h1 h2 huv]
  simp

/-- **(2b) Difference Vanishing**: `x(P - Q)` makes `S3eval` vanish. -/
theorem S3eval_xMinus_eq_zero {F : Type*} [Field F]
    (a b u y1 v y2 : F)
    (h1 : y1 ^ 2 = u ^ 3 + a * u + b)
    (h2 : y2 ^ 2 = v ^ 3 + a * v + b)
    (huv : u ≠ v) :
    S3eval a b u v (xMinus u y1 v y2) = 0 := by
  rw [S3eval_factor_distinct a b u y1 v y2 (xMinus u y1 v y2) h1 h2 huv]
  simp

/-- **(3a) Odd-Characteristic Tangent/Doubling Linear Factorization**:
When `(2 : F) ≠ 0` and `(x, y)` lies on `y^2 = x^3 + a*x + b` with `y ≠ 0`,
`S3eval a b x x w = -(4 * y^2) * (w - xDouble a x y)`. -/
theorem S3eval_factor_double {F : Type*} [Field F]
    (h2F : (2 : F) ≠ 0) (a b x y w : F)
    (hxy : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) :
    S3eval a b x x w = -(4 * y ^ 2) * (w - xDouble a x y) := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2F hy
  unfold S3eval xDouble
  field_simp [h2y]
  linear_combination (16 * w + 32 * x) * hxy

/-- **(3b) Tangent/Doubling Vanishing**:
In odd characteristic (`(2 : F) ≠ 0`), for any curve point `(x, y)` with `y ≠ 0`,
the doubling coordinate `xDouble a x y = ((3 * x^2 + a) / (2 * y))^2 - 2 * x` makes
`S3eval a b x x w` vanish. -/
theorem S3eval_xDouble_eq_zero {F : Type*} [Field F]
    (h2F : (2 : F) ≠ 0) (a b x y : F)
    (hxy : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) :
    S3eval a b x x (xDouble a x y) = 0 := by
  rw [S3eval_factor_double h2F a b x y (xDouble a x y) hxy hy]
  simp

/-- **(3c) Exact Doubling Zero Criterion**:
In odd characteristic (`(2 : F) ≠ 0`), for `y ≠ 0`, `S3eval a b x x w = 0 ↔ w = xDouble a x y`. -/
theorem S3eval_double_eq_zero_iff {F : Type*} [Field F]
    (h2F : (2 : F) ≠ 0) (a b x y w : F)
    (hxy : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) :
    S3eval a b x x w = 0 ↔ w = xDouble a x y := by
  rw [S3eval_factor_double h2F a b x y w hxy hy]
  have h4y : -(4 * y ^ 2) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero ?_ (pow_ne_zero 2 hy))
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2F h2F
  constructor
  · intro h
    have hsub : w - xDouble a x y = 0 := (mul_eq_zero.mp h).resolve_left h4y
    exact sub_eq_zero.mp hsub
  · intro hw
    rw [hw]
    simp

/-- **(4) Exact Distinct-x Zero Criterion**:
For any curve points `(u, y1)` and `(v, y2)` with `u ≠ v`,
`S3eval a b u v w = 0 ↔ w = xPlus u y1 v y2 ∨ w = xMinus u y1 v y2`. -/
theorem S3eval_eq_zero_iff {F : Type*} [Field F]
    (a b u y1 v y2 w : F)
    (h1 : y1 ^ 2 = u ^ 3 + a * u + b)
    (h2 : y2 ^ 2 = v ^ 3 + a * v + b)
    (huv : u ≠ v) :
    S3eval a b u v w = 0 ↔ w = xPlus u y1 v y2 ∨ w = xMinus u y1 v y2 := by
  rw [S3eval_factor_distinct a b u y1 v y2 w h1 h2 huv]
  have hsq : (u - v) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr huv)
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hleft | hright
    · have hsub : w - xPlus u y1 v y2 = 0 := (mul_eq_zero.mp hleft).resolve_left hsq
      exact Or.inl (sub_eq_zero.mp hsub)
    · exact Or.inr (sub_eq_zero.mp hright)
  · rintro (rfl | rfl) <;> simp

end ECDLP.SemaevS3

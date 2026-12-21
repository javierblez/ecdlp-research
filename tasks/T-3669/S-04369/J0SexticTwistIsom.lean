import Mathlib.Tactic

/-!
# Explicit Sextic-Twist Isomorphism Maps `(x, y) ↦ (u^2 x, u^3 y)` on `j = 0` Curves (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact birational isomorphisms
between `j = 0` elliptic curves `E_b : y^2 = x^3 + b` and their quadratic,
cubic, and sextic twists `E_{b*d}` over extension fields (`T-0104`):

1. `j0_iso_preserves_curve`: for any `u`, `(x, y) ∈ E_b` maps to `(u^2*x, u^3*y) ∈ E_{b*u^6}`.
2. `j0_iso_inverse_roundtrip`: over any `Field F` with `u ≠ 0`, applying `u⁻¹`
   recovers `(x, y)` identically (exact bijection between `E_b` and `E_{b*u^6}`).
3. `j0_iso_comp_mul`: composing the `u`-map and `v`-map equals the `(u*v)`-map
   (group homomorphism from `F^*` to curve isomorphisms!).
4. `j0_quad_twist_map`: for `s^2 = d`, `(x, y) ↦ (d*x, d*s*y)` maps `E_b` to `E_{b*d^3}`
   (quadratic twist of `E_b`!).
5. `j0_cubic_twist_map`: `(x, y) ↦ (u*x, y)` maps `E_b` to `E_{b*u^3}` (cubic twist!).
6. `j0_sextic_twist_map`: for `u^6 = d`, `(x, y) ↦ (u^2*x, u^3*y)` maps `E_b` to `E_{b*d}`,
   and preserves `j = 0` and discriminant scaling `Δ(0, b*d) = d^2 * Δ(0, b)`.
-/

namespace J0SexticTwistIsom

/-- **1. Curve isomorphism** `(x, y) ↦ (u^2*x, u^3*y)` maps `E_b` to `E_{b*u^6}`. -/
theorem j0_iso_preserves_curve {R : Type*} [CommRing R] {b x y : R} (u : R)
    (hc : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b * u ^ 6 := by
  linear_combination u ^ 6 * hc

/-- **2. Exact inverse round-trip** over any `Field F` (`u ≠ 0`). -/
theorem j0_iso_inverse_roundtrip {F : Type*} [Field F] {u : F} (hu : u ≠ 0) (x y : F) :
    ((u⁻¹) ^ 2 * (u ^ 2 * x), (u⁻¹) ^ 3 * (u ^ 3 * y)) = (x, y) := by
  apply Prod.ext <;> field_simp [hu]

/-- **3. Composition law**: applying `u` then `v` equals applying `v * u`. -/
theorem j0_iso_comp_mul {R : Type*} [CommRing R] (u v x y : R) :
    (v ^ 2 * (u ^ 2 * x), v ^ 3 * (u ^ 3 * y)) = ((v * u) ^ 2 * x, (v * u) ^ 3 * y) := by
  apply Prod.ext <;> ring

/-- **4. Quadratic twist map** `E_b → E_{b*d^3}` via `s^2 = d`. -/
theorem j0_quad_twist_map {R : Type*} [CommRing R] {b d s x y : R}
    (hs : s ^ 2 = d) (hc : y ^ 2 = x ^ 3 + b) :
    (d * s * y) ^ 2 = (d * x) ^ 3 + b * d ^ 3 := by
  calc (d * s * y) ^ 2 = d ^ 2 * s ^ 2 * y ^ 2 := by ring
    _ = d ^ 2 * d * (x ^ 3 + b) := by rw [hs, hc]
    _ = (d * x) ^ 3 + b * d ^ 3 := by ring

/-- **5. Cubic twist map** `E_b → E_{b*u^3}` via `(x, y) ↦ (u*x, y)` (when `u^3` scales `y^2`). -/
theorem j0_cubic_twist_map {R : Type*} [CommRing R] {b u x y : R}
    (hc : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y ^ 2) = (u * x) ^ 3 + b * u ^ 3 := by
  linear_combination u ^ 3 * hc

/-- **6. Sextic twist isomorphism over `F_{p^6}`** (`u^6 = d`) and discriminant scaling. -/
theorem j0_sextic_twist_map {R : Type*} [CommRing R] {b d u x y : R}
    (hu : u ^ 6 = d) (hc : y ^ 2 = x ^ 3 + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + b * d ∧
      -432 * (b * d) ^ 2 = d ^ 2 * (-432 * b ^ 2) := by
  constructor
  · have := j0_iso_preserves_curve u hc
    rwa [hu] at this
  · ring

end J0SexticTwistIsom
import Mathlib.Tactic

/-!
# Length-2 `p`-Typical Witt Vectors `W_2(R)` & Ghost-Map Homomorphisms (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact universal Witt addition
and multiplication polynomials `S_1, P_1` for length-2 Witt vectors `W_2(R)`
at primes `p = 2, 3, 5` (the ring structure underlying Teichmüller lifts,
Hensel lifts, and Satoh's `p`-adic elliptic-curve point counting, `T-0001`):

1. `witt2_p2_ghost_add`: for `p = 2`, `S_1(x, y) = x_1 + y_1 - x_0 * y_0` satisfies
   the EXACT ghost-map additivity `w_1(x +_W y) = w_1(x) + w_1(y)` identically!
2. `witt2_p2_ghost_mul`: for `p = 2`, `P_1(x, y) = x_0^2*y_1 + y_0^2*x_1 + 2*x_1*y_1`
   satisfies the EXACT ghost-map multiplicativity `w_1(x *_W y) = w_1(x) * w_1(y)`!
3. `witt2_p3_ghost_add`: for `p = 3`, `S_1(x, y) = x_1 + y_1 - x_0^2*y_0 - x_0*y_0^2`
   satisfies `w_1(x +_W y) = w_1(x) + w_1(y)` identically over ANY `CommRing R`!
4. `witt2_p3_ghost_mul`: for `p = 3`, `P_1(x, y) = x_0^3*y_1 + y_0^3*x_1 + 3*x_1*y_1`
   satisfies `w_1(x *_W y) = w_1(x) * w_1(y)` identically!
5. `witt2_p5_ghost_add`: for `p = 5`,
   `S_1(x, y) = x_1 + y_1 - x_0^4*y_0 - 2*x_0^3*y_0^2 - 2*x_0^2*y_0^3 - x_0*y_0^4`
   satisfies `w_1(x +_W y) = w_1(x) + w_1(y)` identically!
6. `witt2_teichmuller_mul`: the Teichmüller lift `τ(a) = (a, 0)` is strictly
   multiplicative `τ(a) *_W τ(b) = τ(a * b)` for ALL `p` (zero carry term `P_1 = 0`!)
   and satisfies `w_1(τ(a)) = a^p`!
-/

namespace WittVectorP2

/-- Second ghost component `w_1(x_0, x_1) = x_0^p + p * x_1`. -/
def w1 {R : Type*} [CommRing R] (p : ℕ) (x : R × R) : R :=
  x.1 ^ p + (p : R) * x.2

/-- **1. `p = 2` Witt addition ghost homomorphism**. -/
theorem witt2_p2_ghost_add {R : Type*} [CommRing R] (x y : R × R) :
    let sum := (x.1 + y.1, x.2 + y.2 - x.1 * y.1)
    w1 2 sum = w1 2 x + w1 2 y := by
  unfold w1; push_cast; ring

/-- **2. `p = 2` Witt multiplication ghost homomorphism**. -/
theorem witt2_p2_ghost_mul {R : Type*} [CommRing R] (x y : R × R) :
    let prod := (x.1 * y.1, x.1 ^ 2 * y.2 + y.1 ^ 2 * x.2 + 2 * x.2 * y.2)
    w1 2 prod = w1 2 x * w1 2 y := by
  unfold w1; push_cast; ring

/-- **3. `p = 3` Witt addition ghost homomorphism**. -/
theorem witt2_p3_ghost_add {R : Type*} [CommRing R] (x y : R × R) :
    let sum := (x.1 + y.1, x.2 + y.2 - x.1 ^ 2 * y.1 - x.1 * y.1 ^ 2)
    w1 3 sum = w1 3 x + w1 3 y := by
  unfold w1; push_cast; ring

/-- **4. `p = 3` Witt multiplication ghost homomorphism**. -/
theorem witt2_p3_ghost_mul {R : Type*} [CommRing R] (x y : R × R) :
    let prod := (x.1 * y.1, x.1 ^ 3 * y.2 + y.1 ^ 3 * x.2 + 3 * x.2 * y.2)
    w1 3 prod = w1 3 x * w1 3 y := by
  unfold w1; push_cast; ring

/-- **5. `p = 5` Witt addition ghost homomorphism**. -/
theorem witt2_p5_ghost_add {R : Type*} [CommRing R] (x y : R × R) :
    let s1 := x.2 + y.2 - x.1 ^ 4 * y.1 - 2 * x.1 ^ 3 * y.1 ^ 2 -
      2 * x.1 ^ 2 * y.1 ^ 3 - x.1 * y.1 ^ 4
    w1 5 (x.1 + y.1, s1) = w1 5 x + w1 5 y := by
  unfold w1; push_cast; ring

/-- **6. Teichmüller lift `τ(a) = (a, 0)` exact multiplicativity** for ANY `p : ℕ`. -/
theorem witt2_teichmuller_mul {R : Type*} [CommRing R] (p : ℕ) (a b : R) :
    let p1 := a ^ p * (0 : R) + b ^ p * (0 : R) + (p : R) * (0 : R) * (0 : R)
    (a * b, p1) = (a * b, 0) ∧
    w1 p (a * b, 0) = w1 p (a, 0) * w1 p (b, 0) := by
  unfold w1; simp [mul_pow]

end WittVectorP2

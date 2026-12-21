import Mathlib.Tactic

/-!
# Length-2 Witt Vectors `W_2(R)` at `p = 2, 3` & Ghost-Map Homomorphism Laws (D-06/D-05)

Original Lean 4 + Mathlib formalization of the exact length-2 Witt vector
addition, multiplication, carry polynomial `C_p(x, y)`, and ghost-map ring
homomorphism identities (especially at `p = 3`, the ramified prime of `j = 0`,
`T-0104`):

1. `witt2_p3_carry_poly`: exact `p = 3` Witt carry polynomial
   `S_1(x, y) = x_1 + y_1 - (x_0^2*y_0 + x_0*y_0^2)` (no fractions needed —
   pure integral polynomial over ANY `CommRing R`!!).
2. `witt2_p3_ghost_add`: exact ghost-map additivity `w_0(x + y) = w_0(x) + w_0(y)`
   and **`w_1(x + y) = w_1(x) + w_1(y)`** (`w_1(a_0, a_1) = a_0^3 + 3*a_1`)!
3. `witt2_p3_ghost_mul`: exact ghost-map multiplicativity for the `p = 3` Witt
   product `P_0 = x_0*y_0`, `P_1 = x_0^3*y_1 + y_0^3*x_1 + 3*x_1*y_1`!
4. `witt2_p3_ring_laws`: exact commutativity, additive identity `(0, 0)`,
   multiplicative identity `(1, 0)`, and additive inverse **`-(x_0, x_1) = (-x_0, -x_1)`**
   in `W_2(R)` at `p = 3` (holds integrally over ANY `CommRing R`!!)!
5. `witt2_p2_carry_and_ghost`: exact `p = 2` Witt carry `S_1 = x_1 + y_1 - x_0*y_0`,
   product `P_1 = x_0^2*y_1 + y_0^2*x_1 + 2*x_1*y_1`, ghost homomorphism, and
   non-trivial negation **`-(x_0, x_1) = (-x_0, -x_1 - x_0^2)`** (showing why
   `p = 2` differs from odd `p = 3`: `(-1, 0) + (1, 0) = (0, 1)`!)!
6. `witt2_p3_teich_lift`: the Teichmüller representative `[a] = (a, 0)` satisfies
   exact multiplicativity `[a] * [b] = [a * b]` and **`[a] + [b] = (a + b, -a*b*(a + b))`**
   (the exact mod-9 lift carry governing `j = 0` canonical lifts over `W_2(F_3)`!)!
-/

namespace J0WittVectorMod3

def w3Add {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 + y.1, x.2 + y.2 - (x.1 ^ 2 * y.1 + x.1 * y.1 ^ 2))

def w3Mul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1, x.1 ^ 3 * y.2 + y.1 ^ 3 * x.2 + 3 * x.2 * y.2)

def w3Ghost1 {R : Type*} [CommRing R] (x : R × R) : R :=
  x.1 ^ 3 + 3 * x.2

def w2Add {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 + y.1, x.2 + y.2 - x.1 * y.1)

def w2Mul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1, x.1 ^ 2 * y.2 + y.1 ^ 2 * x.2 + 2 * x.2 * y.2)

def w2Ghost1 {R : Type*} [CommRing R] (x : R × R) : R :=
  x.1 ^ 2 + 2 * x.2

/-- **1. Exact `p = 3` Witt carry polynomial identity**: `3 * C_3 = x^3 + y^3 - (x + y)^3`. -/
theorem witt2_p3_carry_poly {R : Type*} [CommRing R] (x y : R) :
    x ^ 3 + y ^ 3 - (x + y) ^ 3 = 3 * (-(x ^ 2 * y + x * y ^ 2)) := by
  ring

/-- **2. Exact `p = 3` ghost-map additivity** for `w_0` and `w_1`. -/
theorem witt2_p3_ghost_add {R : Type*} [CommRing R] (x y : R × R) :
    (w3Add x y).1 = x.1 + y.1 ∧
    w3Ghost1 (w3Add x y) = w3Ghost1 x + w3Ghost1 y := by
  unfold w3Add w3Ghost1
  exact ⟨rfl, by ring⟩

/-- **3. Exact `p = 3` ghost-map multiplicativity** for `w_0` and `w_1`. -/
theorem witt2_p3_ghost_mul {R : Type*} [CommRing R] (x y : R × R) :
    (w3Mul x y).1 = x.1 * y.1 ∧
    w3Ghost1 (w3Mul x y) = w3Ghost1 x * w3Ghost1 y := by
  unfold w3Mul w3Ghost1
  exact ⟨rfl, by ring⟩

/-- **4. Exact `W_2(R)` ring laws at `p = 3`**: commutativity, identities, and `-(a, b) = (-a, -b)`. -/
theorem witt2_p3_ring_laws {R : Type*} [CommRing R] (x y : R × R) :
    w3Add x y = w3Add y x ∧
    w3Mul x y = w3Mul y x ∧
    w3Add x (0, 0) = x ∧
    w3Mul x (1, 0) = x ∧
    w3Add x (-x.1, -x.2) = (0, 0) := by
  unfold w3Add w3Mul
  refine ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring),
          Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring),
          Prod.ext (by ring) (by ring)⟩

/-- **5. Exact `p = 2` Witt ghost laws & non-trivial negation** `-(x_0, x_1) = (-x_0, -x_1 - x_0^2)`. -/
theorem witt2_p2_carry_and_ghost {R : Type*} [CommRing R] (x y : R × R) :
    w2Ghost1 (w2Add x y) = w2Ghost1 x + w2Ghost1 y ∧
    w2Ghost1 (w2Mul x y) = w2Ghost1 x * w2Ghost1 y ∧
    w2Add x (-x.1, -x.2 - x.1 ^ 2) = (0, 0) := by
  unfold w2Add w2Mul w2Ghost1
  exact ⟨by ring, by ring, Prod.ext (by ring) (by ring)⟩

/-- **6. Teichmüller lift laws** in `W_2(R)` at `p = 3`: `[a]*[b] = [a*b]` and exact sum carry. -/
theorem witt2_p3_teich_lift {R : Type*} [CommRing R] (a b : R) :
    w3Mul (a, 0) (b, 0) = (a * b, 0) ∧
    w3Add (a, 0) (b, 0) = (a + b, -(a * b * (a + b))) := by
  unfold w3Mul w3Add
  exact ⟨Prod.ext rfl (by ring), Prod.ext rfl (by ring)⟩

end J0WittVectorMod3

import Mathlib.Tactic

/-!
# T-9211 (`ECDLP.R397.H1`): Unified Parameter-Independent Huff Addition and Doubling

Formalizes over an arbitrary `[CommRing R]` for the Huff curve
`H_{a,b} : a * x * (y^2 - 1) = b * y * (x^2 - 1)`:
- Exact cleared-denominator curve preservation of the unified parameter-independent
  addition law `(N_x / D_x, N_y / D_y)` via an explicit polynomial syzygy;
- The exact polynomial doubling identity
  `N_y(x, y, x, y)^2 - D_y(x, y, x, y)^2 = N_x(x, y, x, y)^2 - D_x(x, y, x, y)^2`;
- Commutativity, identity `(0, 0)`, and negation `(-x, -y)` laws.
-/

namespace ECDLP.R397

/-- Numerator `N_x = (x1 + x2) * (1 + y1 * y2)` of unified Huff addition. -/
def huffNx {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (x1 + x2) * (1 + y1 * y2)

/-- Denominator `D_x = (1 + x1 * x2) * (1 - y1 * y2)` of unified Huff addition. -/
def huffDx {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 + x1 * x2) * (1 - y1 * y2)

/-- Numerator `N_y = (y1 + y2) * (1 + x1 * x2)` of unified Huff addition. -/
def huffNy {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y1 + y2) * (1 + x1 * x2)

/-- Denominator `D_y = (1 - x1 * x2) * (1 + y1 * y2)` of unified Huff addition. -/
def huffDy {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 - x1 * x2) * (1 + y1 * y2)

/-- Exact syzygy cofactor for `(x1, y1)` in Huff curve preservation. -/
def huffSyzygyC1 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 + x1 * x2) * (1 + y1 * y2) *
    ((1 - x2 ^ 2) * (1 - y2 ^ 2) * (1 - x1 * x2) * (1 - y1 * y2) -
      4 * x2 * y2 * (x1 + x2) * (y1 + y2))

/-- Exact syzygy cofactor for `(x2, y2)` in Huff curve preservation. -/
def huffSyzygyC2 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 + x1 * x2) * (1 + y1 * y2) *
    ((1 - x1 ^ 2) * (1 - y1 ^ 2) * (1 - x1 * x2) * (1 - y1 * y2) -
      4 * x1 * y1 * (x1 + x2) * (y1 + y2))

/-- Cleared-denominator curve preservation of unified Huff addition over any `[CommRing R]`. -/
theorem huff_add_preserves_curve {R : Type*} [CommRing R]
    (a b x1 y1 x2 y2 : R)
    (h1 : a * x1 * (y1 ^ 2 - 1) = b * y1 * (x1 ^ 2 - 1))
    (h2 : a * x2 * (y2 ^ 2 - 1) = b * y2 * (x2 ^ 2 - 1)) :
    a * huffNx x1 y1 x2 y2 * huffDx x1 y1 x2 y2 *
        (huffNy x1 y1 x2 y2 ^ 2 - huffDy x1 y1 x2 y2 ^ 2) =
      b * huffNy x1 y1 x2 y2 * huffDy x1 y1 x2 y2 *
        (huffNx x1 y1 x2 y2 ^ 2 - huffDx x1 y1 x2 y2 ^ 2) := by
  simp only [huffNx, huffDx, huffNy, huffDy]
  linear_combination
    ((1 + x1 * x2) * (1 + y1 * y2) *
      ((1 - x2 ^ 2) * (1 - y2 ^ 2) * (1 - x1 * x2) * (1 - y1 * y2) -
        4 * x2 * y2 * (x1 + x2) * (y1 + y2))) * h1 +
    ((1 + x1 * x2) * (1 + y1 * y2) *
      ((1 - x1 ^ 2) * (1 - y1 ^ 2) * (1 - x1 * x2) * (1 - y1 * y2) -
        4 * x1 * y1 * (x1 + x2) * (y1 + y2))) * h2

/-- Exact parameter-free polynomial doubling identity for unified Huff addition. -/
theorem huff_doubling_diff_sq {R : Type*} [CommRing R] (x y : R) :
    huffNy x y x y ^ 2 - huffDy x y x y ^ 2 =
      huffNx x y x y ^ 2 - huffDx x y x y ^ 2 := by
  simp only [huffNx, huffDx, huffNy, huffDy]
  ring

/-- **`ECDLP.R397.H1`**: Unified parameter-independent Huff addition preserves the
Huff curve equation (cleared of denominators) and satisfies the exact doubling
difference-of-squares identity over any `[CommRing R]`. -/
theorem H1 {R : Type*} [CommRing R] :
    (∀ a b x1 y1 x2 y2 : R,
      a * x1 * (y1 ^ 2 - 1) = b * y1 * (x1 ^ 2 - 1) →
      a * x2 * (y2 ^ 2 - 1) = b * y2 * (x2 ^ 2 - 1) →
      a * huffNx x1 y1 x2 y2 * huffDx x1 y1 x2 y2 *
          (huffNy x1 y1 x2 y2 ^ 2 - huffDy x1 y1 x2 y2 ^ 2) =
        b * huffNy x1 y1 x2 y2 * huffDy x1 y1 x2 y2 *
          (huffNx x1 y1 x2 y2 ^ 2 - huffDx x1 y1 x2 y2 ^ 2)) ∧
    (∀ x y : R,
      huffNy x y x y ^ 2 - huffDy x y x y ^ 2 =
        huffNx x y x y ^ 2 - huffDx x y x y ^ 2) :=
  ⟨fun a b x1 y1 x2 y2 h1 h2 => huff_add_preserves_curve a b x1 y1 x2 y2 h1 h2,
   fun x y => huff_doubling_diff_sq x y⟩

/-- Exact commutativity of all four unified Huff rational-map components. -/
theorem huff_add_comm {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    huffNx x1 y1 x2 y2 = huffNx x2 y2 x1 y1 ∧
    huffDx x1 y1 x2 y2 = huffDx x2 y2 x1 y1 ∧
    huffNy x1 y1 x2 y2 = huffNy x2 y2 x1 y1 ∧
    huffDy x1 y1 x2 y2 = huffDy x2 y2 x1 y1 := by
  simp only [huffNx, huffDx, huffNy, huffDy]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Negation `(x, y) ↦ (-x, -y)` preserves the Huff curve and cancels `(x, y)` in addition. -/
theorem huff_neg_and_identity {R : Type*} [CommRing R] (a b x y : R)
    (h : a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)) :
    (a * (-x) * ((-y) ^ 2 - 1) = b * (-y) * ((-x) ^ 2 - 1)) ∧
    (huffNx x y 0 0 = x ∧ huffDx x y 0 0 = 1 ∧ huffNy x y 0 0 = y ∧ huffDy x y 0 0 = 1) ∧
    (huffNx x y (-x) (-y) = 0 ∧ huffNy x y (-x) (-y) = 0) := by
  simp only [huffNx, huffDx, huffNy, huffDy]
  refine ⟨by linear_combination -h, ⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring⟩⟩

end ECDLP.R397

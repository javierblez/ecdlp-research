import Mathlib.Tactic

/-!
# Delone-Faddeev Binary Cubic Correspondence and Davenport-Heilbronn Fields

Formalizes the Levi-Delone-Faddeev multiplication table mapping binary cubic forms
`a x^3 + b x^2 y + c x y^2 + d y^3` to associative cubic rings, GL_2 determinant-power-6
invariance of the cubic discriminant, pure `j = 0` cubic rings `Z[cbrt(b)]`, and the
smallest Davenport-Heilbronn fundamental cubic discriminants.
-/

@[ext]
structure CubicRing (R : Type) where
  e0 : R
  e1 : R
  e2 : R
deriving DecidableEq

/-- Levi-Delone-Faddeev product for binary cubic form `(a, b, c, d)`. -/
def dfMul {R : Type} [CommRing R] (a b c d : R) (x y : CubicRing R) : CubicRing R :=
  ⟨x.e0 * y.e0 - a * c * (x.e1 * y.e1) - b * d * (x.e2 * y.e2) - a * d * (x.e1 * y.e2 + x.e2 * y.e1),
   x.e0 * y.e1 + x.e1 * y.e0 + b * (x.e1 * y.e1) + d * (x.e2 * y.e2),
   x.e0 * y.e2 + x.e2 * y.e0 - a * (x.e1 * y.e1) - c * (x.e2 * y.e2)⟩

def cubicDisc {R : Type} [CommRing R] (a b c d : R) : R :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- Universal associativity and commutativity of the Delone-Faddeev cubic ring. -/
theorem delone_faddeev_comm_assoc {R : Type} [CommRing R] (a b c d : R)
    (x y z : CubicRing R) :
    dfMul a b c d x y = dfMul a b c d y x ∧
    dfMul a b c d (dfMul a b c d x y) z = dfMul a b c d x (dfMul a b c d y z) := by
  constructor <;> simp only [dfMul] <;> apply CubicRing.ext <;> ring

/-- General `GL_2(R)` action on binary cubic forms scales the discriminant by `(det M)^6`. -/
theorem cubic_disc_gl2_law {R : Type} [CommRing R] (a b c d p q r s : R) :
    let a' := a * p ^ 3 + b * p ^ 2 * r + c * p * r ^ 2 + d * r ^ 3
    let b' := 3 * a * p ^ 2 * q + b * (p ^ 2 * s + 2 * p * q * r) +
              c * (2 * p * r * s + q * r ^ 2) + 3 * d * r ^ 2 * s
    let c' := 3 * a * p * q ^ 2 + b * (2 * p * q * s + q ^ 2 * r) +
              c * (p * s ^ 2 + 2 * q * r * s) + 3 * d * r * s ^ 2
    let d' := a * q ^ 3 + b * q ^ 2 * s + c * q * s ^ 2 + d * s ^ 3
    cubicDisc a' b' c' d' = (p * s - q * r) ^ 6 * cubicDisc a b c d := by
  simp only [cubicDisc]
  ring

/-- Smallest Davenport-Heilbronn fundamental cubic discriminants `-23, -31, -44, +49, +81, +148`. -/
theorem davenport_heilbronn_minimal_discriminants :
    cubicDisc (1 : ℤ) 1 0 (-1) = -23 ∧
    cubicDisc (1 : ℤ) 0 1 (-1) = -31 ∧
    cubicDisc (1 : ℤ) 1 1 (-1) = -44 ∧
    cubicDisc (1 : ℤ) 1 (-2) (-1) = 49 ∧
    cubicDisc (1 : ℤ) 0 (-3) (-1) = 81 ∧
    cubicDisc (1 : ℤ) 1 (-3) (-1) = 148 := by
  norm_num [cubicDisc]

/-- Pure `j = 0` cubic form `x^3 - b y^3` produces ring `Z[cbrt(b)]` with discriminant `-27 b^2`. -/
theorem pure_cubic_j0_ring {R : Type} [CommRing R] (b : R) :
    cubicDisc 1 0 0 (-b) = -27 * b ^ 2 ∧
    let w : CubicRing R := ⟨0, 1, 0⟩
    dfMul 1 0 0 (-b) (dfMul 1 0 0 (-b) w w) w = ⟨-b, 0, 0⟩ := by
  constructor
  · simp only [cubicDisc]; ring
  · simp only [dfMul]; apply CubicRing.ext <;> ring

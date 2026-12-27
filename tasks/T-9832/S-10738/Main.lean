import Mathlib.Tactic

/-!
# j = 1728 order-4 CM automorphism `iota(x, y) = (-x, i * y)`

Over any field `K` with an element `i` satisfying `i ^ 2 = -1`, for the
curve `E_a : y ^ 2 = x ^ 3 + a * x` we prove:

1. curve soundness of `iota`,
2. `iota ^ 2 = negation` and `iota ^ 4 = identity` (order 4),
3. exact equivariance with affine chord addition (`x₁ ≠ x₂`).

The chord computation rests on `λ' = -i * λ`, hence `λ' ^ 2 = -λ ^ 2`.
-/

namespace ECDLP.J1728

/-- The order-4 CM automorphism of `y ^ 2 = x ^ 3 + a * x`, as a map on
affine coordinate pairs. -/
def iota {K : Type*} [Field K] (i : K) (p : K × K) : K × K :=
  (-p.1, i * p.2)

/-- The `x`-coordinate of the affine chord sum of two points with distinct
`x`-coordinates. -/
def chordX {K : Type*} [Field K] (x₁ y₁ x₂ y₂ : K) : K :=
  ((y₂ - y₁) / (x₂ - x₁)) ^ 2 - x₁ - x₂

/-- The `y`-coordinate of the affine chord sum. -/
def chordY {K : Type*} [Field K] (x₁ y₁ x₂ y₂ : K) : K :=
  ((y₂ - y₁) / (x₂ - x₁)) * (x₁ - chordX x₁ y₁ x₂ y₂) - y₁

variable {K : Type*} [Field K] {i : K}

/-- 1. Curve soundness: `iota` maps `E_a` to itself. -/
theorem iota_curve_sound (hi : i ^ 2 = -1) (a x y : K)
    (h : y ^ 2 = x ^ 3 + a * x) :
    (i * y) ^ 2 = (-x) ^ 3 + a * (-x) := by
  linear_combination (-1 : K) * h + y ^ 2 * hi

/-- 2a. Square-is-negation: `iota (iota (x, y)) = (x, -y)`. -/
theorem iota_sq (hi : i ^ 2 = -1) (x y : K) :
    iota i (iota i (x, y)) = (x, -y) := by
  have h : iota i (iota i (x, y)) = (- -x, i * (i * y)) := rfl
  rw [h]
  apply Prod.ext
  · simp
  · simp only
    linear_combination y * hi

/-- 2b. Order 4: `iota ^ 4 (x, y) = (x, y)`. -/
theorem iota_four (hi : i ^ 2 = -1) (x y : K) :
    iota i (iota i (iota i (iota i (x, y)))) = (x, y) := by
  rw [iota_sq hi, iota_sq hi]
  simp

/-- The transformed chord slope is `-i` times the original slope. -/
theorem chord_slope_iota (x₁ y₁ x₂ y₂ : K) (_hx : x₁ ≠ x₂) :
    (i * y₂ - i * y₁) / ((-x₂) - (-x₁)) = -(i * ((y₂ - y₁) / (x₂ - x₁))) := by
  rw [show (-x₂) - (-x₁) = -(x₂ - x₁) by ring, div_neg,
    show i * y₂ - i * y₁ = i * (y₂ - y₁) by ring, mul_div_assoc]

/-- 3a. Chord `x`-coordinate equivariance: `x₃' = -x₃`. -/
theorem chordX_iota (hi : i ^ 2 = -1) (x₁ y₁ x₂ y₂ : K) (hx : x₁ ≠ x₂) :
    chordX (-x₁) (i * y₁) (-x₂) (i * y₂) = -chordX x₁ y₁ x₂ y₂ := by
  unfold chordX
  rw [chord_slope_iota x₁ y₁ x₂ y₂ hx]
  have hsq : (-(i * ((y₂ - y₁) / (x₂ - x₁)))) ^ 2
      = -(((y₂ - y₁) / (x₂ - x₁)) ^ 2) := by
    linear_combination ((y₂ - y₁) / (x₂ - x₁)) ^ 2 * hi
  rw [hsq]
  ring

/-- 3b. Chord `y`-coordinate equivariance: `y₃' = i * y₃`. -/
theorem chordY_iota (hi : i ^ 2 = -1) (x₁ y₁ x₂ y₂ : K) (hx : x₁ ≠ x₂) :
    chordY (-x₁) (i * y₁) (-x₂) (i * y₂) = i * chordY x₁ y₁ x₂ y₂ := by
  unfold chordY
  rw [chord_slope_iota x₁ y₁ x₂ y₂ hx, chordX_iota hi x₁ y₁ x₂ y₂ hx]
  ring

/-- Combined statement: all three required results in one bundle. -/
theorem iota_all (hi : i ^ 2 = -1) :
    (∀ a x y : K, y ^ 2 = x ^ 3 + a * x → (i * y) ^ 2 = (-x) ^ 3 + a * (-x)) ∧
    (∀ x y : K, iota i (iota i (x, y)) = (x, -y)) ∧
    (∀ x y : K, iota i (iota i (iota i (iota i (x, y)))) = (x, y)) ∧
    (∀ x₁ y₁ x₂ y₂ : K, x₁ ≠ x₂ →
      chordX (-x₁) (i * y₁) (-x₂) (i * y₂) = -chordX x₁ y₁ x₂ y₂ ∧
      chordY (-x₁) (i * y₁) (-x₂) (i * y₂) = i * chordY x₁ y₁ x₂ y₂) :=
  ⟨fun a x y h => iota_curve_sound hi a x y h,
   fun x y => iota_sq hi x y,
   fun x y => iota_four hi x y,
   fun x₁ y₁ x₂ y₂ hx => ⟨chordX_iota hi x₁ y₁ x₂ y₂ hx,
     chordY_iota hi x₁ y₁ x₂ y₂ hx⟩⟩

end ECDLP.J1728

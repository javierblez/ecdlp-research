import Mathlib.Tactic

/-!
# T-8561 (`ECDLP.R1029.H2`): Huff doubling and Weierstrass birational equivalence

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R1029`.  For Huff's curve `H_{a,b}: a*x*(y^2-1)=b*y*(x^2-1)` and
`E_{a,b}: v^2 = u*(u+a^2)*(u+b^2)` proves:
- unified doubling curve preservation for `x2=2x(1+y^2)/((1+x^2)(1-y^2))`,
  `y2=2y(1+x^2)/((1-x^2)(1+y^2))`;
- forward birational map `psi(u,v)=(b*(u+a^2)/v, a*(u+b^2)/v)` onto `H_{a,b}`
  (field preservation and cleared-denominator CommRing form);
- inverse `psi_inv(x,y)=(a*b*(a*y-b*x)/(a*x-b*y), a*b*(a^2-b^2)/(a*x-b*y))`
  onto `E_{a,b}` and both two-sided round-trip compositions.
-/

namespace ECDLP.R1029

/-- Huff curve equation. -/
def huffEq {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- Weierstrass model `v^2 = u(u+a^2)(u+b^2)`. -/
def weierEq {R : Type*} [CommRing R] (a b u v : R) : Prop :=
  v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2)

/-- Huff unified addition numerator/denominator helpers. -/
def huffNx {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (x1 + x2) * (1 + y1 * y2)
def huffDx {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 + x1 * x2) * (1 - y1 * y2)
def huffNy {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y1 + y2) * (1 + x1 * x2)
def huffDy {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 - x1 * x2) * (1 + y1 * y2)

/-- Cleared-denominator Huff addition curve preservation certificate. -/
theorem huff_curve_cleared {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R)
    (h1 : huffEq a b x1 y1) (h2 : huffEq a b x2 y2) :
    a * huffNx x1 y1 x2 y2 * huffDx x1 y1 x2 y2 *
        ((huffNy x1 y1 x2 y2) ^ 2 - (huffDy x1 y1 x2 y2) ^ 2) =
      b * huffNy x1 y1 x2 y2 * huffDy x1 y1 x2 y2 *
        ((huffNx x1 y1 x2 y2) ^ 2 - (huffDx x1 y1 x2 y2) ^ 2) := by
  dsimp only [huffEq, huffNx, huffDx, huffNy, huffDy] at h1 h2 ⊢
  linear_combination
    ((1 + x1 * x2) * (1 + y1 * y2) *
      (x1 * x2 ^ 3 * y1 * y2 ^ 3 - x1 * x2 ^ 3 * y1 * y2 -
        x1 * x2 ^ 3 * y2 ^ 2 + x1 * x2 ^ 3 - x1 * x2 * y1 * y2 ^ 3 -
        3 * x1 * x2 * y1 * y2 - 3 * x1 * x2 * y2 ^ 2 - x1 * x2 -
        x2 ^ 2 * y1 * y2 ^ 3 - 3 * x2 ^ 2 * y1 * y2 -
        3 * x2 ^ 2 * y2 ^ 2 - x2 ^ 2 + y1 * y2 ^ 3 - y1 * y2 -
        y2 ^ 2 + 1)) * h1 +
    ((1 + x1 * x2) * (1 + y1 * y2) *
      (x1 ^ 3 * x2 * y1 ^ 3 * y2 - x1 ^ 3 * x2 * y1 ^ 2 -
        x1 ^ 3 * x2 * y1 * y2 + x1 ^ 3 * x2 - x1 ^ 2 * y1 ^ 3 * y2 -
        3 * x1 ^ 2 * y1 ^ 2 - 3 * x1 ^ 2 * y1 * y2 - x1 ^ 2 -
        x1 * x2 * y1 ^ 3 * y2 - 3 * x1 * x2 * y1 ^ 2 -
        3 * x1 * x2 * y1 * y2 - x1 * x2 + y1 ^ 3 * y2 -
        y1 ^ 2 - y1 * y2 + 1)) * h2

/-- Unified Huff addition x-coordinate. -/
def huffAddX {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  huffNx x1 y1 x2 y2 / huffDx x1 y1 x2 y2

/-- Unified Huff addition y-coordinate. -/
def huffAddY {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  huffNy x1 y1 x2 y2 / huffDy x1 y1 x2 y2

/-- Unified Huff doubling x-coordinate. -/
def huffDblX {K : Type*} [Field K] (x y : K) : K :=
  2 * x * (1 + y ^ 2) / ((1 + x ^ 2) * (1 - y ^ 2))

/-- Unified Huff doubling y-coordinate. -/
def huffDblY {K : Type*} [Field K] (x y : K) : K :=
  2 * y * (1 + x ^ 2) / ((1 - x ^ 2) * (1 + y ^ 2))

/-- Forward map Weierstrass -> Huff x-coordinate. -/
def weierToHuffX {K : Type*} [Field K] (a b u v : K) : K :=
  b * (u + a ^ 2) / v

/-- Forward map Weierstrass -> Huff y-coordinate. -/
def weierToHuffY {K : Type*} [Field K] (a b u v : K) : K :=
  a * (u + b ^ 2) / v

/-- Inverse map Huff -> Weierstrass u-coordinate. -/
def huffToWeierU {K : Type*} [Field K] (a b x y : K) : K :=
  a * b * (a * y - b * x) / (a * x - b * y)

/-- Inverse map Huff -> Weierstrass v-coordinate. -/
def huffToWeierV {K : Type*} [Field K] (a b x y : K) : K :=
  a * b * (a ^ 2 - b ^ 2) / (a * x - b * y)

/-- Doubling is the diagonal specialization of unified addition. -/
theorem huff_dbl_eq_add {K : Type*} [Field K] (x y : K) :
    huffDblX x y = huffAddX x y x y ∧ huffDblY x y = huffAddY x y x y := by
  constructor
  · dsimp only [huffDblX, huffAddX, huffNx, huffDx]
    congr 1 <;> ring
  · dsimp only [huffDblY, huffAddY, huffNy, huffDy]
    congr 1 <;> ring

/-- (1) Unified Huff doubling lies on `H_{a,b}` under the stated
nonvanishing denominator conditions. -/
theorem huff_doubling_on_curve_field {K : Type*} [Field K]
    (a b x y : K) (h : huffEq a b x y)
    (hx : (1 + x ^ 2) * (1 - y ^ 2) ≠ 0)
    (hy : (1 - x ^ 2) * (1 + y ^ 2) ≠ 0) :
    huffEq a b (huffDblX x y) (huffDblY x y) := by
  have hclear := huff_curve_cleared a b x y x y h h
  have hDx : huffDx x y x y ≠ 0 := by
    dsimp only [huffDx]
    rw [show (1 + x * x) * (1 - y * y) = (1 + x ^ 2) * (1 - y ^ 2) by ring]
    exact hx
  have hDy : huffDy x y x y ≠ 0 := by
    dsimp only [huffDy]
    rw [show (1 - x * x) * (1 + y * y) = (1 - x ^ 2) * (1 + y ^ 2) by ring]
    exact hy
  rw [huff_dbl_eq_add x y |>.1, huff_dbl_eq_add x y |>.2]
  dsimp only [huffEq, huffAddX, huffAddY]
  field_simp [hDx, hDy]
  linear_combination hclear

/-- (2) Forward map Weierstrass -> Huff over a field: for `v != 0` and
`E_{a,b}` membership, `(b*(u+a^2)/v, a*(u+b^2)/v)` lies on `H_{a,b}`. -/
theorem weier_to_huff_on_curve_field {K : Type*} [Field K]
    (a b u v : K) (hv : v ≠ 0) (hE : weierEq a b u v) :
    huffEq a b (weierToHuffX a b u v) (weierToHuffY a b u v) := by
  dsimp only [huffEq, weierEq, weierToHuffX, weierToHuffY] at hE ⊢
  field_simp [hv]
  linear_combination (-(a * b * (a ^ 2 - b ^ 2))) * hE

/-- (2b) Cleared-denominator CommRing forward-preservation identity. -/
theorem weier_to_huff_cleared {R : Type*} [CommRing R]
    (a b u v : R) (hE : weierEq a b u v) :
    a * (b * (u + a ^ 2)) * ((a * (u + b ^ 2)) ^ 2 - v ^ 2) =
      b * (a * (u + b ^ 2)) * ((b * (u + a ^ 2)) ^ 2 - v ^ 2) := by
  dsimp only [weierEq] at hE
  rw [hE]
  ring

/-- (3a) Inverse map Huff -> Weierstrass lies on `E_{a,b}` for nonzero
`a,b`, `a^2 != b^2`, and `a*x - b*y != 0`. -/
theorem huff_to_weier_on_curve_field {K : Type*} [Field K]
    (a b x y : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (hH : huffEq a b x y) (hD : a * x - b * y ≠ 0) :
    weierEq a b (huffToWeierU a b x y) (huffToWeierV a b x y) := by
  dsimp only [weierEq, weierEq] at hH ⊢
  dsimp only [huffEq] at hH
  dsimp only [huffToWeierU, huffToWeierV]
  have hne : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  field_simp [hD, ha, hb, hne]
  linear_combination (-((a ^ 2 - b ^ 2) ^ 2)) * hH

/-- (3b) Forward-then-inverse round-trip `psi_inv(psi(u,v)) = (u,v)`. -/
theorem weier_huff_roundtrip {K : Type*} [Field K]
    (a b u v : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (hv : v ≠ 0) :
    huffToWeierU a b (weierToHuffX a b u v) (weierToHuffY a b u v) = u ∧
    huffToWeierV a b (weierToHuffX a b u v) (weierToHuffY a b u v) = v := by
  have hne : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  constructor <;>
  dsimp only [huffToWeierU, huffToWeierV, weierToHuffX, weierToHuffY] <;>
  field_simp [ha, hb, hne, hv] <;>
  ring

/-- (3c) Inverse-then-forward round-trip `psi(psi_inv(x,y)) = (x,y)`. -/
theorem huff_weier_roundtrip {K : Type*} [Field K]
    (a b x y : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (hD : a * x - b * y ≠ 0) :
    weierToHuffX a b (huffToWeierU a b x y) (huffToWeierV a b x y) = x ∧
    weierToHuffY a b (huffToWeierU a b x y) (huffToWeierV a b x y) = y := by
  have hne : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  constructor <;>
  dsimp only [huffToWeierU, huffToWeierV, weierToHuffX, weierToHuffY] <;>
  field_simp [ha, hb, hne, hD] <;>
  ring

/-- **T-8561 target theorem `ECDLP.R1029.H2`** (field package): doubling
preservation, forward and inverse curve preservation, and both round-trips. -/
theorem H2 {K : Type*} [Field K] (a b : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2) :
    (∀ x y : K, huffEq a b x y →
      (1 + x ^ 2) * (1 - y ^ 2) ≠ 0 →
      (1 - x ^ 2) * (1 + y ^ 2) ≠ 0 →
      huffEq a b (huffDblX x y) (huffDblY x y)) ∧
    (∀ u v : K, v ≠ 0 → weierEq a b u v →
      huffEq a b (weierToHuffX a b u v) (weierToHuffY a b u v)) ∧
    (∀ x y : K, huffEq a b x y → a * x - b * y ≠ 0 →
      weierEq a b (huffToWeierU a b x y) (huffToWeierV a b x y)) ∧
    (∀ u v : K, v ≠ 0 →
      huffToWeierU a b (weierToHuffX a b u v) (weierToHuffY a b u v) = u ∧
      huffToWeierV a b (weierToHuffX a b u v) (weierToHuffY a b u v) = v) ∧
    (∀ x y : K, a * x - b * y ≠ 0 →
      weierToHuffX a b (huffToWeierU a b x y) (huffToWeierV a b x y) = x ∧
      weierToHuffY a b (huffToWeierU a b x y) (huffToWeierV a b x y) = y) := by
  refine ⟨fun x y h hx hy => huff_doubling_on_curve_field a b x y h hx hy,
    fun u v hv hE => weier_to_huff_on_curve_field a b u v hv hE,
    fun x y h hD => huff_to_weier_on_curve_field a b x y ha hb hab h hD,
    fun u v hv => weier_huff_roundtrip a b u v ha hb hab hv,
    fun x y hD => huff_weier_roundtrip a b x y ha hb hab hD⟩

/-- Ring-level forward preservation package `H2_ring`. -/
theorem H2_ring {R : Type*} [CommRing R] (a b u v : R)
    (hE : weierEq a b u v) :
    a * (b * (u + a ^ 2)) * ((a * (u + b ^ 2)) ^ 2 - v ^ 2) =
      b * (a * (u + b ^ 2)) * ((b * (u + a ^ 2)) ^ 2 - v ^ 2) :=
  weier_to_huff_cleared a b u v hE

end ECDLP.R1029

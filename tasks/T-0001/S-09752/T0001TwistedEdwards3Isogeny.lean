import Mathlib.Tactic

/-!
# T-0001 Formal Reduction: Moody–Shumow Twisted Edwards 3-Isogenies, Rational Fricke Dual, Completeness Preservation, and Lossless Prime-Subgroup ECDLP Transfer

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.TwistedEdwards3Iso`.

For any commutative ring `R` (and field `K`) with parameters `a, c`, consider
the universal 3-torsion twisted Edwards family `E_{a,c}` with
`d = a * (2*c + 1) / (c^3 * (c + 2))` and its Moody–Shumow 3-isogenous codomain
`E'_{a,c}` with `d' = a * (2*c + 1)^3 / (c * (c + 2)^3)`:
  1. Smoothness & completeness preservation:
     `c^3*(c+2) - (2*c+1) = (c-1)*(c+1)^3`,
     `c*(c+2)^3 - (2*c+1)^3 = (c-1)^3*(c+1)`,
     and `d' = d * (c*(2*c+1)/(c+2))^2`, so `IsSquare d ↔ IsSquare d'` on any field.
  2. Exact rational Fricke involution `fricke c = -(c + 2) / (2*c + 1)` swapping
     `d` and `d'`.
  3. Exact 3-torsion locus `a * x3^2 = -c * (c + 2)` giving `(x3, c) ∈ E_{a,c}`
     and unified doubling `[2](x3, c) = (-x3, c)`.
  4. Unconditional `CommRing` curve preservation for the forward Moody–Shumow
     3-isogeny `phi3` and its explicit Fricke dual `phi3Hat`, via exact square
     polynomial cofactors.
  5. Exact neutral, negation, 2-torsion, pointwise 4-torsion fixity, and
     3-torsion kernel annihilation identities.
  6. Exact dual composition `phi3Hat ∘ phi3 = [+3]` matching unified twisted
     Edwards tripling `edAdd P (edDbl P)` on `E_{a,c}` over any field `K`.
  7. Lossless prime-subgroup ECDLP transfer for any `r`-torsion subgroup with
     `gcd(3, r) = 1` (algebraic reduction only; no `o(sqrt(r))` complexity claim).
-/

namespace ECDLP.TwistedEdwards3Iso

/-- Cleared-denominator source curve equation for `E_{a,c}`:
`c^3 * (c + 2) * (a * x^2 + y^2 - 1) = a * (2*c + 1) * x^2 * y^2`. -/
def edSrcEq {R : Type*} [CommRing R] (a c x y : R) : Prop :=
  c ^ 3 * (c + 2) * (a * x ^ 2 + y ^ 2 - 1) = a * (2 * c + 1) * x ^ 2 * y ^ 2

/-- Cleared-denominator codomain curve equation for `E'_{a,c}`:
`c * (c + 2)^3 * (a * X^2 + Y^2 - 1) = a * (2*c + 1)^3 * X^2 * Y^2`. -/
def edCodomEq {R : Type*} [CommRing R] (a c X Y : R) : Prop :=
  c * (c + 2) ^ 3 * (a * X ^ 2 + Y ^ 2 - 1) = a * (2 * c + 1) ^ 3 * X ^ 2 * Y ^ 2

/-- Forward Moody–Shumow 3-isogeny numerator/denominator components. -/
def phi3Nx {R : Type*} [CommRing R] (c x y : R) : R :=
  (c + 2) * x * (y ^ 2 - c ^ 2)

def phi3Dx {R : Type*} [CommRing R] (c y : R) : R :=
  c * ((2 * c + 1) * y ^ 2 - c * (c + 2))

def phi3Ny {R : Type*} [CommRing R] (c y : R) : R :=
  y * (y ^ 2 + c * (c + 2))

def phi3Dy {R : Type*} [CommRing R] (c y : R) : R :=
  (2 * c + 1) * y ^ 2 + c ^ 2

/-- Explicit Fricke dual 3-isogeny `phi3Hat` (negated `x` at `c_hat = -(c+2)/(2*c+1)`)
numerator/denominator components. -/
def phi3HatNx {R : Type*} [CommRing R] (c X Y : R) : R :=
  -c * X * ((2 * c + 1) ^ 2 * Y ^ 2 - (c + 2) ^ 2)

def phi3HatDx {R : Type*} [CommRing R] (c Y : R) : R :=
  (c + 2) * ((2 * c + 1) * Y ^ 2 - c * (c + 2))

def phi3HatNy {R : Type*} [CommRing R] (c Y : R) : R :=
  Y * ((2 * c + 1) ^ 2 * Y ^ 2 - 3 * c * (c + 2))

def phi3HatDy {R : Type*} [CommRing R] (c Y : R) : R :=
  (c + 2) ^ 2 - 3 * (2 * c + 1) * Y ^ 2

/-- Source and codomain curve parameters `d_src` and `d_codom` over a field `K`. -/
def dSrc {K : Type*} [Field K] (a c : K) : K :=
  a * (2 * c + 1) / (c ^ 3 * (c + 2))

def dCodom {K : Type*} [Field K] (a c : K) : K :=
  a * (2 * c + 1) ^ 3 / (c * (c + 2) ^ 3)

/-- Rational Moody–Shumow 3-isogeny map `phi3` over a field `K`. -/
def phi3 {K : Type*} [Field K] (c x y : K) : K × K :=
  (phi3Nx c x y / phi3Dx c y, phi3Ny c y / phi3Dy c y)

/-- Rational Fricke dual 3-isogeny map `phi3Hat` over a field `K`. -/
def phi3Hat {K : Type*} [Field K] (c X Y : K) : K × K :=
  (phi3HatNx c X Y / phi3HatDx c Y, phi3HatNy c Y / phi3HatDy c Y)

/-- Unified twisted Edwards addition over a field `K`. -/
def edAdd {K : Type*} [Field K] (a d x1 y1 x2 y2 : K) : K × K :=
  ((x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2),
   (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2))

/-- Unified twisted Edwards doubling (parameter-`d`-free on-curve form) over `K`. -/
def edDbl {K : Type*} [Field K] (a x y : K) : K × K :=
  (2 * x * y / (a * x ^ 2 + y ^ 2),
   (y ^ 2 - a * x ^ 2) / (2 - a * x ^ 2 - y ^ 2))

/-- Exact smoothness factorization of source `a - d` numerator. -/
theorem smoothness_factor_src {R : Type*} [CommRing R] (c : R) :
    c ^ 3 * (c + 2) - (2 * c + 1) = (c - 1) * (c + 1) ^ 3 := by
  ring

/-- Exact smoothness factorization of codomain `a' - d'` numerator. -/
theorem smoothness_factor_codom {R : Type*} [CommRing R] (c : R) :
    c * (c + 2) ^ 3 - (2 * c + 1) ^ 3 = (c - 1) ^ 3 * (c + 1) := by
  ring

/-- Cleared-denominator square-ratio identity linking `d` and `d'`. -/
theorem d_ratio_square_commring {R : Type*} [CommRing R] (a c : R) :
    (a * (2 * c + 1) ^ 3) * (c ^ 3 * (c + 2)) * (c + 2) ^ 2 =
      (a * (2 * c + 1)) * (c * (c + 2) ^ 3) * (c * (2 * c + 1)) ^ 2 := by
  ring

/-- Over any field, `d' = d * (c*(2*c+1)/(c+2))^2`. -/
theorem dCodom_eq_dSrc_mul_sq {K : Type*} [Field K] (a c : K)
    (hc : c ≠ 0) (hc2 : c + 2 ≠ 0) :
    dCodom a c = dSrc a c * (c * (2 * c + 1) / (c + 2)) ^ 2 := by
  unfold dCodom dSrc
  field_simp [hc, hc2]

/-- **Completeness invariance**: for `c, c+2, 2*c+1 ≠ 0` in any field `K`,
`d'` is a square iff `d` is a square. Hence every complete twisted Edwards curve
(`a` square, `d` non-square) maps to a complete 3-isogenous codomain `E'_{a,c}`. -/
theorem completeness_isSquare_iff {K : Type*} [Field K] (a c : K)
    (hc : c ≠ 0) (hc2 : c + 2 ≠ 0) (h2c1 : 2 * c + 1 ≠ 0) :
    IsSquare (dCodom a c) ↔ IsSquare (dSrc a c) := by
  rw [dCodom_eq_dSrc_mul_sq a c hc hc2]
  set u : K := c * (2 * c + 1) / (c + 2)
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero hc h2c1) hc2
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w / u, ?_⟩
    field_simp [hu]
    linear_combination hw
  · rintro ⟨w, hw⟩
    refine ⟨w * u, ?_⟩
    rw [hw]
    ring

/-- Exact rational Fricke involution `fricke c = -(c + 2) / (2*c + 1)`. -/
def fricke {K : Type*} [Field K] (c : K) : K :=
  -(c + 2) / (2 * c + 1)

theorem fricke_involutive {K : Type*} [Field K] (c : K)
    (h2c1 : 2 * c + 1 ≠ 0) (h3 : (3 : K) ≠ 0) :
    fricke (fricke c) = c := by
  unfold fricke
  have h1 : -(c + 2) / (2 * c + 1) + 2 = 3 * c / (2 * c + 1) := by
    rw [div_add' _ _ _ h2c1]
    ring
  have h2 : 2 * (-(c + 2) / (2 * c + 1)) + 1 = -3 / (2 * c + 1) := by
    rw [mul_div_assoc', div_add' _ _ _ h2c1]
    ring
  rw [h1, h2]
  rw [neg_div, neg_div, div_neg, neg_neg, div_div_div_cancel_right₀ h2c1, mul_div_cancel_left₀ c h3]

theorem fricke_swaps_dSrc_dCodom {K : Type*} [Field K] (a c : K)
    (hc : c ≠ 0) (hc2 : c + 2 ≠ 0) (h2c1 : 2 * c + 1 ≠ 0) (h3 : (3 : K) ≠ 0) :
    dSrc a (fricke c) = dCodom a c := by
  unfold dSrc dCodom fricke
  have h1 : -(c + 2) / (2 * c + 1) + 2 = 3 * c / (2 * c + 1) := by
    rw [div_add' _ _ _ h2c1]
    ring
  have h2 : 2 * (-(c + 2) / (2 * c + 1)) + 1 = -3 / (2 * c + 1) := by
    rw [mul_div_assoc', div_add' _ _ _ h2c1]
    ring
  rw [h1, h2]
  field_simp [hc, hc2, h2c1, h3]

/-- Order-3 torsion locus: `a * x3^2 = -c * (c + 2)` forces `(x3, c)` onto `E_{a,c}`. -/
theorem torsion3_on_curve {R : Type*} [CommRing R] (a c x3 : R)
    (hx3 : a * x3 ^ 2 = -c * (c + 2)) :
    edSrcEq a c x3 c := by
  unfold edSrcEq
  linear_combination c ^ 3 * (c + 2) * hx3 - (2 * c + 1) * c ^ 2 * hx3

/-- Order-3 torsion locus forces cleared-denominator unified doubling `[2](x3, c) = (-x3, c)`. -/
theorem torsion3_doubling_neg {R : Type*} [CommRing R] (a c x3 : R)
    (hx3 : a * x3 ^ 2 = -c * (c + 2)) :
    2 * x3 * c = (-x3) * (a * x3 ^ 2 + c ^ 2) ∧
      c ^ 2 - a * x3 ^ 2 = c * (2 - a * x3 ^ 2 - c ^ 2) := by
  constructor
  · linear_combination x3 * hx3
  · linear_combination (c - 1) * hx3

/-- **Unconditional `CommRing` forward curve preservation**: Moody–Shumow 3-isogeny
`phi3` maps `E_{a,c}` onto `E'_{a,c}` with exact square polynomial cofactor. -/
theorem phi3_preserves_curve {R : Type*} [CommRing R] (a c x y : R)
    (hE : edSrcEq a c x y) :
    c * (c + 2) ^ 3 *
        (a * phi3Nx c x y ^ 2 * phi3Dy c y ^ 2 +
          phi3Ny c y ^ 2 * phi3Dx c y ^ 2 -
          phi3Dx c y ^ 2 * phi3Dy c y ^ 2) =
      a * (2 * c + 1) ^ 3 * phi3Nx c x y ^ 2 * phi3Ny c y ^ 2 := by
  unfold edSrcEq at hE
  unfold phi3Nx phi3Dx phi3Ny phi3Dy
  linear_combination
    ((c + 2) * (y ^ 2 - c ^ 2) * ((2 * c + 1) * y ^ 2 - c * (c + 2))) ^ 2 * hE

/-- **Unconditional `CommRing` Fricke dual curve preservation**: `phi3Hat` maps
`E'_{a,c}` back onto `E_{a,c}` with exact square polynomial cofactor. -/
theorem phi3Hat_preserves_curve {R : Type*} [CommRing R] (a c X Y : R)
    (hE' : edCodomEq a c X Y) :
    c ^ 3 * (c + 2) *
        (a * phi3HatNx c X Y ^ 2 * phi3HatDy c Y ^ 2 +
          phi3HatNy c Y ^ 2 * phi3HatDx c Y ^ 2 -
          phi3HatDx c Y ^ 2 * phi3HatDy c Y ^ 2) =
      a * (2 * c + 1) * phi3HatNx c X Y ^ 2 * phi3HatNy c Y ^ 2 := by
  unfold edCodomEq at hE'
  unfold phi3HatNx phi3HatDx phi3HatNy phi3HatDy
  linear_combination
    (c * ((2 * c + 1) ^ 2 * Y ^ 2 - (c + 2) ^ 2) * ((2 * c + 1) * Y ^ 2 - c * (c + 2))) ^ 2 * hE'

/-- Structural symmetries and special fibers of `phi3` over any `CommRing R`:
neutral `(0, 1)`, negation `(-x, y)`, 2-torsion `(0, -1)`, pointwise 4-torsion `(x, 0)`,
and 3-torsion kernel `(x3, c) ↦ (0, 1)`. -/
theorem phi3_special_points {R : Type*} [CommRing R] (c x y : R) :
    (phi3Nx c 0 1 = 0 ∧ phi3Ny c 1 = phi3Dy c 1) ∧
    (phi3Nx c (-x) y = -phi3Nx c x y ∧ phi3Dx c y = phi3Dx c y ∧
      phi3Ny c y = phi3Ny c y ∧ phi3Dy c y = phi3Dy c y) ∧
    (phi3Nx c 0 (-1) = 0 ∧ phi3Ny c (-1) = -phi3Dy c (-1)) ∧
    (phi3Nx c x 0 = x * phi3Dx c 0 ∧ phi3Ny c 0 = 0) ∧
    (phi3Nx c x c = 0 ∧ phi3Ny c c = phi3Dy c c) := by
  unfold phi3Nx phi3Dx phi3Ny phi3Dy
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, rfl, rfl, rfl⟩,
    ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- **Exact dual composition `phi3Hat ∘ phi3 = [+3]` over any field `K`**:
For any point `(x, y)` on `E_{a,c}` where intermediate denominators are nonzero,
`phi3Hat c (phi3 c x y) = edAdd a (dSrc a c) x y (edDbl a x y)`. -/
theorem dual_composition_eq_tripling {K : Type*} [Field K] (a c x y : K)
    (hE : edSrcEq a c x y)
    (hc : c ≠ 0) (hc2 : c + 2 ≠ 0)
    (hdenE : c ^ 3 * (c + 2) - (2 * c + 1) * y ^ 2 ≠ 0)
    (hDx : phi3Dx c y ≠ 0) (hDy : phi3Dy c y ≠ 0)
    (hHatDx : phi3HatDx c (phi3Ny c y / phi3Dy c y) ≠ 0)
    (hHatDy : phi3HatDy c (phi3Ny c y / phi3Dy c y) ≠ 0)
    (hDblDx : a * x ^ 2 + y ^ 2 ≠ 0)
    (hDblDy : 2 - a * x ^ 2 - y ^ 2 ≠ 0)
    (hAddDx : 1 + dSrc a c * x * (edDbl a x y).1 * y * (edDbl a x y).2 ≠ 0)
    (hAddDy : 1 - dSrc a c * x * (edDbl a x y).1 * y * (edDbl a x y).2 ≠ 0) :
    phi3Hat c (phi3 c x y).1 (phi3 c x y).2 =
      edAdd a (dSrc a c) x y (edDbl a x y).1 (edDbl a x y).2 := by
  have hax2 : a * x ^ 2 = c ^ 3 * (c + 2) * (1 - y ^ 2) / (c ^ 3 * (c + 2) - (2 * c + 1) * y ^ 2) := by
    unfold edSrcEq at hE
    rw [eq_div_iff hdenE]
    linear_combination hE
  -- Flatten `edDbl a x y` into single fractions over `K`
  set D0 : K := c ^ 3 * (c + 2) - (2 * c + 1) * y ^ 2
  set Sx : K := c ^ 3 * (c + 2) - (2 * c + 1) * y ^ 4
  set Sy : K := c ^ 3 * (c + 2) - 2 * (2 * c + 1) * y ^ 2 + (2 * c + 1) * y ^ 4
  set Ny2 : K := 2 * c ^ 3 * (c + 2) * y ^ 2 - c ^ 3 * (c + 2) - (2 * c + 1) * y ^ 4
  have hDblDx_eq : a * x ^ 2 + y ^ 2 = Sx / D0 := by
    rw [hax2]
    field_simp [hdenE]
    ring
  have hDblDy_eq : 2 - a * x ^ 2 - y ^ 2 = Sy / D0 := by
    rw [hax2]
    field_simp [hdenE]
    ring
  have hSx : Sx ≠ 0 := by
    intro h0
    apply hDblDx
    rw [hDblDx_eq, h0, zero_div]
  have hSy : Sy ≠ 0 := by
    intro h0
    apply hDblDy
    rw [hDblDy_eq, h0, zero_div]
  have hx2_eq : (edDbl a x y).1 = 2 * x * y * D0 / Sx := by
    unfold edDbl
    dsimp only
    rw [hDblDx_eq]
    field_simp [hdenE, hSx]
  have hy2_eq : (edDbl a x y).2 = Ny2 / Sy := by
    unfold edDbl
    dsimp only
    rw [hDblDy_eq, hax2]
    field_simp [hdenE, hSy]
    ring
  -- Flatten `dSrc a c * x * x2 * y * y2` into a single fraction
  have hdx_eq :
      dSrc a c * x * (edDbl a x y).1 * y * (edDbl a x y).2 =
        2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2 / (Sx * Sy) := by
    rw [hx2_eq, hy2_eq]
    unfold dSrc
    have hpull : a * (2 * c + 1) / (c ^ 3 * (c + 2)) * x * (2 * x * y * D0 / Sx) * y * (Ny2 / Sy) =
        (2 * c + 1) / (c ^ 3 * (c + 2)) * (a * x ^ 2) * (2 * y ^ 2 * D0 / Sx) * (Ny2 / Sy) := by ring
    rw [hpull, hax2]
    field_simp [hc, hc2, hdenE, hSx, hSy]
  have hAddDx_ne : Sx * Sy + 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2 ≠ 0 := by
    intro h0
    apply hAddDx
    rw [hdx_eq]
    have hrew : 1 + 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2 / (Sx * Sy) =
        (Sx * Sy + 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2) / (Sx * Sy) := by
      field_simp [hSx, hSy]
    rw [hrew, h0, zero_div]
  have hAddDy_ne : Sx * Sy - 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2 ≠ 0 := by
    intro h0
    apply hAddDy
    rw [hdx_eq]
    have hrew : 1 - 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2 / (Sx * Sy) =
        (Sx * Sy - 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2) / (Sx * Sy) := by
      field_simp [hSx, hSy]
    rw [hrew, h0, zero_div]
  -- Flatten `phi3Hat (phi3 P)` denominators
  set N1 : K := phi3Ny c y
  set D1 : K := phi3Dy c y
  have hHatDx_ne : (c + 2) * ((2 * c + 1) * N1 ^ 2 - c * (c + 2) * D1 ^ 2) ≠ 0 := by
    intro h0
    apply hHatDx
    unfold phi3HatDx
    have hrew : (c + 2) * ((2 * c + 1) * (N1 / D1) ^ 2 - c * (c + 2)) =
        (c + 2) * ((2 * c + 1) * N1 ^ 2 - c * (c + 2) * D1 ^ 2) / D1 ^ 2 := by
      field_simp [hDy]
    rw [hrew, h0, zero_div]
  have hHatDy_ne : (c + 2) ^ 2 * D1 ^ 2 - 3 * (2 * c + 1) * N1 ^ 2 ≠ 0 := by
    intro h0
    apply hHatDy
    unfold phi3HatDy
    have hrew : (c + 2) ^ 2 - 3 * (2 * c + 1) * (N1 / D1) ^ 2 =
        ((c + 2) ^ 2 * D1 ^ 2 - 3 * (2 * c + 1) * N1 ^ 2) / D1 ^ 2 := by
      field_simp [hDy]
    rw [hrew, h0, zero_div]
  unfold phi3Hat phi3 edAdd
  apply Prod.ext
  · dsimp only
    rw [hdx_eq, hx2_eq, hy2_eq]
    have hL :
        phi3HatNx c (phi3Nx c x y / phi3Dx c y) (N1 / D1) / phi3HatDx c (N1 / D1) =
          (-c * phi3Nx c x y * ((2 * c + 1) ^ 2 * N1 ^ 2 - (c + 2) ^ 2 * D1 ^ 2)) /
            (phi3Dx c y * ((c + 2) * ((2 * c + 1) * N1 ^ 2 - c * (c + 2) * D1 ^ 2))) := by
      unfold phi3HatNx phi3HatDx
      field_simp [hDx, hDy, hHatDx_ne]
    have hR :
        (x * (Ny2 / Sy) + y * (2 * x * y * D0 / Sx)) /
            (1 + 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2 / (Sx * Sy)) =
          (x * (Ny2 * Sx + 2 * y ^ 2 * D0 * Sy)) /
            (Sx * Sy + 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2) := by
      field_simp [hSx, hSy, hAddDx_ne]
    rw [hL, hR, div_eq_div_iff (mul_ne_zero hDx hHatDx_ne) hAddDx_ne]
    unfold phi3Nx phi3Dx
    dsimp only [N1, D1, D0, Sx, Sy, Ny2]
    unfold phi3Ny phi3Dy
    ring
  · dsimp only
    rw [hdx_eq, hx2_eq, hy2_eq]
    have hL :
        phi3HatNy c (N1 / D1) / phi3HatDy c (N1 / D1) =
          (N1 * ((2 * c + 1) ^ 2 * N1 ^ 2 - 3 * c * (c + 2) * D1 ^ 2)) /
            (D1 * ((c + 2) ^ 2 * D1 ^ 2 - 3 * (2 * c + 1) * N1 ^ 2)) := by
      unfold phi3HatNy phi3HatDy
      field_simp [hDy, hHatDy_ne]
    have hnum_y :
        y * (Ny2 / Sy) - a * x * (2 * x * y * D0 / Sx) =
          (y * (Ny2 * Sx - 2 * c ^ 3 * (c + 2) * (1 - y ^ 2) * Sy)) / (Sx * Sy) := by
      have hpull : a * x * (2 * x * y * D0 / Sx) = (a * x ^ 2) * (2 * y * D0 / Sx) := by ring
      rw [hpull, hax2]
      field_simp [hdenE, hSx, hSy]
    have hR :
        (y * (Ny2 / Sy) - a * x * (2 * x * y * D0 / Sx)) /
            (1 - 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2 / (Sx * Sy)) =
          (y * (Ny2 * Sx - 2 * c ^ 3 * (c + 2) * (1 - y ^ 2) * Sy)) /
            (Sx * Sy - 2 * (2 * c + 1) * (1 - y ^ 2) * y ^ 2 * Ny2) := by
      rw [hnum_y]
      field_simp [hSx, hSy, hAddDy_ne]
    rw [hL, hR, div_eq_div_iff (mul_ne_zero hDy hHatDy_ne) hAddDy_ne]
    dsimp only [N1, D1, D0, Sx, Sy, Ny2]
    unfold phi3Ny phi3Dy
    ring

/-- **Lossless prime-subgroup ECDLP transfer**: if `phi : G →+ H` has a dual
`phiHat : H →+ G` with `phiHat (phi g) = 3 • g`, and `3` is invertible modulo
the order `r` of `P` (`3 * u = 1 + r * q`), then for any `Q ∈ G` with `r • Q = 0`
(or `Q = n • P`), the discrete logarithm is preserved identically in both directions. -/
theorem ecdlp_transfer_3isogeny {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (phi : G →+ H) (phiHat : H →+ G)
    (hdual : ∀ g : G, phiHat (phi g) = 3 • g)
    (r u q : ℕ) (hcop : 3 * u = 1 + r * q)
    (P Q : G) (hP : r • P = 0) (hQ : r • Q = 0) (n : ℕ) :
    Q = n • P ↔ phi Q = n • phi P := by
  constructor
  · intro h
    rw [h, map_nsmul]
  · intro h
    have h3 : 3 • Q = 3 • (n • P) := by
      rw [← hdual Q, h, map_nsmul, hdual P, ← mul_nsmul, ← mul_nsmul, mul_comm]
    have hinv : ∀ g : G, r • g = 0 → u • (3 • g) = g := by
      intro g hg
      rw [← mul_nsmul, hcop, add_nsmul, one_nsmul, mul_nsmul, hg, smul_zero, add_zero]
    have hnr : r • (n • P) = 0 := by
      rw [← mul_nsmul, mul_comm n r, mul_nsmul, hP, smul_zero]
    calc
      Q = u • (3 • Q) := (hinv Q hQ).symm
      _ = u • (3 • (n • P)) := by rw [h3]
      _ = n • P := hinv (n • P) hnr

end ECDLP.TwistedEdwards3Iso

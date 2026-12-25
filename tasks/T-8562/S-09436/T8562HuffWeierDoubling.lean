import Mathlib.Tactic

/-!
# T-8562 (`ECDLP.R1029.H3`): Huff-Weierstrass doubling compatibility and lossless transfer

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R1029`.  Over any `CommRing R` proves the discriminant
identity for `v^2 = u*(u+a^2)*(u+b^2)`; over any `Field K` proves
negation and doubling compatibility of the birational map
`psi : H_{a,b} -> E_{a,b}`; and over any `AddCommGroup` isomorphism
proves lossless scalar-multiplication ECDLP transfer.
-/

namespace ECDLP.R1029

/-- Huff model equation `a*x*(y^2-1) = b*y*(x^2-1)`. -/
def huffEq {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- Coefficient `A = a^2 + b^2` of `v^2 = u^3 + A*u^2 + B*u`. -/
def weierA {R : Type*} [CommRing R] (a b : R) : R := a ^ 2 + b ^ 2

/-- Coefficient `B = a^2*b^2`. -/
def weierB {R : Type*} [CommRing R] (a b : R) : R := a ^ 2 * b ^ 2

/-- First coordinate of `psi : H_{a,b} -> E_{a,b}`. -/
def psiU {K : Type*} [Field K] (a b x y : K) : K :=
  a * b * (a * y - b * x) / (a * x - b * y)

/-- Second coordinate of `psi : H_{a,b} -> E_{a,b}`. -/
def psiV {K : Type*} [Field K] (a b x y : K) : K :=
  a * b * (a ^ 2 - b ^ 2) / (a * x - b * y)

/-- Unified Huff doubling x-coordinate. -/
def huffDblX {K : Type*} [Field K] (x y : K) : K :=
  2 * x * (1 + y ^ 2) / ((1 + x ^ 2) * (1 - y ^ 2))

/-- Unified Huff doubling y-coordinate. -/
def huffDblY {K : Type*} [Field K] (x y : K) : K :=
  2 * y * (1 + x ^ 2) / ((1 - x ^ 2) * (1 + y ^ 2))

/-- Affine Weierstrass tangent doubling u-coordinate on
`v^2 = u^3 + A*u^2 + B*u`. -/
def weierDblU {K : Type*} [Field K] (a b u v : K) : K :=
  let A := weierA a b
  let B := weierB a b
  let lam := (3 * u ^ 2 + 2 * A * u + B) / (2 * v)
  lam ^ 2 - A - 2 * u

/-- Affine Weierstrass tangent doubling v-coordinate. -/
def weierDblV {K : Type*} [Field K] (a b u v : K) : K :=
  let A := weierA a b
  let B := weierB a b
  let lam := (3 * u ^ 2 + 2 * A * u + B) / (2 * v)
  let uW := lam ^ 2 - A - 2 * u
  lam * (u - uW) - v

/-- Discriminant identity for `A=a^2+b^2`, `B=a^2*b^2`. -/
theorem discriminant_identity {R : Type*} [CommRing R] (a b : R) :
    16 * (weierB a b) ^ 2 * ((weierA a b) ^ 2 - 4 * weierB a b) =
      16 * a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2 := by
  dsimp only [weierA, weierB]
  ring

/-- Negation compatibility: `psi(-x,-y) = (u,-v)`. -/
theorem psi_neg {K : Type*} [Field K] (a b x y : K)
    (hD : a * x - b * y ≠ 0) :
    psiU a b (-x) (-y) = psiU a b x y ∧
      psiV a b (-x) (-y) = -psiV a b x y := by
  have hDneg : a * (-x) - b * (-y) ≠ 0 := by
    intro h
    apply hD
    linear_combination -h
  have hD' : -(a * x) + b * y ≠ 0 := by
    intro h
    apply hD
    linear_combination -h
  constructor <;> dsimp only [psiU, psiV] <;>
    field_simp [hD, hDneg, hD'] <;> ring

/-- First coordinate of Huff-Weierstrass doubling compatibility. -/
theorem psi_dbl_fst {K : Type*} [Field K] (a b x y : K)
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (hH : huffEq a b x y)
    (hDx : (1 + x ^ 2) * (1 - y ^ 2) ≠ 0)
    (hDy : (1 - x ^ 2) * (1 + y ^ 2) ≠ 0)
    (hD : a * x - b * y ≠ 0)
    (hE : a * x * (1 - x ^ 2) * (1 + y ^ 2) ^ 2 -
      b * y * (1 + x ^ 2) ^ 2 * (1 - y ^ 2) ≠ 0) :
    psiU a b (huffDblX x y) (huffDblY x y) =
      weierDblU a b (psiU a b x y) (psiV a b x y) := by
  have hv : psiV a b x y ≠ 0 := by
    dsimp only [psiV]
    apply div_ne_zero
    · apply mul_ne_zero (mul_ne_zero ha hb)
      exact sub_ne_zero.mpr hab
    · exact hD
  have h1x2 : 1 + x ^ 2 ≠ 0 := by
    intro h; exact hDx (by rw [h, zero_mul])
  have h1y2 : 1 - y ^ 2 ≠ 0 := by
    intro h; exact hDx (by rw [h, mul_zero])
  have h1x2m : 1 - x ^ 2 ≠ 0 := by
    intro h; exact hDy (by rw [h, zero_mul])
  have h1y2p : 1 + y ^ 2 ≠ 0 := by
    intro h; exact hDy (by rw [h, mul_zero])
  have hdiff : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  dsimp only [huffEq] at hH
  dsimp only [psiU, psiV, huffDblX, huffDblY, weierDblU, weierA, weierB]
  field_simp [h2, ha, hb, hdiff, hD, hE, h1x2, h1y2, h1x2m, h1y2p, hv]
  linear_combination
    ((a - b) ^ 2 * (a + b) ^ 2 *
      (4 * a ^ 4 * x ^ 4 * y ^ 4 + 8 * a ^ 4 * x ^ 4 * y ^ 2 +
        4 * a ^ 4 * x ^ 4 - 4 * a ^ 4 * x ^ 2 * y ^ 4 -
        8 * a ^ 4 * x ^ 2 * y ^ 2 - 4 * a ^ 4 * x ^ 2 -
        4 * a ^ 3 * b * x ^ 5 * y ^ 3 + 4 * a ^ 3 * b * x ^ 3 * y ^ 5 +
        4 * a ^ 3 * b * x ^ 3 * y - 4 * a ^ 3 * b * x * y ^ 5 -
        12 * a ^ 3 * b * x * y ^ 3 - 4 * a ^ 3 * b * x * y +
        a ^ 2 * b ^ 2 * x ^ 6 * y ^ 2 - a ^ 2 * b ^ 2 * x ^ 6 -
        10 * a ^ 2 * b ^ 2 * x ^ 4 * y ^ 4 +
        a ^ 2 * b ^ 2 * x ^ 4 * y ^ 2 - 7 * a ^ 2 * b ^ 2 * x ^ 4 +
        a ^ 2 * b ^ 2 * x ^ 2 * y ^ 6 + a ^ 2 * b ^ 2 * x ^ 2 * y ^ 4 +
        38 * a ^ 2 * b ^ 2 * x ^ 2 * y ^ 2 + 8 * a ^ 2 * b ^ 2 * x ^ 2 -
        a ^ 2 * b ^ 2 * y ^ 6 - 7 * a ^ 2 * b ^ 2 * y ^ 4 +
        8 * a ^ 2 * b ^ 2 * y ^ 2 + 4 * a * b ^ 3 * x ^ 5 * y ^ 3 -
        4 * a * b ^ 3 * x ^ 5 * y - 4 * a * b ^ 3 * x ^ 3 * y ^ 5 -
        12 * a * b ^ 3 * x ^ 3 * y + 4 * a * b ^ 3 * x * y ^ 3 -
        4 * a * b ^ 3 * x * y + 4 * b ^ 4 * x ^ 4 * y ^ 4 -
        4 * b ^ 4 * x ^ 4 * y ^ 2 + 8 * b ^ 4 * x ^ 2 * y ^ 4 -
        8 * b ^ 4 * x ^ 2 * y ^ 2 + 4 * b ^ 4 * y ^ 4 -
        4 * b ^ 4 * y ^ 2)) * hH

/-- Second coordinate of Huff-Weierstrass doubling compatibility. -/
theorem psi_dbl_snd {K : Type*} [Field K] (a b x y : K)
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (hH : huffEq a b x y)
    (hDx : (1 + x ^ 2) * (1 - y ^ 2) ≠ 0)
    (hDy : (1 - x ^ 2) * (1 + y ^ 2) ≠ 0)
    (hD : a * x - b * y ≠ 0)
    (hE : a * x * (1 - x ^ 2) * (1 + y ^ 2) ^ 2 -
      b * y * (1 + x ^ 2) ^ 2 * (1 - y ^ 2) ≠ 0) :
    psiV a b (huffDblX x y) (huffDblY x y) =
      weierDblV a b (psiU a b x y) (psiV a b x y) := by
  have hv : psiV a b x y ≠ 0 := by
    dsimp only [psiV]
    apply div_ne_zero
    · apply mul_ne_zero (mul_ne_zero ha hb)
      exact sub_ne_zero.mpr hab
    · exact hD
  have h1x2 : 1 + x ^ 2 ≠ 0 := by
    intro h; exact hDx (by rw [h, zero_mul])
  have h1y2 : 1 - y ^ 2 ≠ 0 := by
    intro h; exact hDx (by rw [h, mul_zero])
  have h1x2m : 1 - x ^ 2 ≠ 0 := by
    intro h; exact hDy (by rw [h, zero_mul])
  have h1y2p : 1 + y ^ 2 ≠ 0 := by
    intro h; exact hDy (by rw [h, mul_zero])
  have hdiff : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  have hE2 : a * x * (1 + y ^ 2) ^ 2 * (1 - x ^ 2) -
      b * y * (1 + x ^ 2) ^ 2 * (1 - y ^ 2) ≠ 0 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hE
  dsimp only [huffEq] at hH
  dsimp only [psiU, psiV, huffDblX, huffDblY, weierDblV, weierA, weierB]
  field_simp [h2, ha, hb, hdiff, hD, hE, hE2, h1x2, h1y2, h1x2m, h1y2p, hv]
  linear_combination
    ((a - b) ^ 3 * (a + b) ^ 3 *
      (-8 * a ^ 6 * x ^ 5 * y ^ 5 - 16 * a ^ 6 * x ^ 5 * y ^ 3 -
        8 * a ^ 6 * x ^ 5 * y + 8 * a ^ 6 * x ^ 3 * y ^ 5 +
        16 * a ^ 6 * x ^ 3 * y ^ 3 + 8 * a ^ 6 * x ^ 3 * y +
        12 * a ^ 5 * b * x ^ 6 * y ^ 4 + 4 * a ^ 5 * b * x ^ 6 * y ^ 2 +
        8 * a ^ 5 * b * x ^ 6 - 12 * a ^ 5 * b * x ^ 4 * y ^ 6 -
        4 * a ^ 5 * b * x ^ 4 * y ^ 4 - 20 * a ^ 5 * b * x ^ 4 * y ^ 2 +
        4 * a ^ 5 * b * x ^ 4 + 12 * a ^ 5 * b * x ^ 2 * y ^ 6 +
        24 * a ^ 5 * b * x ^ 2 * y ^ 4 - 16 * a ^ 5 * b * x ^ 2 * y ^ 2 -
        12 * a ^ 5 * b * x ^ 2 - 6 * a ^ 4 * b ^ 2 * x ^ 7 * y ^ 3 +
        2 * a ^ 4 * b ^ 2 * x ^ 7 * y + 36 * a ^ 4 * b ^ 2 * x ^ 5 * y ^ 5 +
        10 * a ^ 4 * b ^ 2 * x ^ 5 * y ^ 3 + 30 * a ^ 4 * b ^ 2 * x ^ 5 * y -
        6 * a ^ 4 * b ^ 2 * x ^ 3 * y ^ 7 - 18 * a ^ 4 * b ^ 2 * x ^ 3 * y ^ 5 -
        108 * a ^ 4 * b ^ 2 * x ^ 3 * y ^ 3 - 8 * a ^ 4 * b ^ 2 * x ^ 3 * y +
        6 * a ^ 4 * b ^ 2 * x * y ^ 7 + 30 * a ^ 4 * b ^ 2 * x * y ^ 5 +
        8 * a ^ 4 * b ^ 2 * x * y ^ 3 + 24 * a ^ 4 * b ^ 2 * x * y +
        a ^ 3 * b ^ 3 * x ^ 8 * y ^ 2 - a ^ 3 * b ^ 3 * x ^ 8 -
        27 * a ^ 3 * b ^ 3 * x ^ 6 * y ^ 4 + 14 * a ^ 3 * b ^ 3 * x ^ 6 * y ^ 2 -
        11 * a ^ 3 * b ^ 3 * x ^ 6 + 27 * a ^ 3 * b ^ 3 * x ^ 4 * y ^ 6 +
        69 * a ^ 3 * b ^ 3 * x ^ 4 * y ^ 2 - a ^ 3 * b ^ 3 * x ^ 2 * y ^ 8 -
        14 * a ^ 3 * b ^ 3 * x ^ 2 * y ^ 6 - 69 * a ^ 3 * b ^ 3 * x ^ 2 * y ^ 4 +
        12 * a ^ 3 * b ^ 3 * x ^ 2 + a ^ 3 * b ^ 3 * y ^ 8 +
        11 * a ^ 3 * b ^ 3 * y ^ 6 - 12 * a ^ 3 * b ^ 3 * y ^ 2 +
        6 * a ^ 2 * b ^ 4 * x ^ 7 * y ^ 3 - 6 * a ^ 2 * b ^ 4 * x ^ 7 * y -
        36 * a ^ 2 * b ^ 4 * x ^ 5 * y ^ 5 + 18 * a ^ 2 * b ^ 4 * x ^ 5 * y ^ 3 -
        30 * a ^ 2 * b ^ 4 * x ^ 5 * y + 6 * a ^ 2 * b ^ 4 * x ^ 3 * y ^ 7 -
        10 * a ^ 2 * b ^ 4 * x ^ 3 * y ^ 5 + 108 * a ^ 2 * b ^ 4 * x ^ 3 * y ^ 3 -
        8 * a ^ 2 * b ^ 4 * x ^ 3 * y - 2 * a ^ 2 * b ^ 4 * x * y ^ 7 -
        30 * a ^ 2 * b ^ 4 * x * y ^ 5 + 8 * a ^ 2 * b ^ 4 * x * y ^ 3 -
        24 * a ^ 2 * b ^ 4 * x * y + 12 * a * b ^ 5 * x ^ 6 * y ^ 4 -
        12 * a * b ^ 5 * x ^ 6 * y ^ 2 - 12 * a * b ^ 5 * x ^ 4 * y ^ 6 +
        4 * a * b ^ 5 * x ^ 4 * y ^ 4 - 24 * a * b ^ 5 * x ^ 4 * y ^ 2 -
        4 * a * b ^ 5 * x ^ 2 * y ^ 6 + 20 * a * b ^ 5 * x ^ 2 * y ^ 4 +
        16 * a * b ^ 5 * x ^ 2 * y ^ 2 - 8 * a * b ^ 5 * y ^ 6 -
        4 * a * b ^ 5 * y ^ 4 + 12 * a * b ^ 5 * y ^ 2 +
        8 * b ^ 6 * x ^ 5 * y ^ 5 - 8 * b ^ 6 * x ^ 5 * y ^ 3 +
        16 * b ^ 6 * x ^ 3 * y ^ 5 - 16 * b ^ 6 * x ^ 3 * y ^ 3 +
        8 * b ^ 6 * x * y ^ 5 - 8 * b ^ 6 * x * y ^ 3)) * hH

/-- Packaged negation and doubling compatibility of `psi`. -/
theorem psi_doubling_compat {K : Type*} [Field K] (a b x y : K)
    (h2 : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (hH : huffEq a b x y)
    (hDx : (1 + x ^ 2) * (1 - y ^ 2) ≠ 0)
    (hDy : (1 - x ^ 2) * (1 + y ^ 2) ≠ 0)
    (hD : a * x - b * y ≠ 0)
    (hE : a * x * (1 - x ^ 2) * (1 + y ^ 2) ^ 2 -
      b * y * (1 + x ^ 2) ^ 2 * (1 - y ^ 2) ≠ 0) :
    (psiU a b (-x) (-y) = psiU a b x y ∧
      psiV a b (-x) (-y) = -psiV a b x y) ∧
    (psiU a b (huffDblX x y) (huffDblY x y) =
      weierDblU a b (psiU a b x y) (psiV a b x y) ∧
     psiV a b (huffDblX x y) (huffDblY x y) =
      weierDblV a b (psiU a b x y) (psiV a b x y)) :=
  ⟨psi_neg a b x y hD,
   ⟨psi_dbl_fst a b x y h2 ha hb hab hH hDx hDy hD hE,
    psi_dbl_snd a b x y h2 ha hb hab hH hDx hDy hD hE⟩⟩

/-- Lossless ECDLP transfer through any additive-group isomorphism. -/
theorem lossless_ecdlp_transfer {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (psi : G ≃+ H) (Q G0 : G) (k : ℕ) :
    psi Q = k • psi G0 ↔ Q = k • G0 := by
  constructor
  · intro h
    apply psi.injective
    calc
      psi Q = k • psi G0 := h
      _ = psi (k • G0) := (map_nsmul psi k G0).symm
  · intro h
    rw [h]
    exact map_nsmul psi k G0

/-- Integer-scalar form of lossless ECDLP transfer. -/
theorem lossless_ecdlp_transfer_zsmul {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (psi : G ≃+ H) (Q G0 : G) (k : ℤ) :
    psi Q = k • psi G0 ↔ Q = k • G0 := by
  constructor
  · intro h
    apply psi.injective
    calc
      psi Q = k • psi G0 := h
      _ = psi (k • G0) := (map_zsmul psi k G0).symm
  · intro h
    rw [h]
    exact map_zsmul psi k G0

/-- **T-8562 target theorem `ECDLP.R1029.H3`**: discriminant identity,
`psi` negation and doubling compatibility, and lossless ECDLP transfer. -/
theorem H3 {R : Type*} [CommRing R] (a b : R)
    {K : Type*} [Field K] (aK bK x y : K)
    (h2 : (2 : K) ≠ 0) (ha : aK ≠ 0) (hb : bK ≠ 0)
    (hab : aK ^ 2 ≠ bK ^ 2) (hH : huffEq aK bK x y)
    (hDx : (1 + x ^ 2) * (1 - y ^ 2) ≠ 0)
    (hDy : (1 - x ^ 2) * (1 + y ^ 2) ≠ 0)
    (hD : aK * x - bK * y ≠ 0)
    (hE : aK * x * (1 - x ^ 2) * (1 + y ^ 2) ^ 2 -
      bK * y * (1 + x ^ 2) ^ 2 * (1 - y ^ 2) ≠ 0)
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (psi : G ≃+ H) (Q G0 : G) (k : ℕ) :
    16 * (weierB a b) ^ 2 * ((weierA a b) ^ 2 - 4 * weierB a b) =
      16 * a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2 ∧
    (psiU aK bK (-x) (-y) = psiU aK bK x y ∧
      psiV aK bK (-x) (-y) = -psiV aK bK x y) ∧
    (psiU aK bK (huffDblX x y) (huffDblY x y) =
        weierDblU aK bK (psiU aK bK x y) (psiV aK bK x y) ∧
      psiV aK bK (huffDblX x y) (huffDblY x y) =
        weierDblV aK bK (psiU aK bK x y) (psiV aK bK x y)) ∧
    (psi Q = k • psi G0 ↔ Q = k • G0) :=
  ⟨discriminant_identity a b,
   psi_neg aK bK x y hD,
   ⟨psi_dbl_fst aK bK x y h2 ha hb hab hH hDx hDy hD hE,
    psi_dbl_snd aK bK x y h2 ha hb hab hH hDx hDy hD hE⟩,
   lossless_ecdlp_transfer psi Q G0 k⟩

end ECDLP.R1029

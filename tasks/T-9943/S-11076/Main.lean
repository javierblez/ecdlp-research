import Mathlib

namespace ECDLP.R1089

/-- Huff curve `H_{a,b} : a*x*(y^2 - 1) = b*y*(x^2 - 1)`. -/
def OnHuff {K : Type*} [Field K] (a b x y : K) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- The Weierstrass model `W_{a,b} : v^2 = u*(u + a^2)*(u + b^2)`. -/
def OnWeierHuff {K : Type*} [Field K] (a b u v : K) : Prop :=
  v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2)

/-- Forward map, u-coordinate. -/
def huffToWU {K : Type*} [Field K] (a b x y : K) : K := a * b / (x * y)

/-- Forward map, v-coordinate. -/
def huffToWV {K : Type*} [Field K] (a b x y : K) : K :=
  a * b * (a ^ 2 - b ^ 2) / (a * x - b * y)

/-- Backward map, x-coordinate. -/
def wToHuffX {K : Type*} [Field K] (a b u v : K) : K := b * (u + a ^ 2) / v

/-- Backward map, y-coordinate. -/
def wToHuffY {K : Type*} [Field K] (a b u v : K) : K := a * (u + b ^ 2) / v

/-- Short Weierstrass equation `v^2 = u^3 + A*u + B`. -/
def OnSW {K : Type*} [Field K] (A B u v : K) : Prop :=
  v ^ 2 = u ^ 3 + A * u + B

/-- Short Weierstrass coefficient `A = -(a^4 - a^2*b^2 + b^4)/3`. -/
def swA {K : Type*} [Field K] (a b : K) : K :=
  (-(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4)) / 3

/-- Short Weierstrass coefficient
`B = (a^2 + b^2)*(2*a^4 - 5*a^2*b^2 + 2*b^4)/27`. -/
def swB {K : Type*} [Field K] (a b : K) : K :=
  ((a ^ 2 + b ^ 2) * (2 * a ^ 4 - 5 * a ^ 2 * b ^ 2 + 2 * b ^ 4)) / 27

/-- Shifted short-Weierstrass coordinate `X = u + (a^2 + b^2)/3`. -/
def wToSWX {K : Type*} [Field K] (a b u : K) : K :=
  u + (a ^ 2 + b ^ 2) / 3

theorem huffToWU_neg {K : Type*} [Field K] (a b x y : K) :
    huffToWU a b (-x) (-y) = huffToWU a b x y := by
  unfold huffToWU
  have h : (-x) * (-y) = x * y := by ring
  rw [h]

theorem huffToWV_neg {K : Type*} [Field K] (a b x y : K) :
    huffToWV a b (-x) (-y) = -huffToWV a b x y := by
  unfold huffToWV
  have h : a * (-x) - b * (-y) = -(a * x - b * y) := by ring
  rw [h]
  rw [div_neg]

theorem wToHuffX_neg {K : Type*} [Field K] (a b u v : K) :
    wToHuffX a b u (-v) = -wToHuffX a b u v := by
  unfold wToHuffX
  rw [div_neg]

theorem wToHuffY_neg {K : Type*} [Field K] (a b u v : K) :
    wToHuffY a b u (-v) = -wToHuffY a b u v := by
  unfold wToHuffY
  rw [div_neg]

private theorem twentySeven_ne_zero {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    (27 : K) ≠ 0 := by
  have h27eq : (27 : K) = (3 : K) * (3 : K) * (3 : K) := by norm_num
  rw [h27eq]
  exact mul_ne_zero (mul_ne_zero h3 h3) h3

theorem shift_poly {K : Type*} [Field K] (a b u : K) (h3 : (3 : K) ≠ 0) :
    wToSWX a b u ^ 3 + swA a b * wToSWX a b u + swB a b
      = u * (u + a ^ 2) * (u + b ^ 2) := by
  have h27 : (27 : K) ≠ 0 := twentySeven_ne_zero h3
  unfold wToSWX swA swB
  field_simp [h3, h27]
  ring

theorem shift_equiv {K : Type*} [Field K] (a b u v : K) (h3 : (3 : K) ≠ 0) :
    OnWeierHuff a b u v ↔ OnSW (swA a b) (swB a b) (wToSWX a b u) v := by
  unfold OnWeierHuff OnSW
  rw [shift_poly a b u h3]

theorem disc_identity {K : Type*} [Field K] (a b : K) (h3 : (3 : K) ≠ 0) :
    -(4 * (swA a b) ^ 3 + 27 * (swB a b) ^ 2)
      = a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2 := by
  have h27 : (27 : K) ≠ 0 := twentySeven_ne_zero h3
  unfold swA swB
  field_simp [h3, h27]
  ring

/-- `H3 K`: negation-equivariance of all four birational coordinate maps,
the exact short-Weierstrass shift equivalence, and the exact discriminant
identity. -/
def H3 (K : Type*) [Field K] : Prop :=
  (∀ a b x y : K, huffToWU a b (-x) (-y) = huffToWU a b x y) ∧
  (∀ a b x y : K, huffToWV a b (-x) (-y) = -huffToWV a b x y) ∧
  (∀ a b u v : K, wToHuffX a b u (-v) = -wToHuffX a b u v) ∧
  (∀ a b u v : K, wToHuffY a b u (-v) = -wToHuffY a b u v) ∧
  (∀ a b u v : K, (3 : K) ≠ 0 →
    (OnWeierHuff a b u v ↔ OnSW (swA a b) (swB a b) (wToSWX a b u) v)) ∧
  (∀ a b : K, (3 : K) ≠ 0 →
    -(4 * (swA a b) ^ 3 + 27 * (swB a b) ^ 2)
      = a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2)

/-- The conjunction `H3` holds over every field. -/
theorem H3_proved (K : Type*) [Field K] : H3 K :=
  ⟨fun a b x y => huffToWU_neg a b x y,
   fun a b x y => huffToWV_neg a b x y,
   fun a b u v => wToHuffX_neg a b u v,
   fun a b u v => wToHuffY_neg a b u v,
   fun a b u v h3 => shift_equiv a b u v h3,
   fun a b h3 => disc_identity a b h3⟩

end ECDLP.R1089

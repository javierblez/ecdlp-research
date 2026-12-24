import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Montgomery Curves, `a24` `xDBL`, `xADD` Differential Identities & Ladder Invariant (`T-7901` / `R990`)

Formalizes over any `[CommRing R]` (and `[Field F]`, `[AddCommGroup G]`):
1. `mont_to_weierstrass`: exact integer birational map from the Montgomery curve
   `B * y^2 = x^3 + A * x^2 + x` to short Weierstrass form
   `Y_W^2 = X_W^3 + 27 * B^2 * (3 - A^2) * X_W + 27 * B^3 * (2 * A^3 - 9 * A)`
   (plus the standard field division form).
2. `mont_xdbl_a24_identity`: exact `a24 = (A + 2) / 4` projective `xDBL` identity
   `X₂ = (X^2 - Z^2)^2` and `Z₂ = 4 * X * Z * (X^2 + A * X * Z + Z^2)`.
3. `mont_xadd_num_identity`, `mont_xadd_den_identity`, `mont_xadd_identities`:
   the `xADD` differential-addition numerator `4 * (X₁ * X₂ - Z₁ * Z₂)^2` and
   denominator `4 * (X₁ * Z₂ - Z₁ * X₂)^2` identities, plus the exact affine
   Montgomery differential-addition relation `x(P+Q) * x(P-Q) * (x₁ - x₂)^2 = (x₁*x₂ - 1)^2`.
4. `mont_ladder_correct`: inductive correctness and constant difference `R₁ - R₀ = P`
   of the constant-time Montgomery ladder across arbitrary MSB-first bit lists.
-/

namespace ECDLP.R990

section MontgomeryAlgebra

variable {R : Type*} [CommRing R]

/-- Exact polynomial identity linking the Montgomery curve `B * y^2 = x^3 + A * x^2 + x`
to its denominator-free short Weierstrass image `(X_W, Y_W) = (3*B*(3*x + A), 27*B^2*y)`. -/
theorem mont_to_weierstrass_poly_id (A B x y : R) :
    let X_W := 3 * B * (3 * x + A)
    let Y_W := 27 * B ^ 2 * y
    let a_W := 27 * B ^ 2 * (3 - A ^ 2)
    let b_W := 27 * B ^ 3 * (2 * A ^ 3 - 9 * A)
    Y_W ^ 2 - (X_W ^ 3 + a_W * X_W + b_W) =
      729 * B ^ 3 * (B * y ^ 2 - (x ^ 3 + A * x ^ 2 + x)) := by
  dsimp only
  ring

/-- Integer birational map from Montgomery curve `B * y^2 = x^3 + A * x^2 + x` to
short Weierstrass curve `Y_W^2 = X_W^3 + a_W * X_W + b_W`. -/
theorem mont_to_weierstrass (A B x y : R)
    (h : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    let X_W := 3 * B * (3 * x + A)
    let Y_W := 27 * B ^ 2 * y
    let a_W := 27 * B ^ 2 * (3 - A ^ 2)
    let b_W := 27 * B ^ 3 * (2 * A ^ 3 - 9 * A)
    Y_W ^ 2 = X_W ^ 3 + a_W * X_W + b_W := by
  dsimp only
  linear_combination 729 * B ^ 3 * h

/-- Standard field birational map `(x, y) ↦ (x / B + A / (3*B), y / B)` from
`B * y^2 = x^3 + A * x^2 + x` to `Y^2 = X^3 + ((3 - A^2)/(3*B^2))*X + (2*A^3 - 9*A)/(27*B^3)`. -/
theorem mont_to_weierstrass_field {F : Type*} [Field F] (A B x y : F)
    (hB : B ≠ 0) (h3 : (3 : F) ≠ 0)
    (h : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    let X := x / B + A / (3 * B)
    let Y := y / B
    let a_W := (3 - A ^ 2) / (3 * B ^ 2)
    let b_W := (2 * A ^ 3 - 9 * A) / (27 * B ^ 3)
    Y ^ 2 = X ^ 3 + a_W * X + b_W := by
  have h27 : (27 : F) ≠ 0 := by
    have hpow : (27 : F) = (3 : F) ^ 3 := by ring
    rw [hpow]
    exact pow_ne_zero 3 h3
  dsimp only
  field_simp [hB, h3, h27]
  linear_combination 729 * h

/-- Projective `x`-only Montgomery doubling step `xDBL` parameterized by `a24 = (A + 2)/4`. -/
def montXDBL (a24 X Z : R) : R × R :=
  let sumSq := (X + Z) ^ 2
  let diffSq := (X - Z) ^ 2
  let E := sumSq - diffSq
  (sumSq * diffSq, E * (diffSq + a24 * E))

/-- Exact `xDBL` `a24` identity: whenever `4 * a24 = A + 2`, the `a24`-parameterized
`xDBL` formula computes `X₂ = (X^2 - Z^2)^2` and `Z₂ = 4 * X * Z * (X^2 + A * X * Z + Z^2)`. -/
theorem mont_xdbl_a24_identity (A a24 X Z : R) (ha24 : 4 * a24 = A + 2) :
    montXDBL a24 X Z =
      ((X ^ 2 - Z ^ 2) ^ 2, 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2)) := by
  dsimp only [montXDBL]
  refine Prod.ext (by ring) ?_
  linear_combination 4 * X ^ 2 * Z ^ 2 * ha24

/-- Projective `x`-only differential addition step `xADD` given `(X₁, Z₁)`, `(X₂, Z₂)`,
and base difference `(X₀, Z₀)`. -/
def montXADD (X₀ Z₀ X₁ Z₁ X₂ Z₂ : R) : R × R :=
  let da := (X₁ - Z₁) * (X₂ + Z₂)
  let cb := (X₁ + Z₁) * (X₂ - Z₂)
  (Z₀ * (da + cb) ^ 2, X₀ * (da - cb) ^ 2)

/-- `xADD` differential-addition numerator identity:
`((X₁ - Z₁)*(X₂ + Z₂) + (X₁ + Z₁)*(X₂ - Z₂))^2 = 4 * (X₁ * X₂ - Z₁ * Z₂)^2`. -/
theorem mont_xadd_num_identity (X₁ Z₁ X₂ Z₂ : R) :
    ((X₁ - Z₁) * (X₂ + Z₂) + (X₁ + Z₁) * (X₂ - Z₂)) ^ 2 =
      4 * (X₁ * X₂ - Z₁ * Z₂) ^ 2 := by
  ring

/-- `xADD` differential-addition denominator identity:
`((X₁ - Z₁)*(X₂ + Z₂) - (X₁ + Z₁)*(X₂ - Z₂))^2 = 4 * (X₁ * Z₂ - Z₁ * X₂)^2`. -/
theorem mont_xadd_den_identity (X₁ Z₁ X₂ Z₂ : R) :
    ((X₁ - Z₁) * (X₂ + Z₂) - (X₁ + Z₁) * (X₂ - Z₂)) ^ 2 =
      4 * (X₁ * Z₂ - Z₁ * X₂) ^ 2 := by
  ring

/-- Packaged `xADD` numerator and denominator identities together with the explicit
`montXADD` output form `(4 * Z₀ * (X₁*X₂ - Z₁*Z₂)^2, 4 * X₀ * (X₁*Z₂ - Z₁*X₂)^2)`. -/
theorem mont_xadd_identities (X₀ Z₀ X₁ Z₁ X₂ Z₂ : R) :
    ((X₁ - Z₁) * (X₂ + Z₂) + (X₁ + Z₁) * (X₂ - Z₂)) ^ 2 = 4 * (X₁ * X₂ - Z₁ * Z₂) ^ 2 ∧
    ((X₁ - Z₁) * (X₂ + Z₂) - (X₁ + Z₁) * (X₂ - Z₂)) ^ 2 = 4 * (X₁ * Z₂ - Z₁ * X₂) ^ 2 ∧
    montXADD X₀ Z₀ X₁ Z₁ X₂ Z₂ =
      (4 * Z₀ * (X₁ * X₂ - Z₁ * Z₂) ^ 2, 4 * X₀ * (X₁ * Z₂ - Z₁ * X₂) ^ 2) := by
  refine ⟨by ring, by ring, ?_⟩
  dsimp only [montXADD]
  refine Prod.ext (by ring) (by ring)

/-- Exact affine Montgomery differential-addition relation on `B * y^2 = x^3 + A * x^2 + x`:
clearing the denominator `(x₂ - x₁)^2` of `x(P + Q)` and `x(P - Q)`, their product satisfies
`N_+ * N_- = (x₁ * x₂ - 1)^2 * (x₂ - x₁)^2`, justifying `x(P + Q) * x(P - Q) = ((x₁*x₂ - 1)/(x₁ - x₂))^2`. -/
theorem mont_affine_diff_add_law (A B x₁ y₁ x₂ y₂ : R)
    (h1 : B * y₁ ^ 2 = x₁ ^ 3 + A * x₁ ^ 2 + x₁)
    (h2 : B * y₂ ^ 2 = x₂ ^ 3 + A * x₂ ^ 2 + x₂) :
    (B * (y₂ - y₁) ^ 2 - (A + x₁ + x₂) * (x₂ - x₁) ^ 2) *
      (B * (y₂ + y₁) ^ 2 - (A + x₁ + x₂) * (x₂ - x₁) ^ 2) =
      (x₁ * x₂ - 1) ^ 2 * (x₂ - x₁) ^ 2 := by
  linear_combination
    (B * y₁ ^ 2 + x₁ ^ 3 + A * x₁ ^ 2 + x₁ - 2 * B * y₂ ^ 2 - 2 * (A + x₁ + x₂) * (x₂ - x₁) ^ 2) * h1 +
    (B * y₂ ^ 2 + x₂ ^ 3 + A * x₂ ^ 2 + x₂ - 2 * (x₁ ^ 3 + A * x₁ ^ 2 + x₁) - 2 * (A + x₁ + x₂) * (x₂ - x₁) ^ 2) * h2

end MontgomeryAlgebra

section MontgomeryLadder

variable {G : Type*} [AddCommGroup G]

/-- One constant-time Montgomery ladder step on `(R₀, R₁)` driven by a bit `b`. -/
def montLadderStep (R₀ R₁ : G) (b : Bool) : G × G :=
  if b then (R₀ + R₁, R₁ + R₁) else (R₀ + R₀, R₀ + R₁)

/-- MSB-first Montgomery ladder over a list of bits `bits : List Bool`. -/
def montLadderAux (R₀ R₁ : G) : List Bool → G × G
  | [] => (R₀, R₁)
  | b :: bs =>
    let p := montLadderStep R₀ R₁ b
    montLadderAux p.1 p.2 bs

/-- MSB-first binary evaluation of a bit list starting from accumulator `acc`. -/
def evalBitsAux (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs => evalBitsAux (2 * acc + if b then 1 else 0) bs

/-- Single-step ladder invariant: if `(R₀, R₁) = (k • P, (k + 1) • P)`, then one
`montLadderStep` produces `((2*k + bit) • P, (2*k + bit + 1) • P)` and preserves `R₁' - R₀' = P`. -/
theorem mont_ladder_step_invariant (P : G) (k : ℕ) (b : Bool) :
    let p := montLadderStep (k • P) ((k + 1) • P) b
    let k' := 2 * k + if b then 1 else 0
    p.1 = k' • P ∧ p.2 = (k' + 1) • P ∧ p.2 - p.1 = P := by
  cases b
  · have h1 : (montLadderStep (k • P) ((k + 1) • P) false).1 = (2 * k + 0) • P := by
      change k • P + k • P = (2 * k + 0) • P
      rw [← add_nsmul]
      congr 1
      omega
    have h2 : (montLadderStep (k • P) ((k + 1) • P) false).2 = (2 * k + 0 + 1) • P := by
      change k • P + (k + 1) • P = (2 * k + 0 + 1) • P
      rw [← add_nsmul]
      congr 1
      omega
    refine ⟨h1, h2, ?_⟩
    rw [h1, h2, add_nsmul, one_nsmul, add_sub_cancel_left]
  · have h1 : (montLadderStep (k • P) ((k + 1) • P) true).1 = (2 * k + 1) • P := by
      change k • P + (k + 1) • P = (2 * k + 1) • P
      rw [← add_nsmul]
      congr 1
      omega
    have h2 : (montLadderStep (k • P) ((k + 1) • P) true).2 = (2 * k + 1 + 1) • P := by
      change (k + 1) • P + (k + 1) • P = (2 * k + 1 + 1) • P
      rw [← add_nsmul]
      congr 1
      omega
    refine ⟨h1, h2, ?_⟩
    rw [h1, h2, add_nsmul, one_nsmul, add_sub_cancel_left]

/-- Inductive ladder invariant across an arbitrary MSB-first bit list `bits : List Bool`. -/
theorem mont_ladder_invariant (P : G) :
    ∀ (bits : List Bool) (k : ℕ),
      let p := montLadderAux (k • P) ((k + 1) • P) bits
      p.1 = (evalBitsAux k bits) • P ∧
      p.2 = (evalBitsAux k bits + 1) • P ∧
      p.2 - p.1 = P
  | [], k => by
    dsimp only [montLadderAux, evalBitsAux]
    refine ⟨rfl, rfl, ?_⟩
    rw [add_nsmul, one_nsmul]
    abel
  | b :: bs, k => by
    dsimp only [montLadderAux, evalBitsAux]
    have hstep := mont_ladder_step_invariant P k b
    rcases hstep with ⟨h1, h2, _⟩
    rw [h1, h2]
    exact mont_ladder_invariant P bs (2 * k + if b then 1 else 0)

/-- Main correctness theorem for the constant-time Montgomery ladder starting from `(0, P)`:
after processing any MSB-first bit list `bits`, the ladder returns `(n • P, (n + 1) • P)`
with `R₁ - R₀ = P`, where `n = evalBitsAux 0 bits`. -/
theorem mont_ladder_correct (P : G) (bits : List Bool) :
    let p := montLadderAux 0 P bits
    let n := evalBitsAux 0 bits
    p.1 = n • P ∧ p.2 = (n + 1) • P ∧ p.2 - p.1 = P := by
  have h := mont_ladder_invariant P bits 0
  simpa using h

end MontgomeryLadder

end ECDLP.R990

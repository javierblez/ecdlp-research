import Mathlib.Tactic

namespace ECDLP.R1068

/-- Short-Weierstrass discriminant Δ(a, b) = -16 (4 a^3 + 27 b^2). -/
def swDisc {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- Short-Weierstrass j-invariant j(a, b) = 1728 * 4 a^3 / (4 a^3 + 27 b^2). -/
def swJInv {F : Type*} [Field F] (a b : F) : F :=
  1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)

/-- Ring-level quadratic-twist forward soundness over any commutative ring R:
if s^2 = d and y^2 = x^3 + a x + b, then (s^2 x, s^3 y) lies on E^d_{a,b}. -/
theorem twist_forward_commring {R : Type*} [CommRing R] (a b d s x y : R)
    (hs : s ^ 2 = d) (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    (s ^ 3 * y) ^ 2 = (s ^ 2 * x) ^ 3 + (d ^ 2 * a) * (s ^ 2 * x) + d ^ 3 * b := by
  rw [← hs]
  linear_combination s ^ 6 * hcurve

/-- Reduction contract ECDLP.R1068.H1: for any field F and a, b, d, s, x, y ∈ F with
s^2 = d and y^2 = x^3 + a x + b, the quadratic-twist map (x, y) ↦ (s^2 x, s^3 y) lands
on E^d_{a,b} : Y^2 = X^3 + (d^2 a) X + d^3 b. -/
theorem H1 {F : Type*} [Field F] (a b d s x y : F)
    (hs : s ^ 2 = d) (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    (s ^ 3 * y) ^ 2 = (s ^ 2 * x) ^ 3 + (d ^ 2 * a) * (s ^ 2 * x) + d ^ 3 * b :=
  twist_forward_commring a b d s x y hs hcurve

/-- Inverse quadratic-twist soundness: when s ≠ 0 and s^2 = d, (X, Y) ↦ (X/s^2, Y/s^3)
maps E^d_{a,b} back onto E_{a,b}. -/
theorem twist_inverse_field {F : Type*} [Field F] {a b d s X Y : F}
    (hs0 : s ≠ 0) (hs : s ^ 2 = d)
    (hcurve : Y ^ 2 = X ^ 3 + (d ^ 2 * a) * X + d ^ 3 * b) :
    (Y / s ^ 3) ^ 2 = (X / s ^ 2) ^ 3 + a * (X / s ^ 2) + b := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
  rw [← hs] at hcurve
  field_simp [hs2, hs3]
  linear_combination hcurve

/-- Two-sided inverse bijection between (s^2 x, s^3 y) and (X/s^2, Y/s^3) for s ≠ 0. -/
theorem twist_bijection {F : Type*} [Field F] {s : F} (hs0 : s ≠ 0) (x y X Y : F) :
    ((s ^ 2 * x) / s ^ 2 = x ∧ (s ^ 3 * y) / s ^ 3 = y) ∧
    (s ^ 2 * (X / s ^ 2) = X ∧ s ^ 3 * (Y / s ^ 3) = Y) := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
  exact ⟨⟨mul_div_cancel_left₀ x hs2, mul_div_cancel_left₀ y hs3⟩,
    ⟨mul_div_cancel₀ X hs2, mul_div_cancel₀ Y hs3⟩⟩

/-- Discriminant scaling: Δ(E^d_{a,b}) = d^6 * Δ(E_{a,b}) over any commutative ring R. -/
theorem twist_discriminant {R : Type*} [CommRing R] (a b d : R) :
    swDisc (d ^ 2 * a) (d ^ 3 * b) = d ^ 6 * swDisc a b := by
  unfold swDisc
  ring

/-- j-invariant invariance: j(E^d_{a,b}) = j(E_{a,b}) whenever d ≠ 0 and 4a^3 + 27b^2 ≠ 0. -/
theorem twist_j_invariant {F : Type*} [Field F] {a b d : F}
    (hd : d ≠ 0) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    swJInv (d ^ 2 * a) (d ^ 3 * b) = swJInv a b := by
  unfold swJInv
  have hd6 : d ^ 6 ≠ 0 := pow_ne_zero 6 hd
  have hden : 4 * (d ^ 2 * a) ^ 3 + 27 * (d ^ 3 * b) ^ 2 =
      d ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  rw [hden]
  have hden_ne : d ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) ≠ 0 := mul_ne_zero hd6 hdisc
  field_simp [hdisc, hden_ne]

/-- Chord-addition group homomorphism preservation: (x, y) ↦ (s^2 x, s^3 y) preserves
chord slope (lam' = s * lam) and chord addition over any commutative ring R. -/
theorem twist_preserves_chord {R : Type*} [CommRing R] {s x₁ y₁ x₂ y₂ lam x₃ y₃ : R}
    (hchord : lam * (x₂ - x₁) = y₂ - y₁)
    (hx3 : x₃ = lam ^ 2 - x₁ - x₂)
    (hy3 : y₃ = lam * (x₁ - x₃) - y₁) :
    (s * lam) * (s ^ 2 * x₂ - s ^ 2 * x₁) = s ^ 3 * y₂ - s ^ 3 * y₁ ∧
    s ^ 2 * x₃ = (s * lam) ^ 2 - s ^ 2 * x₁ - s ^ 2 * x₂ ∧
    s ^ 3 * y₃ = (s * lam) * (s ^ 2 * x₁ - s ^ 2 * x₃) - s ^ 3 * y₁ := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination s ^ 3 * hchord
  · linear_combination s ^ 2 * hx3
  · linear_combination s ^ 3 * hy3

/-- Tangent-doubling group homomorphism preservation on E^d_{a,b} over any CommRing R. -/
theorem twist_preserves_tangent {R : Type*} [CommRing R] {a d s x₁ y₁ lam : R}
    (hs : s ^ 2 = d) (htan : 2 * lam * y₁ = 3 * x₁ ^ 2 + a) :
    2 * (s * lam) * (s ^ 3 * y₁) = 3 * (s ^ 2 * x₁) ^ 2 + d ^ 2 * a := by
  rw [← hs]
  linear_combination s ^ 4 * htan

/-- Non-square x-fiber model identity over any field F with d ≠ 0:
writing X = d * x on E^d_{a,b}, Y^2 = X^3 + d^2 a X + d^3 b iff d * (Y / d^2)^2 = x^3 + a x + b,
showing how a non-square d swaps quadratic-residue and non-residue x-fibers. -/
theorem twist_x_fiber_iff {F : Type*} [Field F] {a b d x Y : F} (hd : d ≠ 0) :
    Y ^ 2 = (d * x) ^ 3 + (d ^ 2 * a) * (d * x) + d ^ 3 * b ↔
      d * (Y / d ^ 2) ^ 2 = x ^ 3 + a * x + b := by
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  constructor
  · intro h
    field_simp [hd, hd2]
    linear_combination h
  · intro h
    have hmul : d ^ 3 * (d * (Y / d ^ 2) ^ 2) = d ^ 3 * (x ^ 3 + a * x + b) :=
      congrArg (d ^ 3 * ·) h
    field_simp [hd, hd2] at hmul
    linear_combination hmul

/-- Double-twist composition: twisting E^{d₁}_{a,b} by d₂ yields E^{d₁ * d₂}_{a,b}. -/
theorem twist_compose_coeffs {R : Type*} [CommRing R] (a b d₁ d₂ : R) :
    d₂ ^ 2 * (d₁ ^ 2 * a) = (d₁ * d₂) ^ 2 * a ∧
    d₂ ^ 3 * (d₁ ^ 3 * b) = (d₁ * d₂) ^ 3 * b :=
  ⟨by ring, by ring⟩

/-- Double twist by the same d is canonically isomorphic back to E_{a,b} over the base
field F (no square root required) via (x, y) ↦ (d^2 x, d^3 y). -/
theorem double_twist_rational_iso {R : Type*} [CommRing R] (a b d x y : R)
    (hcurve : y ^ 2 = x ^ 3 + a * x + b) :
    (d ^ 3 * y) ^ 2 = (d ^ 2 * x) ^ 3 + ((d ^ 2) ^ 2 * a) * (d ^ 2 * x) + (d ^ 2) ^ 3 * b :=
  twist_forward_commring a b (d ^ 2) d x y rfl hcurve

end ECDLP.R1068

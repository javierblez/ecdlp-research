import Mathlib

/-!
# T-7997: RFC 9380 Simplified-SWU Master Identity, Opposite Legendre Coverage & Exceptional Fallback

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) covering:
1. `swu_master_identity`: on `y^2 = g(x) = x^3 + A*x + B` over any `[Field F]` with `A ≠ 0`
   and `t^2 + t ≠ 0`, setting `x1 = -(B / A) * (1 + (t^2 + t)⁻¹)` and `x2 = t * x1` yields
   `g(x2) = t^3 * g(x1)`.
2. `swu_projective_form_eq`: the RFC 9380 constant-time rational form
   `(-B * (t^2 + t + 1)) / (A * (t^2 + t))` equals `-(B / A) * (1 + (t^2 + t)⁻¹)`.
3. `swu_cubic_scaling_mod`: in `ZMod p` (prime `p`), for `t = Z * u^2` with `t^2 + t ≠ 0`,
   `g(Z * u^2 * x1) = (Z * u^2)^3 * g(x1) = Z * (Z * u^3)^2 * g(x1)`.
4. `swu_product_quad_char_mod` & `swu_coverage_at_least_one_square`: in `ZMod p` (odd prime `p`),
   if `Z` is a quadratic non-residue (`legendreSym p Z = -1`), `u ≠ 0`, `t^2 + t ≠ 0`, and
   `g(x1) ≠ 0`, then `legendreSym p (g x1) * legendreSym p (g x2) = -1` (opposite Legendre
   characters), and for ALL `u` with `t^2 + t ≠ 0`, at least one of `g(x1), g(x2)` is a square!
5. `swu_exceptional_denom_iff`, `swu_exceptional_sq_add_iff`, and
   `swu_exceptional_fallback_well_defined`: proves `t * (t + 1) = 0 ↔ t = 0 ∨ t = -1`,
   `t^2 + t = 0 ↔ t = 0 ∨ t = -1`, and that the RFC 9380 fallback `x1 = B / (Z * A)` has
   nonzero denominator `Z * A ≠ 0` whenever `Z ≠ 0` and `A ≠ 0`.
-/

namespace SimplifiedSWU

section FieldIdentities

variable {F : Type*} [Field F]

/-- Weierstrass RHS polynomial `g(x) = x^3 + A * x + B`. -/
def swuG (A B x : F) : F :=
  x ^ 3 + A * x + B

/-- Simplified-SWU first candidate abscissa `x1 = -(B / A) * (1 + (t^2 + t)⁻¹)`. -/
def swuX1 (A B t : F) : F :=
  -(B / A) * (1 + (t ^ 2 + t)⁻¹)

/-- **Simplified-SWU Master Identity**: for `A ≠ 0` and `t^2 + t ≠ 0`,
`g(t * x1) = t^3 * g(x1)`. -/
theorem swu_master_identity (A B t : F) (hA : A ≠ 0) (ht : t ^ 2 + t ≠ 0) :
    swuG A B (t * swuX1 A B t) = t ^ 3 * swuG A B (swuX1 A B t) := by
  dsimp only [swuG, swuX1]
  have hAx : A * (-(B / A) * (1 + (t ^ 2 + t)⁻¹)) = -B * (1 + (t ^ 2 + t)⁻¹) := by
    field_simp [hA]
  have hdiff :
      ((t * (-(B / A) * (1 + (t ^ 2 + t)⁻¹))) ^ 3 +
          A * (t * (-(B / A) * (1 + (t ^ 2 + t)⁻¹))) + B) -
        t ^ 3 * ((-(B / A) * (1 + (t ^ 2 + t)⁻¹)) ^ 3 +
          A * (-(B / A) * (1 + (t ^ 2 + t)⁻¹)) + B) =
      (A * (-(B / A) * (1 + (t ^ 2 + t)⁻¹))) * t * (1 - t ^ 2) + B * (1 - t ^ 3) := by
    ring
  apply sub_eq_zero.mp
  rw [hdiff, hAx]
  generalize hD : t ^ 2 + t = D at ht ⊢
  field_simp [ht]
  rw [← hD]
  ring

/-- Constant-time projective SSWU rational expression matches `swuX1`. -/
theorem swu_projective_form_eq (A B t : F) (hA : A ≠ 0) (ht : t ^ 2 + t ≠ 0) :
    -(B * (t ^ 2 + t + 1)) / (A * (t ^ 2 + t)) = swuX1 A B t := by
  dsimp only [swuX1]
  generalize hD : t ^ 2 + t = D at ht ⊢
  field_simp [hA, ht]

/-- **SWU exceptional denominator classification**: `t * (t + 1) = 0 ↔ t = 0 ∨ t = -1`. -/
theorem swu_exceptional_denom_iff (t : F) :
    t * (t + 1) = 0 ↔ t = 0 ∨ t = -1 := by
  rw [mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- Equivalent form for `t^2 + t`: `t^2 + t = 0 ↔ t = 0 ∨ t = -1`. -/
theorem swu_exceptional_sq_add_iff (t : F) :
    t ^ 2 + t = 0 ↔ t = 0 ∨ t = -1 := by
  have hfac : t ^ 2 + t = t * (t + 1) := by ring
  rw [hfac]
  exact swu_exceptional_denom_iff t

/-- **Exceptional fallback well-definedness**: when `t = 0 ∨ t = -1`, `t^2 + t = 0`,
and the RFC 9380 fallback `x1_exc = B / (Z * A)` has nonzero denominator `Z * A ≠ 0`
whenever `Z ≠ 0` and `A ≠ 0`. -/
theorem swu_exceptional_fallback_well_defined (A Z t : F)
    (hA : A ≠ 0) (hZ : Z ≠ 0) (hexc : t = 0 ∨ t = -1) :
    t ^ 2 + t = 0 ∧ Z * A ≠ 0 := by
  exact ⟨(swu_exceptional_sq_add_iff t).mpr hexc, mul_ne_zero hZ hA⟩

end FieldIdentities

section PrimeFieldCoverage

/-- **Simplified-SWU cubic scaling in `ZMod p`**: with `t = Z * u^2`, `A ≠ 0`, and `t^2 + t ≠ 0`,
`g(x2) = (Z * u^2)^3 * g(x1) = Z * (Z * u^3)^2 * g(x1)`. -/
theorem swu_cubic_scaling_mod {p : ℕ} [Fact p.Prime]
    (A B Z u : ZMod p) (hA : A ≠ 0) (ht : (Z * u ^ 2) ^ 2 + Z * u ^ 2 ≠ 0) :
    let t : ZMod p := Z * u ^ 2
    let x1 : ZMod p := swuX1 A B t
    let x2 : ZMod p := t * x1
    swuG A B x2 = (Z * u ^ 2) ^ 3 * swuG A B x1 ∧
    swuG A B x2 = Z * (Z * u ^ 3) ^ 2 * swuG A B x1 := by
  dsimp only
  have hmain := swu_master_identity A B (Z * u ^ 2) hA ht
  refine ⟨hmain, ?_⟩
  rw [hmain]
  ring

/-- **Opposite quadratic character (Legendre symbol) in `ZMod p`**:
if `Z` is a non-square (`legendreSym p Z = -1`), `u ≠ 0`, `A ≠ 0`, `t^2 + t ≠ 0`, and
`g(x1) ≠ 0`, then `legendreSym p (g x1) * legendreSym p (g x2) = -1` (and
`legendreSym p (g x2) = - legendreSym p (g x1)`). -/
theorem swu_product_quad_char_mod {p : ℕ} [Fact p.Prime]
    (A B Z u : ℤ)
    (hA : (A : ZMod p) ≠ 0)
    (hZ : legendreSym p Z = -1)
    (hu : (u : ZMod p) ≠ 0)
    (ht : ((Z : ZMod p) * (u : ZMod p) ^ 2) ^ 2 + (Z : ZMod p) * (u : ZMod p) ^ 2 ≠ 0)
    (g1 g2 : ℤ)
    (hg1 : (g1 : ZMod p) = swuG (A : ZMod p) (B : ZMod p) (swuX1 (A : ZMod p) (B : ZMod p) ((Z : ZMod p) * (u : ZMod p) ^ 2)))
    (hg2 : (g2 : ZMod p) = swuG (A : ZMod p) (B : ZMod p) (((Z : ZMod p) * (u : ZMod p) ^ 2) * swuX1 (A : ZMod p) (B : ZMod p) ((Z : ZMod p) * (u : ZMod p) ^ 2)))
    (hg1_ne : (g1 : ZMod p) ≠ 0) :
    legendreSym p g2 = -legendreSym p g1 ∧
    legendreSym p g1 * legendreSym p g2 = -1 := by
  have hZne : (Z : ZMod p) ≠ 0 := by
    intro h0
    have hz0 : legendreSym p Z = 0 := (legendreSym.eq_zero_iff p Z).mpr h0
    rw [hz0] at hZ
    norm_num at hZ
  have hscale := (swu_cubic_scaling_mod (p := p) (A : ZMod p) (B : ZMod p) (Z : ZMod p) (u : ZMod p) hA ht).2
  have hg2_eq : (g2 : ZMod p) = ((Z * (Z * u ^ 3) ^ 2 * g1 : ℤ) : ZMod p) := by
    rw [hg2, hscale, ← hg1]
    push_cast
    ring
  have hleg_eq : legendreSym p g2 = legendreSym p (Z * (Z * u ^ 3) ^ 2 * g1) := by
    rw [legendreSym.mod p g2, legendreSym.mod p (Z * (Z * u ^ 3) ^ 2 * g1)]
    have hmod : g2 % (p : ℤ) = (Z * (Z * u ^ 3) ^ 2 * g1) % (p : ℤ) := by
      exact (ZMod.intCast_eq_intCast_iff' g2 (Z * (Z * u ^ 3) ^ 2 * g1) p).mp hg2_eq
    rw [hmod]
  have hZu3_ne : ((Z * u ^ 3 : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    exact mul_ne_zero hZne (pow_ne_zero 3 hu)
  have hsq : legendreSym p ((Z * u ^ 3) ^ 2) = 1 := by
    rw [sq, legendreSym.mul, ← sq]
    exact legendreSym.sq_one p hZu3_ne
  have hg1_sq : legendreSym p g1 * legendreSym p g1 = 1 := by
    rw [← sq]
    exact legendreSym.sq_one p hg1_ne
  have hneg : legendreSym p g2 = -legendreSym p g1 := by
    rw [hleg_eq, legendreSym.mul, legendreSym.mul, hZ, hsq]
    ring
  refine ⟨hneg, ?_⟩
  rw [hneg, mul_neg, hg1_sq]

/-- **Simplified-SWU guaranteed square coverage**: in `ZMod p` (prime `p`), if `Z` is a
non-square (`¬ IsSquare (Z : ZMod p)`), `A ≠ 0`, and `t^2 + t ≠ 0` (where `t = Z * u^2`),
then AT LEAST ONE of `g(x1)` or `g(x2)` is a square in `ZMod p`. -/
theorem swu_coverage_at_least_one_square {p : ℕ} [Fact p.Prime]
    (A B Z u : ZMod p) (hA : A ≠ 0)
    (hZns : ¬ IsSquare Z)
    (ht : (Z * u ^ 2) ^ 2 + Z * u ^ 2 ≠ 0) :
    let t : ZMod p := Z * u ^ 2
    let x1 : ZMod p := swuX1 A B t
    let x2 : ZMod p := t * x1
    IsSquare (swuG A B x1) ∨ IsSquare (swuG A B x2) := by
  dsimp only
  by_cases h1 : IsSquare (swuG A B (swuX1 A B (Z * u ^ 2)))
  · exact Or.inl h1
  · right
    have hscale := (swu_cubic_scaling_mod (p := p) A B Z u hA ht).2
    rw [hscale]
    set g1 : ZMod p := swuG A B (swuX1 A B (Z * u ^ 2))
    have hZ_ne : Z ≠ 0 := by
      intro h0
      exact hZns ⟨0, by simp [h0]⟩
    have hg1_ne : g1 ≠ 0 := by
      intro h0
      exact h1 ⟨0, by simp [h0]⟩
    have hZ_leg : legendreSym p (Z.val : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff p]
      simpa [ZMod.natCast_zmod_val] using hZns
    have hg1_leg : legendreSym p (g1.val : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff p]
      simpa [ZMod.natCast_zmod_val] using h1
    have hprod_ne : (((Z.val : ℤ) * (g1.val : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      simpa [ZMod.natCast_zmod_val] using mul_ne_zero hZ_ne hg1_ne
    have hprod_leg : legendreSym p ((Z.val : ℤ) * (g1.val : ℤ)) = 1 := by
      rw [legendreSym.mul, hZ_leg, hg1_leg]
      norm_num
    have hprod_sq : IsSquare (((Z.val : ℤ) * (g1.val : ℤ) : ℤ) : ZMod p) :=
      (legendreSym.eq_one_iff p hprod_ne).mp hprod_leg
    have hprod : IsSquare (Z * g1) := by
      simpa [ZMod.natCast_zmod_val] using hprod_sq
    rcases hprod with ⟨s, hs⟩
    refine ⟨Z * u ^ 3 * s, ?_⟩
    calc
      Z * (Z * u ^ 3) ^ 2 * g1
          = (Z * u ^ 3) ^ 2 * (Z * g1) := by ring
      _ = (Z * u ^ 3) ^ 2 * (s * s) := by rw [hs]
      _ = Z * u ^ 3 * s * (Z * u ^ 3 * s) := by ring

end PrimeFieldCoverage

end SimplifiedSWU

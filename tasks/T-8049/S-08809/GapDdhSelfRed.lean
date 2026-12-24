import Mathlib

/-!
# T-8049 (ECDH-SelfRed.3): Lean 4 Formalization of ECDLP Random Self-Reducibility,
# Supersingular `k = 2` Distortion Map, and Bilinear Pairing Gap-DDH Decision Theorem

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. `ecdlp_random_self_red_recovery`: over any prime-order `ZMod r`-module `E`,
   re-randomizing `Q = x • G` via `Q' = α • Q + β • G` (`α ≠ 0`) produces
   `(α * x + β) • G`, uniquely recovers `x = (x' - β) * α⁻¹`, and defines a
   bijection `x ↦ α * x + β` on `ZMod r` (worst-case to average-case equivalence).
2. `supersingular_distortion_on_curve`: over any `CommRing R` with `i^2 = -1`,
   if `y^2 = x^3 + x`, then the distortion map `ψ(x, y) = (-x, i * y)` satisfies
   `(i * y)^2 = (-x)^3 + (-x)`.
3. `pairing_ddh_iff`: given any prime-order `ZMod r`-module `E`, target `ZMod r`-module
   `GT` (e.g., `μ_r ⊂ 𝔽_{p²}ˣ` written additively), and bilinear pairing `e : E → E → GT`
   satisfying `e (a • G) (b • G) = (a * b) • e G G` with non-degeneracy `e G G ≠ 0`,
   the pairing DDH test is exact:
   `e (a • G) (b • G) = e G (c • G) ↔ c = a * b`.
4. `supersingular_k2_params`: concrete verification that `p = 281474976716203`
   satisfies `p % 4 = 3`, `p + 1 = 4 * r` (`r = 70368744179051`), `r ∣ (p^2 - 1)`,
   and `¬ (r ∣ (p - 1))` (exact embedding degree `k = 2`).
-/

namespace GapDdhSelfRed

section RandomSelfReducibility

variable {r : ℕ} [Fact r.Prime]
variable {E : Type*} [AddCommGroup E] [Module (ZMod r) E]

/-- **ECDLP worst-case-to-average-case random self-reducibility**:
for `Q = x • G` and `α ≠ 0` in `ZMod r`:
1. `α • Q + β • G = (α * x + β) • G`;
2. any solution `x' = α * x + β` uniquely recovers `x = (x' - β) * α⁻¹`;
3. `fun t => α * t + β` is bijective on `ZMod r`. -/
theorem ecdlp_random_self_red_recovery (G : E) (x α β : ZMod r) (hα : α ≠ 0) :
    let Q := x • G
    α • Q + β • G = (α * x + β) • G ∧
    (∀ x' : ZMod r, x' = α * x + β → (x' - β) * α⁻¹ = x) ∧
    Function.Bijective (fun t : ZMod r => α * t + β) := by
  intro Q
  have hQ' : α • Q + β • G = (α * x + β) • G := by
    dsimp only [Q]; rw [smul_smul, ← add_smul]
  have hrec : ∀ x' : ZMod r, x' = α * x + β → (x' - β) * α⁻¹ = x := by
    intro x' hx'
    rw [hx']
    have hinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
    calc
      (α * x + β - β) * α⁻¹ = x * (α * α⁻¹) := by ring
      _ = x * 1 := by rw [hinv]
      _ = x := mul_one x
  have hbij : Function.Bijective (fun t : ZMod r => α * t + β) := by
    constructor
    · intro t₁ t₂ ht
      dsimp only at ht
      have hsub : α * (t₁ - t₂) = 0 := by linear_combination ht
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hα)
    · intro y
      refine ⟨(y - β) * α⁻¹, ?_⟩
      dsimp only
      have hinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
      calc
        α * ((y - β) * α⁻¹) + β = (y - β) * (α * α⁻¹) + β := by ring
        _ = (y - β) * 1 + β := by rw [hinv]
        _ = y := by ring
  exact ⟨hQ', hrec, hbij⟩

end RandomSelfReducibility

section SupersingularDistortionAndGapDDH

/-- **Supersingular `y^2 = x^3 + x` distortion map curve preservation**:
over any `CommRing R` with `i^2 = -1`, if `(x, y)` lies on `y^2 = x^3 + x`,
then `ψ(x, y) = (-x, i * y)` also lies on `y^2 = x^3 + x`. -/
theorem supersingular_distortion_on_curve {R : Type*} [CommRing R]
    (i x y : R) (hi : i ^ 2 = -1) (hon : y ^ 2 = x ^ 3 + x) :
    (i * y) ^ 2 = (-x) ^ 3 + (-x) := by
  calc
    (i * y) ^ 2 = i ^ 2 * y ^ 2 := by ring
    _ = (-1) * (x ^ 3 + x) := by rw [hi, hon]
    _ = (-x) ^ 3 + (-x) := by ring

/-- **Pairing-based Gap-DDH exact decision theorem (completeness & soundness)**:
given a prime-order `ZMod r`-module `E`, target `ZMod r`-module `GT`, and bilinear
pairing `e : E → E → GT` satisfying `e (a • G) (b • G) = (a * b) • e G G` with
non-degeneracy `e G G ≠ 0`:
`e (a • G) (b • G) = e G (c • G) ↔ c = a * b`. -/
theorem pairing_ddh_iff {r : ℕ} [Fact r.Prime]
    {E GT : Type*} [AddCommGroup E] [Module (ZMod r) E]
    [AddCommGroup GT] [Module (ZMod r) GT]
    (G : E) (e : E → E → GT)
    (hbilin : ∀ a b : ZMod r, e (a • G) (b • G) = (a * b) • e G G)
    (hnondeg : e G G ≠ 0)
    (a b c : ZMod r) :
    e (a • G) (b • G) = e G (c • G) ↔ c = a * b := by
  have hrhs : e G (c • G) = c • e G G := by
    simpa [one_smul, one_mul] using hbilin 1 c
  rw [hbilin a b, hrhs]
  constructor
  · intro heq
    have hsub : (c - a * b) • e G G = 0 := by
      rw [sub_smul, heq, sub_self]
    by_contra hne
    have hdiff_ne : c - a * b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : e G G = 0 := by
      have h1 := congrArg (fun x : GT => (c - a * b)⁻¹ • x) hsub
      rw [smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul, smul_zero] at h1
      exact h1
    exact hnondeg hzero
  · intro hcab
    rw [hcab]

/-- Concrete verification of the inline 49-bit supersingular `k = 2` curve parameters
used in `verify_t8049.py`: `p = 281474976716203`, `r = 70368744179051`,
`p % 4 = 3`, `p + 1 = 4 * r`, `r ∣ (p^2 - 1)`, and `¬ (r ∣ (p - 1))`. -/
theorem supersingular_k2_params :
    let p : ℕ := 281474976716203
    let r : ℕ := 70368744179051
    p % 4 = 3 ∧ p + 1 = 4 * r ∧ (p ^ 2 - 1) % r = 0 ∧ (p - 1) % r ≠ 0 := by
  norm_num

end SupersingularDistortionAndGapDDH

end GapDdhSelfRed

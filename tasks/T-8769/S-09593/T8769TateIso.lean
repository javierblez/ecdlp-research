import Mathlib.Tactic

/-!
# T-8769 (`ECDLP.R1038.H3`): Tate-to-short-Weierstrass isomorphism and lossless transfer

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R1038`.
-/

namespace ECDLP.R1038

/-- Tate normal form curve `E_{b,c}`. -/
def tateCurve {R : Type*} [CommRing R] (b c x y : R) : Prop :=
  y ^ 2 + (1 - c) * x * y - b * y = x ^ 3 - b * x ^ 2

/-- Tate normal form negation. -/
def tateNeg {R : Type*} [CommRing R] (b c x y : R) : R × R :=
  (x, -y - (1 - c) * x + b)

/-- Tate invariant `b_2 = (1 - c)^2 - 4 b`. -/
def tateB2 {R : Type*} [CommRing R] (b c : R) : R :=
  (1 - c) ^ 2 - 4 * b

/-- Tate invariant `b_4 = -b (1 - c)`. -/
def tateB4 {R : Type*} [CommRing R] (b c : R) : R :=
  -b * (1 - c)

/-- Tate invariant `b_6 = b^2`. -/
def tateB6 {R : Type*} [CommRing R] (b : R) : R :=
  b ^ 2

/-- Tate invariant `c_4 = b_2^2 - 24 b_4`. -/
def tateC4 {R : Type*} [CommRing R] (b c : R) : R :=
  (tateB2 b c) ^ 2 - 24 * tateB4 b c

/-- Tate invariant `c_6 = -b_2^3 + 36 b_2 b_4 - 216 b_6`. -/
def tateC6 {R : Type*} [CommRing R] (b c : R) : R :=
  -(tateB2 b c) ^ 3 + 36 * tateB2 b c * tateB4 b c - 216 * tateB6 b

/-- Short Weierstrass curve `Y^2 = X^3 - 27 c_4 X - 54 c_6`. -/
def shortCurve {R : Type*} [CommRing R] (b c X Y : R) : Prop :=
  Y ^ 2 = X ^ 3 - 27 * tateC4 b c * X - 54 * tateC6 b c

/-- Forward map `psi(x,y) = (36x + 3 b_2, 108(2y + (1-c)x - b))`. -/
def psi {R : Type*} [CommRing R] (b c x y : R) : R × R :=
  (36 * x + 3 * tateB2 b c, 108 * (2 * y + (1 - c) * x - b))

/-- Inverse map over a field with `6 != 0`. -/
def psiInv {K : Type*} [Field K] (b c X Y : K) : K × K :=
  ((X - 3 * tateB2 b c) / 36,
    (Y / 108 - (1 - c) * ((X - 3 * tateB2 b c) / 36) + b) / 2)

/-- Over any commutative ring, `psi` maps `E_{b,c}` into short Weierstrass
`Y^2 = X^3 - 27 c_4 X - 54 c_6` with zero divisions. -/
theorem psi_preserves_curve {R : Type*} [CommRing R] (b c x y : R)
    (h : tateCurve b c x y) :
    shortCurve b c (psi b c x y).1 (psi b c x y).2 := by
  simp only [tateCurve] at h
  simp only [shortCurve, psi, tateB2, tateB4, tateB6, tateC4, tateC6]
  linear_combination 46656 * h

/-- `psi` preserves negation. -/
theorem psi_neg {R : Type*} [CommRing R] (b c x y : R) :
    psi b c (tateNeg b c x y).1 (tateNeg b c x y).2 =
      ((psi b c x y).1, -(psi b c x y).2) := by
  unfold psi tateNeg
  refine Prod.ext ?_ ?_
  · ring
  · ring

/-- Over a field with `6 != 0`, `psiInv` maps short Weierstrass points back
into `E_{b,c}`. -/
theorem psiInv_preserves_curve {K : Type*} [Field K] (b c X Y : K)
    (h6 : (6 : K) ≠ 0) (h : shortCurve b c X Y) :
    tateCurve b c (psiInv b c X Y).1 (psiInv b c X Y).2 := by
  have h2 : (2 : K) ≠ 0 := fun h0 => h6 (by linear_combination (3 : K) * h0)
  have h3 : (3 : K) ≠ 0 := fun h0 => h6 (by linear_combination (2 : K) * h0)
  have h36 : (36 : K) ≠ 0 := by
    have : (36 : K) = 2 * 2 * 3 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h3
  have h108 : (108 : K) ≠ 0 := by
    have : (108 : K) = 36 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h36 h3
  simp only [shortCurve, tateB2, tateB4, tateB6, tateC4, tateC6] at h
  simp only [tateCurve, psiInv, tateB2]
  field_simp [h2, h3, h36, h108]
  linear_combination (46656 : K) * h

/-- Forward-inverse round trip `psi (psiInv X Y) = (X,Y)` over a field with
`6 != 0`. -/
theorem psi_psiInv {K : Type*} [Field K] (b c X Y : K)
    (h6 : (6 : K) ≠ 0) :
    psi b c (psiInv b c X Y).1 (psiInv b c X Y).2 = (X, Y) := by
  have h2 : (2 : K) ≠ 0 := fun h0 => h6 (by linear_combination (3 : K) * h0)
  have h3 : (3 : K) ≠ 0 := fun h0 => h6 (by linear_combination (2 : K) * h0)
  have h36 : (36 : K) ≠ 0 := by
    have : (36 : K) = 2 * 2 * 3 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h3
  have h108 : (108 : K) ≠ 0 := by
    have : (108 : K) = 36 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h36 h3
  simp only [psi, psiInv]
  refine Prod.ext ?_ ?_
  · field_simp [h36]
    ring
  · field_simp [h2, h36, h108]
    ring

/-- Inverse-forward round trip `psiInv (psi x y) = (x,y)` over a field with
`6 != 0`. -/
theorem psiInv_psi {K : Type*} [Field K] (b c x y : K)
    (h6 : (6 : K) ≠ 0) :
    psiInv b c (psi b c x y).1 (psi b c x y).2 = (x, y) := by
  have h2 : (2 : K) ≠ 0 := fun h0 => h6 (by linear_combination (3 : K) * h0)
  have h3 : (3 : K) ≠ 0 := fun h0 => h6 (by linear_combination (2 : K) * h0)
  have h36 : (36 : K) ≠ 0 := by
    have : (36 : K) = 2 * 2 * 3 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h3
  have h108 : (108 : K) ≠ 0 := by
    have : (108 : K) = 36 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h36 h3
  simp only [psi, psiInv]
  refine Prod.ext ?_ ?_
  · field_simp [h36]
    ring
  · field_simp [h2, h36, h108]
    ring

/-- Lossless ECDLP transfer across any additive-group isomorphism:
`psi Q = k • psi G0 <-> Q = k • G0`. -/
theorem lossless_transfer {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (psi : G ≃+ H) (G0 Q : G) (k : ℕ) :
    psi Q = k • psi G0 ↔ Q = k • G0 := by
  constructor
  · intro h
    have h' := congrArg psi.symm h
    simpa [map_nsmul] using h'
  · intro h
    rw [h, map_nsmul]

/-- **T-8769 target theorem `ECDLP.R1038.H3`**. -/
theorem H3 {K G H : Type*} [Field K] [AddCommGroup G] [AddCommGroup H]
    (b c : K) (h6 : (6 : K) ≠ 0) (x y X Y : K)
    (e : G ≃+ H) (G0 Q : G) (k : ℕ) :
    (tateCurve b c x y →
        shortCurve b c (psi b c x y).1 (psi b c x y).2) ∧
      psi b c (tateNeg b c x y).1 (tateNeg b c x y).2 =
        ((psi b c x y).1, -(psi b c x y).2) ∧
      (shortCurve b c X Y →
        tateCurve b c (psiInv b c X Y).1 (psiInv b c X Y).2) ∧
      psi b c (psiInv b c X Y).1 (psiInv b c X Y).2 = (X, Y) ∧
      psiInv b c (psi b c x y).1 (psi b c x y).2 = (x, y) ∧
      (e Q = k • e G0 ↔ Q = k • G0) := by
  exact ⟨fun h => psi_preserves_curve b c x y h,
    psi_neg b c x y,
    fun h => psiInv_preserves_curve b c X Y h6 h,
    psi_psiInv b c X Y h6,
    psiInv_psi b c x y h6,
    lossless_transfer e G0 Q k⟩

end ECDLP.R1038

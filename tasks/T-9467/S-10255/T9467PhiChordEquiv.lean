import Mathlib.Tactic

/-!
# T-9467 (`ECDLP.R972J0.H1`): `φ`-Equivariance of Affine Chord Addition on `E_b`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R972J0` (Wave R972 on `T-0104`):
1. Exact reduction contract `ECDLP.R972J0.H1` over any `[CommRing R]` (purely constructive):
   `φ(P) + φ(Q) = φ(P + Q)` with transformed slope `lam' = ω^2 * lam`.
2. Full `G_6 = ⟨φ, [-1]⟩` equivariance (`φ^2`, `[-1]`, and order-6 generator `[-φ^2]`).
3. Explicit `[Field F]` division form, chord curve closure on `E_b : y^2 = x^3 + b`, and
   direct horizontal-chord realization of `P + φ(P) = -φ^2(P)` (`φ^2 + φ + 1 = 0`).
-/

namespace ECDLP.R972J0

/-- Cube and fourth power of `ω` from `ω^2 + ω + 1 = 0` over any `[CommRing R]`. -/
theorem omega_powers {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 3 = 1 ∧ ω ^ 4 = ω := by
  constructor
  · linear_combination (ω - 1) * hω
  · linear_combination (ω ^ 2 - ω) * hω

/-- Exact reduction contract `ECDLP.R972J0.H1`: over any `[CommRing R]`, given
`ω^2 + ω + 1 = 0`, `lam * (x2 - x1) = y2 - y1`, `x3 = lam^2 - x1 - x2`, and
`y3 = lam * (x1 - x3) - y1`, the transformed slope `lam' = ω^2 * lam` satisfies:
(1) `lam' * (ω * x2 - ω * x1) = y2 - y1`,
(2) `lam'^2 - ω * x1 - ω * x2 = ω * x3`,
(3) `lam' * (ω * x1 - ω * x3) - y1 = y3`. -/
theorem H1 {R : Type*} [CommRing R] (ω x1 y1 x2 y2 lam x3 y3 : R)
    (hω : ω ^ 2 + ω + 1 = 0)
    (hlam : lam * (x2 - x1) = y2 - y1)
    (hx3 : x3 = lam ^ 2 - x1 - x2)
    (hy3 : y3 = lam * (x1 - x3) - y1) :
    let lam' := ω ^ 2 * lam
    lam' * (ω * x2 - ω * x1) = y2 - y1 ∧
    lam' ^ 2 - ω * x1 - ω * x2 = ω * x3 ∧
    lam' * (ω * x1 - ω * x3) - y1 = y3 := by
  rcases omega_powers hω with ⟨hω3, hω4⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linear_combination lam * (x2 - x1) * hω3 + hlam
  · linear_combination lam ^ 2 * hω4 - ω * hx3
  · linear_combination lam * (x1 - x3) * hω3 - hy3

/-- `φ^2`-equivariance of chord addition: `(ω^2 * x1, y1) + (ω^2 * x2, y2)` has slope
`lam'' = ω * lam` and sum `(ω^2 * x3, y3)`. -/
theorem phi2_chord_equivariant {R : Type*} [CommRing R] (ω x1 y1 x2 y2 lam x3 y3 : R)
    (hω : ω ^ 2 + ω + 1 = 0)
    (hlam : lam * (x2 - x1) = y2 - y1)
    (hx3 : x3 = lam ^ 2 - x1 - x2)
    (hy3 : y3 = lam * (x1 - x3) - y1) :
    let lam'' := ω * lam
    lam'' * (ω ^ 2 * x2 - ω ^ 2 * x1) = y2 - y1 ∧
    lam'' ^ 2 - ω ^ 2 * x1 - ω ^ 2 * x2 = ω ^ 2 * x3 ∧
    lam'' * (ω ^ 2 * x1 - ω ^ 2 * x3) - y1 = y3 := by
  rcases omega_powers hω with ⟨hω3, _⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linear_combination lam * (x2 - x1) * hω3 + hlam
  · linear_combination -ω ^ 2 * hx3
  · linear_combination lam * (x1 - x3) * hω3 - hy3

/-- Negation `[-1]`-equivariance of chord addition: `(x1, -y1) + (x2, -y2)` has slope
`-lam` and sum `(x3, -y3)`. -/
theorem neg_chord_equivariant {R : Type*} [CommRing R] (x1 y1 x2 y2 lam x3 y3 : R)
    (hlam : lam * (x2 - x1) = y2 - y1)
    (hx3 : x3 = lam ^ 2 - x1 - x2)
    (hy3 : y3 = lam * (x1 - x3) - y1) :
    (-lam) * (x2 - x1) = (-y2) - (-y1) ∧
    (-lam) ^ 2 - x1 - x2 = x3 ∧
    (-lam) * (x1 - x3) - (-y1) = -y3 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -hlam
  · linear_combination -hx3
  · linear_combination hy3

/-- Order-6 generator `[-φ^2](x, y) = (ω^2 * x, -y)` equivariance of chord addition
(with transformed slope `-ω * lam`), generating full `G_6 = ⟨φ, [-1]⟩` equivariance. -/
theorem aut6_chord_equivariant {R : Type*} [CommRing R] (ω x1 y1 x2 y2 lam x3 y3 : R)
    (hω : ω ^ 2 + ω + 1 = 0)
    (hlam : lam * (x2 - x1) = y2 - y1)
    (hx3 : x3 = lam ^ 2 - x1 - x2)
    (hy3 : y3 = lam * (x1 - x3) - y1) :
    let lam6 := -ω * lam
    lam6 * (ω ^ 2 * x2 - ω ^ 2 * x1) = (-y2) - (-y1) ∧
    lam6 ^ 2 - ω ^ 2 * x1 - ω ^ 2 * x2 = ω ^ 2 * x3 ∧
    lam6 * (ω ^ 2 * x1 - ω ^ 2 * x3) - (-y1) = -y3 := by
  rcases omega_powers hω with ⟨hω3, _⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -lam * (x2 - x1) * hω3 - hlam
  · linear_combination -ω ^ 2 * hx3
  · linear_combination -lam * (x1 - x3) * hω3 + hy3

/-- Explicit `[Field F]` division form of `φ`-equivariance for distinct `x1 ≠ x2`. -/
theorem phi_chord_field_explicit {F : Type*} [Field F] (ω x1 y1 x2 y2 : F)
    (hω : ω ^ 2 + ω + 1 = 0) (hx : x1 ≠ x2) :
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let lam' := (y2 - y1) / (ω * x2 - ω * x1)
    let x3' := lam' ^ 2 - ω * x1 - ω * x2
    let y3' := lam' * (ω * x1 - x3') - y1
    lam' = ω ^ 2 * lam ∧ x3' = ω * x3 ∧ y3' = y3 := by
  have hω3 : ω ^ 3 = 1 := (omega_powers hω).1
  have hωne : ω ≠ 0 := by
    intro h0
    rw [h0] at hω3
    norm_num at hω3
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hdx' : ω * x2 - ω * x1 ≠ 0 := by
    have : ω * x2 - ω * x1 = ω * (x2 - x1) := by ring
    rw [this]
    exact mul_ne_zero hωne hdx
  have hlam : ((y2 - y1) / (x2 - x1)) * (x2 - x1) = y2 - y1 := div_mul_cancel₀ _ hdx
  rcases H1 ω x1 y1 x2 y2 ((y2 - y1) / (x2 - x1))
      (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2)
      (((y2 - y1) / (x2 - x1)) * (x1 - (((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) - y1)
      hω hlam rfl rfl with ⟨h1, h2, h3⟩
  have hlam'_eq : (y2 - y1) / (ω * x2 - ω * x1) = ω ^ 2 * ((y2 - y1) / (x2 - x1)) :=
    (eq_div_of_mul_eq hdx' h1).symm
  dsimp only
  rw [hlam'_eq, h2]
  exact ⟨rfl, rfl, h3⟩

/-- Chord-addition curve closure on `E_b : y^2 = x^3 + b` (and simultaneously on `φ(P + Q)`):
given `y1^2 = x1^3 + b`, `y2^2 = x2^3 + b`, `x1 ≠ x2`, and `lam * (x2 - x1) = y2 - y1`,
both `(x3, y3)` and `(ω * x3, y3)` lie on `E_b`. -/
theorem phi_chord_curve_closure {F : Type*} [Field F] (b ω x1 y1 x2 y2 lam : F)
    (hω : ω ^ 2 + ω + 1 = 0)
    (h1 : y1 ^ 2 = x1 ^ 3 + b) (h2 : y2 ^ 2 = x2 ^ 3 + b)
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = y2 - y1) :
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    y3 ^ 2 = x3 ^ 3 + b ∧ y3 ^ 2 = (ω * x3) ^ 3 + b := by
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hmul :
      (x2 - x1) * ((lam * (x1 - (lam ^ 2 - x1 - x2)) - y1) ^ 2 -
        ((lam ^ 2 - x1 - x2) ^ 3 + b)) =
      (x2 - x1) * (y1 ^ 2 - (x1 ^ 3 + b)) +
      (lam ^ 2 - 2 * x1 - x2) * (lam * (x2 - x1) + (y2 + y1)) * (lam * (x2 - x1) - (y2 - y1)) +
      (lam ^ 2 - 2 * x1 - x2) * ((y2 ^ 2 - (x2 ^ 3 + b)) - (y1 ^ 2 - (x1 ^ 3 + b))) := by
    ring
  have hzero :
      (x2 - x1) * ((lam * (x1 - (lam ^ 2 - x1 - x2)) - y1) ^ 2 -
        ((lam ^ 2 - x1 - x2) ^ 3 + b)) = 0 := by
    rw [hmul, h1, h2, hlam]
    ring
  have h3 : (lam * (x1 - (lam ^ 2 - x1 - x2)) - y1) ^ 2 = (lam ^ 2 - x1 - x2) ^ 3 + b :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hdx)
  have hω3 : ω ^ 3 = 1 := (omega_powers hω).1
  dsimp only
  refine ⟨h3, ?_⟩
  rw [h3, mul_pow, hω3, one_mul]

/-- Direct horizontal-chord proof of the CM characteristic equation `φ^2 + φ + 1 = 0`:
adding `P = (x, y)` and `φ(P) = (ω * x, y)` uses slope `lam = 0` and lands exactly on
`(ω^2 * x, -y) = -φ^2(P)`. -/
theorem phi_charpoly_chord {R : Type*} [CommRing R] (ω x y : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (0 : R) * (ω * x - x) = y - y ∧
    (0 : R) ^ 2 - x - ω * x = ω ^ 2 * x ∧
    (0 : R) * (x - ω ^ 2 * x) - y = -y := by
  refine ⟨by ring, ?_, by ring⟩
  linear_combination -x * hω

end ECDLP.R972J0

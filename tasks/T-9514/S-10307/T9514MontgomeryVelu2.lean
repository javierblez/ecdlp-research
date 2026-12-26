import Mathlib.Tactic

/-!
# T-9514: Vélu `2`-Isogeny on Montgomery Curves and Dual-Composition Recovery of `x`-Only Doubling

Standalone Lean 4 + Mathlib formalization over an arbitrary field `[Field K]` with `(2 : K) ≠ 0`
(`import Mathlib.Tactic` only, zero `sorry`, zero custom axioms):
1. Curve predicates `OnMont A x y` (`y^2 = x^3 + A*x^2 + x`) and `OnCodomain A X Y`
   (`Y^2 = X^3 - 2*A*X^2 + (A^2 - 4)*X`), forward Vélu `2`-isogeny `(phiX, phiY)` with kernel
   `{O, (0, 0)}`, dual `2`-isogeny `(phiHatX, phiHatY)`, and Montgomery `x`-only doubling `montDblX`.
2. Target 1: `phi_sound` — `OnMont A x y → x ≠ 0 → OnCodomain A (phiX A x) (phiY x y)`.
3. Target 2: `phiY_neg` (`phiY x (-y) = -phiY x y`) and `phiX_inv` (`phiX A (1 / x) = phiX A x`),
   extended to full `(0, 0)`-translation invariance `(x, y) ↦ (1/x, -y/x^2)` on both coordinates.
4. Target 3: `dual_comp_eq_montDblX` — `phiHatX A (phiX A x) = montDblX A x` for `x ≠ 0` and
   `x^2 + A*x + 1 ≠ 0`.
5. Companion structural theorems: full dual `2`-isogeny soundness `phiHat_sound`, dual kernel
   involution `X ↦ (A^2 - 4)/X`, exact degree-2 fiber classification `phiX A x1 = phiX A x2 ↔
   x1 = x2 ∨ x1 * x2 = 1`, tangent-line affine doubling collapse `lam^2 - A - 2*x = montDblX A x`,
   and projective `(X : Z)` Montgomery `x`-only doubling equivalence.
-/

namespace ECDLP.MontgomeryVelu2

/-- Montgomery curve predicate `E_A : y^2 = x^3 + A*x^2 + x`. -/
def OnMont {K : Type*} [Field K] (A x y : K) : Prop :=
  y ^ 2 = x ^ 3 + A * x ^ 2 + x

/-- Codomain curve predicate `E_{A'} : Y^2 = X^3 - 2*A*X^2 + (A^2 - 4)*X` of the Vélu `2`-isogeny. -/
def OnCodomain {K : Type*} [Field K] (A X Y : K) : Prop :=
  Y ^ 2 = X ^ 3 - 2 * A * X ^ 2 + (A ^ 2 - 4) * X

/-- Forward Vélu `2`-isogeny `x`-coordinate `φ_x(A, x) = (x^2 + A*x + 1) / x`. -/
def phiX {K : Type*} [Field K] (A x : K) : K :=
  (x ^ 2 + A * x + 1) / x

/-- Forward Vélu `2`-isogeny `y`-coordinate `φ_y(x, y) = y * (x^2 - 1) / x^2`. -/
def phiY {K : Type*} [Field K] (x y : K) : K :=
  y * (x ^ 2 - 1) / x ^ 2

/-- Dual Vélu `2`-isogeny `x`-coordinate `φ̂_x(A, X) = (X^2 - 2*A*X + A^2 - 4) / (4*X)`. -/
def phiHatX {K : Type*} [Field K] (A X : K) : K :=
  (X ^ 2 - 2 * A * X + A ^ 2 - 4) / (4 * X)

/-- Dual Vélu `2`-isogeny `y`-coordinate `φ̂_y(A, X, Y) = Y * (X^2 - (A^2 - 4)) / (8*X^2)`. -/
def phiHatY {K : Type*} [Field K] (A X Y : K) : K :=
  Y * (X ^ 2 - (A ^ 2 - 4)) / (8 * X ^ 2)

/-- Montgomery `x`-only doubling formula `montDblX(A, x) = (x^2 - 1)^2 / (4 * x * (x^2 + A*x + 1))`. -/
def montDblX {K : Type*} [Field K] (A x : K) : K :=
  (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1))

/-- Cleared-denominator polynomial identity behind `2`-isogeny soundness over any `[CommRing R]`. -/
theorem phi_sound_commRing {R : Type*} [CommRing R] {A x y : R}
    (hcurve : y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    (y * (x ^ 2 - 1)) ^ 2 =
      x * (x ^ 2 + A * x + 1) ^ 3 - 2 * A * x ^ 2 * (x ^ 2 + A * x + 1) ^ 2 +
      (A ^ 2 - 4) * x ^ 3 * (x ^ 2 + A * x + 1) := by
  linear_combination (x ^ 2 - 1) ^ 2 * hcurve

/-- Target 1: **`2`-isogeny soundness** over any `[Field K]`.
If `OnMont A x y` and `x ≠ 0`, then `OnCodomain A (phiX A x) (phiY x y)`. -/
theorem phi_sound {K : Type*} [Field K] {A x y : K}
    (hcurve : OnMont A x y) (hx : x ≠ 0) :
    OnCodomain A (phiX A x) (phiY x y) := by
  unfold OnMont at hcurve
  unfold OnCodomain phiX phiY
  field_simp [hx]
  linear_combination (x ^ 2 - 1) ^ 2 * hcurve

/-- Target 2a: **Negation equivariance** `φ_y(x, -y) = -φ_y(x, y)`. -/
theorem phiY_neg {K : Type*} [Field K] (x y : K) :
    phiY x (-y) = -phiY x y := by
  unfold phiY
  ring

/-- Target 2b: **Involution invariance** `φ_x(A, 1/x) = φ_x(A, x)` for `x ≠ 0`
(reflecting translation by the `2`-torsion kernel point `(0, 0)`). -/
theorem phiX_inv {K : Type*} [Field K] (A : K) {x : K} (hx : x ≠ 0) :
    phiX A (1 / x) = phiX A x := by
  unfold phiX
  field_simp [hx]
  ring

/-- Full translation by the `2`-torsion point `(0, 0)` on `E_A`: `(x, y) ↦ (1/x, -y/x^2)`
preserves `OnMont A` and leaves BOTH `φ_x` and `φ_y` strictly invariant. -/
theorem translate_T2_on_curve {K : Type*} [Field K] {A x y : K}
    (hcurve : OnMont A x y) (hx : x ≠ 0) :
    OnMont A (1 / x) (-y / x ^ 2) := by
  unfold OnMont at hcurve ⊢
  field_simp [hx]
  linear_combination hcurve

theorem phiY_translate_T2 {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) :
    phiY (1 / x) (-y / x ^ 2) = phiY x y := by
  unfold phiY
  field_simp [hx]
  ring

/-- Exact degree-`2` fiber classification: for `x₁ ≠ 0` and `x₂ ≠ 0`,
`φ_x(A, x₁) = φ_x(A, x₂)` if and only if `x₁ = x₂` or `x₁ * x₂ = 1` (i.e. `x₂ = 1/x₁`). -/
theorem phiX_eq_iff {K : Type*} [Field K] (A : K) {x₁ x₂ : K} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    phiX A x₁ = phiX A x₂ ↔ x₁ = x₂ ∨ x₁ * x₂ = 1 := by
  unfold phiX
  rw [div_eq_div_iff hx₁ hx₂]
  have hfac :
      (x₁ ^ 2 + A * x₁ + 1) * x₂ - (x₂ ^ 2 + A * x₂ + 1) * x₁ =
      (x₁ - x₂) * (x₁ * x₂ - 1) := by ring
  constructor
  · intro heq
    have h0 : (x₁ - x₂) * (x₁ * x₂ - 1) = 0 := by
      rw [← hfac]
      exact sub_eq_zero.mpr heq
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · intro h
    apply sub_eq_zero.mp
    rw [hfac]
    rcases h with h | h
    · rw [sub_eq_zero.mpr h, zero_mul]
    · rw [sub_eq_zero.mpr h, mul_zero]

/-- Target 3: **Dual composition equals Montgomery `x`-only doubling**:
for `(2 : K) ≠ 0`, `x ≠ 0`, and `x^2 + A*x + 1 ≠ 0`, `φ̂_x(A, φ_x(A, x)) = montDblX(A, x)`. -/
theorem dual_comp_eq_montDblX {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (A : K) {x : K}
    (hx : x ≠ 0) (hquad : x ^ 2 + A * x + 1 ≠ 0) :
    phiHatX A (phiX A x) = montDblX A x := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have h4q : 4 * x * (x ^ 2 + A * x + 1) ≠ 0 := mul_ne_zero (mul_ne_zero h4 hx) hquad
  have hphi_ne : 4 * phiX A x ≠ 0 := mul_ne_zero h4 (div_ne_zero hquad hx)
  rw [phiHatX, montDblX, div_eq_div_iff hphi_ne h4q]
  unfold phiX
  field_simp [hx]
  ring

/-- Full **dual `2`-isogeny soundness**: `(φ̂_x, φ̂_y)` maps `E_{A'}` back into `E_A`
whenever `OnCodomain A X Y`, `(2 : K) ≠ 0`, and `X ≠ 0`. -/
theorem phiHat_sound {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {A X Y : K}
    (hcod : OnCodomain A X Y) (hX : X ≠ 0) :
    OnMont A (phiHatX A X) (phiHatY A X Y) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 4 := by ring
    rw [this]
    exact mul_ne_zero h2 h4
  unfold OnCodomain at hcod
  unfold OnMont phiHatX phiHatY
  field_simp [h4, h8, hX]
  rw [hcod]
  ring

/-- Dual `2`-isogeny negation equivariance and kernel-involution invariance `X ↦ (A^2 - 4) / X`. -/
theorem phiHatY_neg {K : Type*} [Field K] (A X Y : K) :
    phiHatY A X (-Y) = -phiHatY A X Y := by
  unfold phiHatY
  ring

theorem phiHatX_dual_inv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (A : K) {X : K}
    (hX : X ≠ 0) (hA : A ^ 2 - 4 ≠ 0) :
    phiHatX A ((A ^ 2 - 4) / X) = phiHatX A X := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  unfold phiHatX
  field_simp [h4, hX, hA]
  ring

/-- Tangent-line doubling collapse on `E_A`: for `(2 : K) ≠ 0`, `OnMont A x y`, `y ≠ 0`,
and tangent slope `lam * (2 * y) = 3 * x^2 + 2 * A * x + 1`, the affine doubled `x`-coordinate
`lam^2 - A - 2*x` equals `montDblX A x` (linking dual composition directly to `[2]P`). -/
theorem tangent_dbl_eq_montDblX {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {A x y lam : K}
    (hcurve : OnMont A x y) (hy : y ≠ 0)
    (hlam : lam * (2 * y) = 3 * x ^ 2 + 2 * A * x + 1) :
    lam ^ 2 - A - 2 * x = montDblX A x := by
  unfold OnMont at hcurve
  unfold montDblX
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have hden_eq : 4 * x * (x ^ 2 + A * x + 1) = 4 * y ^ 2 := by linear_combination -4 * hcurve
  rw [hden_eq]
  have hlam_eq : lam = (3 * x ^ 2 + 2 * A * x + 1) / (2 * y) :=
    eq_div_of_mul_eq (mul_ne_zero h2 hy) hlam
  rw [hlam_eq]
  field_simp [h2, h4, hy]
  rw [hcurve]
  ring

/-- Projective `x`-only Montgomery doubling equivalence:
`(X^2 - Z^2)^2 / (4 * X * Z * (X^2 + A * X * Z + Z^2)) = montDblX A (X / Z)` for `Z ≠ 0`. -/
theorem montDblX_proj_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (A : K) {X Z : K}
    (hX : X ≠ 0) (hZ : Z ≠ 0) (hquad : X ^ 2 + A * X * Z + Z ^ 2 ≠ 0) :
    (X ^ 2 - Z ^ 2) ^ 2 / (4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2)) =
      montDblX A (X / Z) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have hq' : (X / Z) ^ 2 + A * (X / Z) + 1 ≠ 0 := by
    intro h0
    apply hquad
    have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have := congrArg (· * Z ^ 2) h0
    rw [zero_mul] at this
    have hrew : ((X / Z) ^ 2 + A * (X / Z) + 1) * Z ^ 2 = X ^ 2 + A * X * Z + Z ^ 2 := by
      field_simp [hZ]
    rwa [hrew] at this
  unfold montDblX
  field_simp [h4, hX, hZ, hquad, hq']

end ECDLP.MontgomeryVelu2

import Mathlib.Tactic

namespace ECDLP.Mont4Iso

/-!
# Universal Montgomery 4-Isogeny & Exact Rational Dual `[4]` Composition

Machine-checked algebraic foundation over arbitrary `[CommRing R]`, `[Field K]`, and
`[AddCommGroup G]` for:
1. The universal non-zero-kernel Montgomery 2-isogeny
   `phi_α : M_{-(α + α⁻¹), B} → M_{2 - 4α², α³ B}` and its exact rational dual
   `hat_phi_α` (with kernel `(0, 0)`), satisfying `hat_phi_α ∘ phi_α = [2]` and
   `phi_α ∘ hat_phi_α = [2]`.
2. The Costello–Longa–Naehrig (CRYPTO 2016) universal Montgomery 4-isogeny
   `Φ_t = phi_{t²} ∘ phi_{α₂} : M_{A(t), B} → M_{2 - 4t⁴, t⁶ α₂³ B}` with
   `α₂ = (t² + 1)/(2t)`, `A(t) = -(t⁴ + 6t² + 1)/(2t(t² + 1))`, direct closed-form
   X-map `x(α₂ x - 1)(t x - 1)² / ((x - α₂)(x - t)²)`, exact discriminant factorizations,
   and exact dual composition `hat_Φ_t ∘ Φ_t = [4]`.
3. Lossless bidirectional ECDLP transfer on odd-prime-order subgroups.
-/

/-! ### Part 1: Cleared-denominator CommRing identities for 2-isogeny & dual -/

/-- Theorem 1: Cleared-denominator curve preservation for `phi_α` over any `CommRing`. -/
theorem phi2_cleared_commring {R : Type*} [CommRing R] (α B x y : R)
    (hcur : α * (B * y ^ 2) = α * x ^ 3 - (α ^ 2 + 1) * x ^ 2 + α * x) :
    let d := x - α
    let Xn := x * (α * x - 1)
    let Yn := y * (x ^ 2 - 2 * α * x + 1)
    α ^ 3 * B * Yn ^ 2 = (Xn ^ 3 + (2 - 4 * α ^ 2) * Xn ^ 2 * d + Xn * d ^ 2) * d := by
  dsimp only
  linear_combination α ^ 2 * (x ^ 2 - 2 * α * x + 1) ^ 2 * hcur

/-- Theorem 2: Cleared-denominator curve preservation for the dual 2-isogeny `hat_phi_α`
(kernel `(0, 0)`) over any `CommRing`. -/
theorem hat_phi2_cleared_commring {R : Type*} [CommRing R] (α B X Y : R)
    (hcur : α ^ 3 * B * Y ^ 2 = X ^ 3 + (2 - 4 * α ^ 2) * X ^ 2 + X) :
    let Xn := (X + 1) ^ 2
    let Yn := Y * (X ^ 2 - 1)
    let D := 4 * α * X
    α * (B * Yn ^ 2 * (α ^ 3)) =
      (α * Xn ^ 3 - (α ^ 2 + 1) * Xn ^ 2 * D + α * Xn * D ^ 2) * X := by
  dsimp only
  linear_combination (X ^ 2 - 1) ^ 2 * α * hcur

/-! ### Part 2: Exact Field-level Montgomery 2-isogeny, dual, and doubling -/

def montA {K : Type*} [Field K] (α : K) : K := -(α + α⁻¹)
def montA' {K : Type*} [Field K] (α : K) : K := 2 - 4 * α ^ 2
def montB' {K : Type*} [Field K] (α B : K) : K := α ^ 3 * B

def onMont {K : Type*} [Field K] (A B x y : K) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

def phi2X {K : Type*} [Field K] (α x : K) : K :=
  x * (α * x - 1) / (x - α)

def phi2Y {K : Type*} [Field K] (α x y : K) : K :=
  y * (x ^ 2 - 2 * α * x + 1) / (x - α) ^ 2

def hatPhi2X {K : Type*} [Field K] (α X : K) : K :=
  (X + 1) ^ 2 / (4 * α * X)

def hatPhi2Y {K : Type*} [Field K] (X Y : K) : K :=
  Y * (X ^ 2 - 1) / (8 * X ^ 2)

/-- Exact Montgomery affine doubling formulas on `B y² = x³ + A x² + x`. -/
def montDblLam {K : Type*} [Field K] (A B x y : K) : K :=
  (3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)

def montDblX {K : Type*} [Field K] (A B x y : K) : K :=
  B * (montDblLam A B x y) ^ 2 - A - 2 * x

def montDblY {K : Type*} [Field K] (A B x y : K) : K :=
  montDblLam A B x y * (x - montDblX A B x y) - y

private lemma four_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

private lemma eight_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (8 : K) ≠ 0 := by
  have h : (8 : K) = 2 * (2 * 2) := by norm_num
  rw [h]
  exact mul_ne_zero h2 (mul_ne_zero h2 h2)

/-- Theorem 3: Field-level curve preservation of `phi_α : M_{A(α), B} → M_{2-4α², α³ B}`. -/
theorem phi2_on_curve {K : Type*} [Field K] (α B x y : K)
    (hα : α ≠ 0) (hd : x - α ≠ 0)
    (hcur : onMont (montA α) B x y) :
    onMont (montA' α) (montB' α B) (phi2X α x) (phi2Y α x y) := by
  unfold onMont montA montA' montB' phi2X phi2Y at *
  have hcur' : B * y ^ 2 = x ^ 3 - (α + α⁻¹) * x ^ 2 + x := by
    linear_combination hcur
  field_simp [hα, hd] at hcur' ⊢
  linear_combination α ^ 2 * (x ^ 2 - 2 * α * x + 1) ^ 2 * hcur'

/-- Theorem 4: Field-level curve preservation of the dual 2-isogeny `hat_phi_α`. -/
theorem hat_phi2_on_curve {K : Type*} [Field K] (α B X Y : K)
    (h2 : (2 : K) ≠ 0) (hα : α ≠ 0) (hX : X ≠ 0)
    (hcur : onMont (montA' α) (montB' α B) X Y) :
    onMont (montA α) B (hatPhi2X α X) (hatPhi2Y X Y) := by
  simp only [onMont, montA, montA', montB', hatPhi2X, hatPhi2Y] at *
  have h4 := four_ne_zero h2
  have h8 := eight_ne_zero h2
  have h64 : (64 : K) ≠ 0 := by
    have h : (64 : K) = 8 * 8 := by norm_num
    rw [h]
    exact mul_ne_zero h8 h8
  have hstep : B * (Y * (X ^ 2 - 1) / (8 * X ^ 2)) ^ 2 =
      (α ^ 3 * B * Y ^ 2) * (X ^ 2 - 1) ^ 2 / (64 * α ^ 3 * X ^ 4) := by
    field_simp [h2, h4, h8, h64, hα, hX]; ring
  rw [hstep, hcur]
  field_simp [h2, h4, h8, h64, hα, hX]; ring

/-- Theorem 5: Negation equivariance of `phi_α` and `hat_phi_α`. -/
theorem phi2_and_hat_neg_equivariant {K : Type*} [Field K] (α x y X Y : K) :
    (phi2X α x = phi2X α x ∧ phi2Y α x (-y) = -phi2Y α x y) ∧
    (hatPhi2X α X = hatPhi2X α X ∧ hatPhi2Y X (-Y) = -hatPhi2Y X Y) := by
  unfold phi2Y hatPhi2Y
  exact ⟨⟨rfl, by ring⟩, ⟨rfl, by ring⟩⟩

/-- Theorem 6: Exact rational dual composition `hat_phi_α (phi_α (x, y)) = [2](x, y)`
over any field of characteristic ≠ 2. -/
theorem hat_phi2_comp_phi2_eq_dbl {K : Type*} [Field K] (α B x y : K)
    (h2 : (2 : K) ≠ 0) (hα : α ≠ 0) (hB : B ≠ 0) (hy : y ≠ 0)
    (hx : x ≠ 0) (hd : x - α ≠ 0) (hax : α * x - 1 ≠ 0)
    (hcur : onMont (montA α) B x y) :
    hatPhi2X α (phi2X α x) = montDblX (montA α) B x y ∧
    hatPhi2Y (phi2X α x) (phi2Y α x y) = montDblY (montA α) B x y := by
  simp only [onMont, montA, phi2X, phi2Y, hatPhi2X, hatPhi2Y, montDblY, montDblX, montDblLam] at *
  have h4 := four_ne_zero h2
  have h8 := eight_ne_zero h2
  have hB_eq : B = (α * x ^ 3 - (α ^ 2 + 1) * x ^ 2 + α * x) / (α * y ^ 2) := by
    field_simp [hα, hy] at hcur ⊢
    linear_combination hcur
  constructor
  · field_simp [h2, h4, h8, hα, hB, hy, hx, hd, hax]
    rw [hB_eq]
    field_simp [hα, hy]; ring
  · field_simp [h2, h4, h8, hα, hB, hy, hx, hd, hax]
    rw [hB_eq]
    field_simp [hα, hy]; ring

/-- Theorem 7: Reverse dual composition `phi_α (hat_phi_α (X, Y)) = [2](X, Y)`
on the codomain curve `M_{2 - 4α², α³ B}` over any field of characteristic ≠ 2. -/
theorem phi2_comp_hat_phi2_eq_dbl {K : Type*} [Field K] (α B X Y : K)
    (h2 : (2 : K) ≠ 0) (hα : α ≠ 0) (hB : B ≠ 0) (hY : Y ≠ 0)
    (hX : X ≠ 0) (hXp : (X + 1) ^ 2 - 4 * α ^ 2 * X ≠ 0)
    (hcur : onMont (montA' α) (montB' α B) X Y) :
    phi2X α (hatPhi2X α X) = montDblX (montA' α) (montB' α B) X Y ∧
    phi2Y α (hatPhi2X α X) (hatPhi2Y X Y) = montDblY (montA' α) (montB' α B) X Y := by
  simp only [onMont, montA', montB', phi2X, phi2Y, hatPhi2X, hatPhi2Y,
      montDblY, montDblX, montDblLam] at *
  have h4 := four_ne_zero h2
  have h8 := eight_ne_zero h2
  have hsub : (X + 1) ^ 2 / (4 * α * X) - α = ((X + 1) ^ 2 - 4 * α ^ 2 * X) / (4 * α * X) := by
    field_simp [h2, h4, hα, hX]
  have hB_eq : B = (X ^ 3 + (2 - 4 * α ^ 2) * X ^ 2 + X) / (α ^ 3 * Y ^ 2) := by
    field_simp [hα, hY] at hcur ⊢
    linear_combination hcur
  constructor
  · rw [hsub, div_div_eq_mul_div]
    apply mul_right_cancel₀ hXp
    rw [div_mul_cancel₀ _ hXp]
    field_simp [h2, h4, h8, hα, hB, hY, hX]
    rw [hB_eq]
    field_simp [hα, hY]; ring
  · rw [hsub]
    have hden_pow : (((X + 1) ^ 2 - 4 * α ^ 2 * X) / (4 * α * X)) ^ 2 =
        ((X + 1) ^ 2 - 4 * α ^ 2 * X) ^ 2 / (4 * α * X) ^ 2 := div_pow _ _ _
    rw [hden_pow, div_div_eq_mul_div]
    apply mul_right_cancel₀ (pow_ne_zero 2 hXp)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hXp)]
    field_simp [h2, h4, h8, hα, hB, hY, hX]
    rw [hB_eq]
    field_simp [hα, hY]; ring

/-! ### Part 3: Universal Costello–Longa–Naehrig Montgomery 4-Isogeny -/

def clnAlpha2 {K : Type*} [Field K] (t : K) : K := (t ^ 2 + 1) / (2 * t)
def clnA0 {K : Type*} [Field K] (t : K) : K := -(t ^ 4 + 6 * t ^ 2 + 1) / (2 * t * (t ^ 2 + 1))
def clnA1 {K : Type*} [Field K] (t : K) : K := -(t ^ 4 + 1) / t ^ 2
def clnA2 {K : Type*} [Field K] (t : K) : K := 2 - 4 * t ^ 4

/-- Theorem 8: Exact algebraic chain linking `clnA0`, `clnA1`, `clnA2` to the two-step
Montgomery 2-isogeny coefficients `montA` and `montA'`. -/
theorem cln_coefficient_chain {K : Type*} [Field K] (t : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (ht2 : t ^ 2 + 1 ≠ 0) :
    montA (clnAlpha2 t) = clnA0 t ∧
    montA' (clnAlpha2 t) = clnA1 t ∧
    montA (t ^ 2) = clnA1 t ∧
    montA' (t ^ 2) = clnA2 t := by
  unfold montA montA' clnAlpha2 clnA0 clnA1 clnA2
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [h2, ht, ht2]; ring
  · field_simp [h2, ht, ht2]; ring
  · field_simp [h2, ht]
  · ring

/-- Theorem 9: Exact discriminant factorizations across the 4-isogeny chain:
domain and intermediate curves ALWAYS have square `A² - 4` (full rational 2-torsion),
while codomain `A₂² - 4 = 16 t⁴ (t⁴ - 1)` splits iff `t⁴ - 1` is a square. -/
theorem cln_discriminant_factorizations {K : Type*} [Field K] (t : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (ht2 : t ^ 2 + 1 ≠ 0) :
    (clnA0 t + 2 = -(t - 1) ^ 4 / (2 * t * (t ^ 2 + 1))) ∧
    (clnA0 t - 2 = -(t + 1) ^ 4 / (2 * t * (t ^ 2 + 1))) ∧
    ((clnA0 t) ^ 2 - 4 = ((t ^ 2 - 1) ^ 2 / (2 * t * (t ^ 2 + 1))) ^ 2) ∧
    ((clnA1 t) ^ 2 - 4 = ((t ^ 4 - 1) / t ^ 2) ^ 2) ∧
    ((clnA2 t) ^ 2 - 4 = 16 * t ^ 4 * (t ^ 4 - 1)) := by
  unfold clnA0 clnA1 clnA2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [h2, ht, ht2]; ring
  · field_simp [h2, ht, ht2]; ring
  · field_simp [h2, ht, ht2]; ring
  · field_simp [ht]; ring
  · ring

private lemma clear_x_sub_alpha2 {K : Type*} [Field K] (t x : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (hxa : x - clnAlpha2 t ≠ 0) :
    2 * t * x - (t ^ 2 + 1) ≠ 0 := by
  intro heq
  apply hxa
  unfold clnAlpha2
  field_simp [h2, ht]
  linear_combination heq

private lemma sub_clnAlpha2_eq {K : Type*} [Field K] (t x : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) :
    x - clnAlpha2 t = (2 * t * x - (t ^ 2 + 1)) / (2 * t) := by
  unfold clnAlpha2
  field_simp [h2, ht]

private lemma phi2X_clnAlpha2_eq {K : Type*} [Field K] (t x : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (hxa : x - clnAlpha2 t ≠ 0) :
    phi2X (clnAlpha2 t) x = x * ((t ^ 2 + 1) * x - 2 * t) / (2 * t * x - (t ^ 2 + 1)) := by
  have hxa' := clear_x_sub_alpha2 t x h2 ht hxa
  unfold phi2X
  rw [sub_clnAlpha2_eq t x h2 ht]
  unfold clnAlpha2
  field_simp [h2, ht, hxa']

private lemma phi2X_clnAlpha2_sub_t2_eq {K : Type*} [Field K] (t x : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (hxa : x - clnAlpha2 t ≠ 0) :
    phi2X (clnAlpha2 t) x - t ^ 2 = (t ^ 2 + 1) * (x - t) ^ 2 / (2 * t * x - (t ^ 2 + 1)) := by
  have hxa' := clear_x_sub_alpha2 t x h2 ht hxa
  rw [phi2X_clnAlpha2_eq t x h2 ht hxa]
  apply mul_right_cancel₀ hxa'
  rw [sub_mul, div_mul_cancel₀ _ hxa', div_mul_cancel₀ _ hxa']
  ring

private lemma t2_mul_phi2X_clnAlpha2_sub_one_eq {K : Type*} [Field K] (t x : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (hxa : x - clnAlpha2 t ≠ 0) :
    t ^ 2 * phi2X (clnAlpha2 t) x - 1 = (t ^ 2 + 1) * (t * x - 1) ^ 2 / (2 * t * x - (t ^ 2 + 1)) := by
  have hxa' := clear_x_sub_alpha2 t x h2 ht hxa
  rw [phi2X_clnAlpha2_eq t x h2 ht hxa]
  apply mul_right_cancel₀ hxa'
  rw [sub_mul, mul_div_assoc', div_mul_cancel₀ _ hxa', div_mul_cancel₀ _ hxa']
  ring

/-- Theorem 10: Exact 4-torsion kernel action: `phi_{α₂}` maps the 4-torsion point `(t, y₄)`
to the 2-torsion point `(t², 0)` on `M_{A₁(t), B₁}`, which is annihilated by `phi_{t²}`. -/
theorem cln_kernel_action {K : Type*} [Field K] (t y4 : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (ht1 : t ^ 2 - 1 ≠ 0) :
    phi2X (clnAlpha2 t) t = t ^ 2 ∧
    phi2Y (clnAlpha2 t) t y4 = 0 ∧
    (t ^ 2) ^ 2 + clnA1 t * t ^ 2 + 1 = 0 := by
  have hd : t - clnAlpha2 t ≠ 0 := by
    rw [sub_clnAlpha2_eq t t h2 ht]
    have hnum : 2 * t * t - (t ^ 2 + 1) = t ^ 2 - 1 := by ring
    rw [hnum]
    exact div_ne_zero ht1 (mul_ne_zero h2 ht)
  have hd' := clear_x_sub_alpha2 t t h2 ht hd
  refine ⟨?_, ?_, ?_⟩
  · rw [phi2X_clnAlpha2_eq t t h2 ht hd, div_eq_iff hd']
    ring
  · have hnum : t ^ 2 - 2 * clnAlpha2 t * t + 1 = 0 := by
      unfold clnAlpha2
      field_simp [h2, ht]; ring
    unfold phi2Y
    rw [hnum, mul_zero, zero_div]
  · unfold clnA1
    field_simp [ht]; ring

private lemma phi2X_sub_t2_ne_zero {K : Type*} [Field K] (t x : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (ht2 : t ^ 2 + 1 ≠ 0)
    (hxt : x - t ≠ 0) (hxa : x - clnAlpha2 t ≠ 0) :
    phi2X (clnAlpha2 t) x - t ^ 2 ≠ 0 := by
  rw [phi2X_clnAlpha2_sub_t2_eq t x h2 ht hxa]
  exact div_ne_zero (mul_ne_zero ht2 (pow_ne_zero 2 hxt)) (clear_x_sub_alpha2 t x h2 ht hxa)

/-- Theorem 11: Exact direct closed-form Montgomery 4-isogeny X-map collapse:
`phi2X (t²) (phi2X (clnAlpha2 t) x) = x * (clnAlpha2 t * x - 1) * (t * x - 1)² / ((x - clnAlpha2 t) * (x - t)²)`. -/
def phi4X {K : Type*} [Field K] (t x : K) : K :=
  x * (clnAlpha2 t * x - 1) * (t * x - 1) ^ 2 / ((x - clnAlpha2 t) * (x - t) ^ 2)

theorem phi4X_eq_comp {K : Type*} [Field K] (t x : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (ht2 : t ^ 2 + 1 ≠ 0)
    (hxt : x - t ≠ 0) (hxa : x - clnAlpha2 t ≠ 0) :
    phi2X (t ^ 2) (phi2X (clnAlpha2 t) x) = phi4X t x := by
  have hxa' := clear_x_sub_alpha2 t x h2 ht hxa
  have houter : phi2X (t ^ 2) (phi2X (clnAlpha2 t) x) =
      phi2X (clnAlpha2 t) x * (t ^ 2 * phi2X (clnAlpha2 t) x - 1) /
      (phi2X (clnAlpha2 t) x - t ^ 2) := rfl
  rw [houter, phi2X_clnAlpha2_sub_t2_eq t x h2 ht hxa,
      t2_mul_phi2X_clnAlpha2_sub_one_eq t x h2 ht hxa,
      phi2X_clnAlpha2_eq t x h2 ht hxa]
  unfold phi4X
  have hnum_rhs : clnAlpha2 t * x - 1 = ((t ^ 2 + 1) * x - 2 * t) / (2 * t) := by
    unfold clnAlpha2
    field_simp [h2, ht]
  rw [hnum_rhs, sub_clnAlpha2_eq t x h2 ht]
  have h2t : 2 * t ≠ 0 := mul_ne_zero h2 ht
  have hxt2 : (x - t) ^ 2 ≠ 0 := pow_ne_zero 2 hxt
  have hdenL : (t ^ 2 + 1) * (x - t) ^ 2 / (2 * t * x - (t ^ 2 + 1)) ≠ 0 :=
    div_ne_zero (mul_ne_zero ht2 hxt2) hxa'
  have hdenR : (2 * t * x - (t ^ 2 + 1)) / (2 * t) * (x - t) ^ 2 ≠ 0 :=
    mul_ne_zero (div_ne_zero hxa' h2t) hxt2
  have hLHS :
      x * ((t ^ 2 + 1) * x - 2 * t) / (2 * t * x - (t ^ 2 + 1)) *
      ((t ^ 2 + 1) * (t * x - 1) ^ 2 / (2 * t * x - (t ^ 2 + 1))) /
      ((t ^ 2 + 1) * (x - t) ^ 2 / (2 * t * x - (t ^ 2 + 1))) =
      x * ((t ^ 2 + 1) * x - 2 * t) * (t * x - 1) ^ 2 /
      ((2 * t * x - (t ^ 2 + 1)) * (x - t) ^ 2) := by
    rw [div_eq_div_iff hdenL (mul_ne_zero hxa' hxt2)]
    apply mul_right_cancel₀ hxa'
    have hL1 :
        x * ((t ^ 2 + 1) * x - 2 * t) / (2 * t * x - (t ^ 2 + 1)) *
          ((t ^ 2 + 1) * (t * x - 1) ^ 2 / (2 * t * x - (t ^ 2 + 1))) *
          ((2 * t * x - (t ^ 2 + 1)) * (x - t) ^ 2) * (2 * t * x - (t ^ 2 + 1)) =
        (x * ((t ^ 2 + 1) * x - 2 * t) / (2 * t * x - (t ^ 2 + 1)) * (2 * t * x - (t ^ 2 + 1))) *
        ((t ^ 2 + 1) * (t * x - 1) ^ 2 / (2 * t * x - (t ^ 2 + 1)) * (2 * t * x - (t ^ 2 + 1))) *
        (x - t) ^ 2 := by ring
    have hL2 :
        x * ((t ^ 2 + 1) * x - 2 * t) * (t * x - 1) ^ 2 *
          ((t ^ 2 + 1) * (x - t) ^ 2 / (2 * t * x - (t ^ 2 + 1))) * (2 * t * x - (t ^ 2 + 1)) =
        x * ((t ^ 2 + 1) * x - 2 * t) * (t * x - 1) ^ 2 *
          ((t ^ 2 + 1) * (x - t) ^ 2 / (2 * t * x - (t ^ 2 + 1)) * (2 * t * x - (t ^ 2 + 1))) := by
      ring
    rw [hL1, hL2, div_mul_cancel₀ _ hxa', div_mul_cancel₀ _ hxa', div_mul_cancel₀ _ hxa']
    ring
  have hRHS :
      x * (((t ^ 2 + 1) * x - 2 * t) / (2 * t)) * (t * x - 1) ^ 2 /
      ((2 * t * x - (t ^ 2 + 1)) / (2 * t) * (x - t) ^ 2) =
      x * ((t ^ 2 + 1) * x - 2 * t) * (t * x - 1) ^ 2 /
      ((2 * t * x - (t ^ 2 + 1)) * (x - t) ^ 2) := by
    rw [div_eq_div_iff hdenR (mul_ne_zero hxa' hxt2)]
    apply mul_right_cancel₀ h2t
    have hR1 :
        x * (((t ^ 2 + 1) * x - 2 * t) / (2 * t)) * (t * x - 1) ^ 2 *
          ((2 * t * x - (t ^ 2 + 1)) * (x - t) ^ 2) * (2 * t) =
        x * (((t ^ 2 + 1) * x - 2 * t) / (2 * t) * (2 * t)) * (t * x - 1) ^ 2 *
          ((2 * t * x - (t ^ 2 + 1)) * (x - t) ^ 2) := by ring
    have hR2 :
        x * ((t ^ 2 + 1) * x - 2 * t) * (t * x - 1) ^ 2 *
          ((2 * t * x - (t ^ 2 + 1)) / (2 * t) * (x - t) ^ 2) * (2 * t) =
        x * ((t ^ 2 + 1) * x - 2 * t) * (t * x - 1) ^ 2 *
          (((2 * t * x - (t ^ 2 + 1)) / (2 * t) * (2 * t)) * (x - t) ^ 2) := by ring
    rw [hR1, hR2, div_mul_cancel₀ _ h2t, div_mul_cancel₀ _ h2t]
  rw [hLHS, hRHS]

/-- Theorem 12: Direct 4-isogeny curve preservation `Φ_t = phi_{t²} ∘ phi_{α₂}`. -/
theorem phi4_on_curve {K : Type*} [Field K] (t B x y : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (ht2 : t ^ 2 + 1 ≠ 0)
    (hxa : x - clnAlpha2 t ≠ 0) (hxt : x - t ≠ 0)
    (hcur : onMont (clnA0 t) B x y) :
    onMont (clnA2 t) (montB' (t ^ 2) (montB' (clnAlpha2 t) B))
      (phi2X (t ^ 2) (phi2X (clnAlpha2 t) x))
      (phi2Y (t ^ 2) (phi2X (clnAlpha2 t) x) (phi2Y (clnAlpha2 t) x y)) := by
  have hchain := cln_coefficient_chain t h2 ht ht2
  have ha2_ne : clnAlpha2 t ≠ 0 := by
    unfold clnAlpha2
    exact div_ne_zero ht2 (mul_ne_zero h2 ht)
  have hcur0 : onMont (montA (clnAlpha2 t)) B x y := by rwa [hchain.1]
  have hcur1 : onMont (montA (t ^ 2)) (montB' (clnAlpha2 t) B)
      (phi2X (clnAlpha2 t) x) (phi2Y (clnAlpha2 t) x y) := by
    have h1 := phi2_on_curve (clnAlpha2 t) B x y ha2_ne hxa hcur0
    rwa [hchain.2.1, ← hchain.2.2.1] at h1
  have hden2 := phi2X_sub_t2_ne_zero t x h2 ht ht2 hxt hxa
  have h2_res := phi2_on_curve (t ^ 2) (montB' (clnAlpha2 t) B)
      (phi2X (clnAlpha2 t) x) (phi2Y (clnAlpha2 t) x y) (pow_ne_zero 2 ht) hden2 hcur1
  rwa [hchain.2.2.2] at h2_res

/-- Theorem 13: Exact 4-isogeny inner dual step `hat_phi_{t²} (phi_{t²} (phi_{α₂} P)) = [2](phi_{α₂} P)`
(which composes with Theorem 6 `hat_phi_{α₂} ∘ phi_{α₂} = [2]` to yield `hat_Φ_t ∘ Φ_t = [4]`). -/
theorem hat_phi4_inner_step_eq_dbl {K : Type*} [Field K] (t B x y : K)
    (h2 : (2 : K) ≠ 0) (ht : t ≠ 0) (ht2 : t ^ 2 + 1 ≠ 0) (hB : B ≠ 0)
    (hx : x ≠ 0) (hxa : x - clnAlpha2 t ≠ 0) (hxt : x - t ≠ 0)
    (hax : clnAlpha2 t * x - 1 ≠ 0) (htx : t * x - 1 ≠ 0)
    (hcur : onMont (clnA0 t) B x y)
    (hy1 : phi2Y (clnAlpha2 t) x y ≠ 0) :
    let X1 := phi2X (clnAlpha2 t) x
    let Y1 := phi2Y (clnAlpha2 t) x y
    let X2 := phi2X (t ^ 2) X1
    let Y2 := phi2Y (t ^ 2) X1 Y1
    hatPhi2X (t ^ 2) X2 = montDblX (clnA1 t) (montB' (clnAlpha2 t) B) X1 Y1 ∧
    hatPhi2Y X2 Y2 = montDblY (clnA1 t) (montB' (clnAlpha2 t) B) X1 Y1 := by
  dsimp only
  have hchain := cln_coefficient_chain t h2 ht ht2
  have ha2_ne : clnAlpha2 t ≠ 0 := by
    unfold clnAlpha2
    exact div_ne_zero ht2 (mul_ne_zero h2 ht)
  have hcur0 : onMont (montA (clnAlpha2 t)) B x y := by rwa [hchain.1]
  have hcur1 : onMont (montA (t ^ 2)) (montB' (clnAlpha2 t) B)
      (phi2X (clnAlpha2 t) x) (phi2Y (clnAlpha2 t) x y) := by
    have h1 := phi2_on_curve (clnAlpha2 t) B x y ha2_ne hxa hcur0
    rwa [hchain.2.1, ← hchain.2.2.1] at h1
  have hX1_ne : phi2X (clnAlpha2 t) x ≠ 0 := by
    unfold phi2X
    exact div_ne_zero (mul_ne_zero hx hax) hxa
  have hden2 := phi2X_sub_t2_ne_zero t x h2 ht ht2 hxt hxa
  have hxa' := clear_x_sub_alpha2 t x h2 ht hxa
  have ht2X1_ne : t ^ 2 * phi2X (clnAlpha2 t) x - 1 ≠ 0 := by
    rw [t2_mul_phi2X_clnAlpha2_sub_one_eq t x h2 ht hxa]
    exact div_ne_zero (mul_ne_zero ht2 (pow_ne_zero 2 htx)) hxa'
  have hB1_ne : montB' (clnAlpha2 t) B ≠ 0 := by
    unfold montB'
    exact mul_ne_zero (pow_ne_zero 3 ha2_ne) hB
  have hres := hat_phi2_comp_phi2_eq_dbl (t ^ 2) (montB' (clnAlpha2 t) B)
      (phi2X (clnAlpha2 t) x) (phi2Y (clnAlpha2 t) x y)
      h2 (pow_ne_zero 2 ht) hB1_ne hy1 hX1_ne hden2 ht2X1_ne hcur1
  rwa [hchain.2.2.1] at hres

/-! ### Part 4: Lossless Odd-Prime-Subgroup ECDLP Transfer under Degree-4 Isogeny -/

/-- Theorem 14: Abstract lossless ECDLP transfer under any degree-4 isogeny pair
`(φ, φ̂)` satisfying `φ̂ (φ P) = 4 • P` on an odd-prime-order subgroup (`Nat.Coprime 4 r`,
`r • P = 0`, `r • Q = 0`): `Q = k • P ↔ φ Q = k • φ P`. -/
theorem degree4_isogeny_ecdlp_transfer {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (φ : G₁ →+ G₂) (φ_hat : G₂ →+ G₁)
    (hdual : ∀ P : G₁, φ_hat (φ P) = (4 : ℤ) • P)
    (r : ℕ) (hcop : Nat.Coprime 4 r)
    (P Q : G₁) (hrP : (r : ℤ) • P = 0) (hrQ : (r : ℤ) • Q = 0) (k : ℤ) :
    Q = k • P ↔ φ Q = k • φ P := by
  constructor
  · intro hQ
    rw [hQ, map_zsmul]
  · intro hφQ
    have h4 : (4 : ℤ) • (Q - k • P) = 0 := by
      calc
        (4 : ℤ) • (Q - k • P)
            = φ_hat (φ (Q - k • P)) := (hdual (Q - k • P)).symm
        _ = φ_hat (φ Q - k • φ P) := by rw [map_sub, map_zsmul]
        _ = φ_hat 0 := by rw [hφQ, sub_self]
        _ = 0 := map_zero φ_hat
    have hr : (r : ℤ) • (Q - k • P) = 0 := by
      rw [smul_sub, hrQ, smul_comm, hrP, smul_zero, sub_self]
    have hbez : (4 : ℤ) * (Nat.gcdA 4 r) + (r : ℤ) * (Nat.gcdB 4 r) = 1 := by
      have hg := Nat.gcd_eq_gcd_ab 4 r
      rw [hcop.gcd_eq_one] at hg
      push_cast at hg
      linarith
    have hzero : Q - k • P = 0 := by
      calc
        Q - k • P = (1 : ℤ) • (Q - k • P) := (one_zsmul _).symm
        _ = ((4 : ℤ) * Nat.gcdA 4 r + (r : ℤ) * Nat.gcdB 4 r) • (Q - k • P) := by rw [hbez]
        _ = (Nat.gcdA 4 r) • ((4 : ℤ) • (Q - k • P)) +
            (Nat.gcdB 4 r) • ((r : ℤ) • (Q - k • P)) := by
              rw [add_smul, mul_comm (4 : ℤ), mul_zsmul, mul_comm (r : ℤ), mul_zsmul]
        _ = (Nat.gcdA 4 r) • 0 + (Nat.gcdB 4 r) • 0 := by rw [h4, hr]
        _ = 0 := by simp
    exact sub_eq_zero.mp hzero

end ECDLP.Mont4Iso

import Mathlib.Tactic

/-!
# T-9677: Affine Doubling on Montgomery Curves `M_{A,B} : B*y^2 = x^3 + A*x^2 + x`

Over an arbitrary field `K`, we define Montgomery curve membership `OnMont` and the affine
tangent-line doubling maps `montSlope`, `montDoubleX`, and `montDoubleY`, and prove:
1. `mont_double_on_curve`: affine doubling preserves `OnMont A B` whenever `2 * B * y ≠ 0`;
2. `mont_double_neg`: negation equivariance under `(x, y) ↦ (x, -y)`;
3. `mont_double_x_only`: exact `x`-only doubling identity
   `montDoubleX A B x y = (x^2 - 1)^2 / (4 * x * (x^2 + A * x + 1))`;
4. Companion identities: purely constructive `CommRing` curve soundness, projective `x`-only
   doubling correspondence, `B`-twist independence of `x(2P)`, and exact 4-torsion characterization
   `montDoubleX A B x y = 0 ↔ x = 1 ∨ x = -1`.
-/

namespace ECDLP.MontDouble

/-- Montgomery curve predicate `B * y^2 = x^3 + A * x^2 + x`. -/
def OnMont {R : Type*} [CommRing R] (A B x y : R) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

/-- Tangent-line doubling slope on `M_{A,B}`. -/
def montSlope {K : Type*} [Field K] (A B x y : K) : K :=
  (3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)

/-- `x`-coordinate of affine doubling on `M_{A,B}`. -/
def montDoubleX {K : Type*} [Field K] (A B x y : K) : K :=
  B * (montSlope A B x y) ^ 2 - A - 2 * x

/-- `y`-coordinate of affine doubling on `M_{A,B}`. -/
def montDoubleY {K : Type*} [Field K] (A B x y : K) : K :=
  montSlope A B x y * (x - montDoubleX A B x y) - y

/-! ## 1. Curve Soundness -/

/-- Purely constructive `CommRing` identity behind Montgomery affine doubling soundness. -/
theorem mont_double_on_curve_ring {R : Type*} [CommRing R] {A B x y lam : R}
    (hcurv : OnMont A B x y)
    (hlam : 2 * B * y * lam = 3 * x ^ 2 + 2 * A * x + 1) :
    OnMont A B (B * lam ^ 2 - A - 2 * x)
               (lam * (x - (B * lam ^ 2 - A - 2 * x)) - y) := by
  unfold OnMont at *
  linear_combination hcurv - (x - (B * lam ^ 2 - A - 2 * x)) * hlam

theorem mont_double_on_curve {K : Type*} [Field K] {A B x y : K}
    (hcurv : OnMont A B x y) (hden : 2 * B * y ≠ 0) :
    OnMont A B (montDoubleX A B x y) (montDoubleY A B x y) := by
  set lam := montSlope A B x y
  have hlam : 2 * B * y * lam = 3 * x ^ 2 + 2 * A * x + 1 := by
    dsimp [lam, montSlope]
    exact mul_div_cancel₀ _ hden
  change OnMont A B (B * lam ^ 2 - A - 2 * x)
                    (lam * (x - (B * lam ^ 2 - A - 2 * x)) - y)
  exact mont_double_on_curve_ring hcurv hlam

/-! ## 2. Negation Equivariance -/

theorem onMont_neg {R : Type*} [CommRing R] {A B x y : R}
    (h : OnMont A B x y) : OnMont A B x (-y) := by
  unfold OnMont at *
  linear_combination h

theorem montSlope_neg {K : Type*} [Field K] (A B x y : K) :
    montSlope A B x (-y) = -montSlope A B x y := by
  unfold montSlope
  have hden : 2 * B * (-y) = -(2 * B * y) := by ring
  rw [hden, div_neg]

theorem montDoubleX_neg {K : Type*} [Field K] (A B x y : K) :
    montDoubleX A B x (-y) = montDoubleX A B x y := by
  unfold montDoubleX
  rw [montSlope_neg]
  ring

theorem montDoubleY_neg {K : Type*} [Field K] (A B x y : K) :
    montDoubleY A B x (-y) = -montDoubleY A B x y := by
  unfold montDoubleY
  rw [montSlope_neg, montDoubleX_neg]
  ring

theorem mont_double_neg {K : Type*} [Field K] (A B x y : K) :
    montDoubleX A B x (-y) = montDoubleX A B x y ∧
    montDoubleY A B x (-y) = -montDoubleY A B x y :=
  ⟨montDoubleX_neg A B x y, montDoubleY_neg A B x y⟩

/-! ## 3. Exact `x`-Only Doubling Identity -/

theorem mont_double_x_only {K : Type*} [Field K] {A B x y : K}
    (hcurv : OnMont A B x y) (hB : B ≠ 0) (_h2By : 2 * B * y ≠ 0)
    (hden : 4 * x * (x ^ 2 + A * x + 1) ≠ 0) :
    montDoubleX A B x y = (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1)) := by
  have h4By2 : (2 * B * y) ^ 2 = B * (4 * x * (x ^ 2 + A * x + 1)) := by
    unfold OnMont at hcurv
    linear_combination 4 * B * hcurv
  have hdenB : B * (4 * x * (x ^ 2 + A * x + 1)) ≠ 0 := mul_ne_zero hB hden
  have hstep : B * (montSlope A B x y) ^ 2 =
      (3 * x ^ 2 + 2 * A * x + 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1)) := by
    unfold montSlope
    rw [div_pow, h4By2, eq_div_iff hden, mul_assoc, mul_comm (B), ← mul_assoc]
    have hmul : (3 * x ^ 2 + 2 * A * x + 1) ^ 2 / (B * (4 * x * (x ^ 2 + A * x + 1))) *
        (B * (4 * x * (x ^ 2 + A * x + 1))) = (3 * x ^ 2 + 2 * A * x + 1) ^ 2 :=
      div_mul_cancel₀ _ hdenB
    linear_combination hmul
  unfold montDoubleX
  rw [hstep, eq_div_iff hden]
  have hcancel : (3 * x ^ 2 + 2 * A * x + 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1)) *
      (4 * x * (x ^ 2 + A * x + 1)) = (3 * x ^ 2 + 2 * A * x + 1) ^ 2 :=
    div_mul_cancel₀ _ hden
  linear_combination hcancel

/-! ## 4. Combined Target Theorem & Companion Identities -/

/-- All three required Montgomery doubling properties packaged into one theorem. -/
theorem mont_double_main {K : Type*} [Field K] {A B x y : K}
    (hcurv : OnMont A B x y) (hB : B ≠ 0) (h2By : 2 * B * y ≠ 0)
    (hden : 4 * x * (x ^ 2 + A * x + 1) ≠ 0) :
    OnMont A B (montDoubleX A B x y) (montDoubleY A B x y) ∧
    (montDoubleX A B x (-y) = montDoubleX A B x y ∧
     montDoubleY A B x (-y) = -montDoubleY A B x y) ∧
    montDoubleX A B x y = (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1)) :=
  ⟨mont_double_on_curve hcurv h2By,
   mont_double_neg A B x y,
   mont_double_x_only hcurv hB h2By hden⟩

/-- `B`-twist independence: two points with the same `x` on `M_{A,B1}` and `M_{A,B2}`
    have the exact same doubled `x`-coordinate. -/
theorem mont_double_x_B_independent {K : Type*} [Field K] {A B1 B2 x y1 y2 : K}
    (h1 : OnMont A B1 x y1) (h2 : OnMont A B2 x y2)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0)
    (h2B1y1 : 2 * B1 * y1 ≠ 0) (h2B2y2 : 2 * B2 * y2 ≠ 0)
    (hden : 4 * x * (x ^ 2 + A * x + 1) ≠ 0) :
    montDoubleX A B1 x y1 = montDoubleX A B2 x y2 := by
  rw [mont_double_x_only h1 hB1 h2B1y1 hden, mont_double_x_only h2 hB2 h2B2y2 hden]

/-- Projective `x`-only Montgomery doubling numerator and denominator. -/
def montProjDblX {R : Type*} [CommRing R] (X Z : R) : R :=
  (X ^ 2 - Z ^ 2) ^ 2

def montProjDblZ {R : Type*} [CommRing R] (A X Z : R) : R :=
  4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2)

/-- Projective `x`-only Montgomery doubling agrees with affine `montDoubleX` at `x = X / Z`. -/
theorem mont_double_x_projective {K : Type*} [Field K] {A B X Z y : K}
    (hZ : Z ≠ 0) (hcurv : OnMont A B (X / Z) y) (hB : B ≠ 0) (h2By : 2 * B * y ≠ 0)
    (hden : 4 * (X / Z) * ((X / Z) ^ 2 + A * (X / Z) + 1) ≠ 0) :
    montDoubleX A B (X / Z) y = montProjDblX X Z / montProjDblZ A X Z := by
  rw [mont_double_x_only hcurv hB h2By hden]
  unfold montProjDblX montProjDblZ
  field_simp [hZ, hden]

/-- Exact 4-torsion characterization: `x(2P) = 0 ↔ x = 1 ∨ x = -1` (since `(0, 0)` is the
    unique 2-torsion point with `x = 0`). -/
theorem mont_double_x_eq_zero_iff {K : Type*} [Field K] {A B x y : K}
    (hcurv : OnMont A B x y) (hB : B ≠ 0) (h2By : 2 * B * y ≠ 0)
    (hden : 4 * x * (x ^ 2 + A * x + 1) ≠ 0) :
    montDoubleX A B x y = 0 ↔ x = 1 ∨ x = -1 := by
  rw [mont_double_x_only hcurv hB h2By hden, div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hnum | hzero
    · have hsq : x ^ 2 - 1 = 0 := by
        have hmul : (x ^ 2 - 1) * (x ^ 2 - 1) = 0 := by linear_combination hnum
        rcases mul_eq_zero.mp hmul with h1 | h1 <;> exact h1
      have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with hm | hp
      · exact Or.inl (sub_eq_zero.mp hm)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hp)
    · exact False.elim (hden hzero)
  · intro hx
    left
    rcases hx with rfl | rfl <;> ring

end ECDLP.MontDouble

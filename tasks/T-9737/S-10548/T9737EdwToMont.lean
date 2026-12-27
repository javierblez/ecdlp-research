import Mathlib.Tactic

/-!
# T-9737 (Wave R1082 Step 1): Forward Soundness of the Twisted-Edwards-to-Montgomery Map

Standalone zero-sorry Lean 4 formalization in `namespace R1082` proving `H1` over any
`{K : Type*} [Field K]`:
for all `a d x y : K` with `a - d ≠ 0`, `1 - y ≠ 0`, and `x ≠ 0`,
  `OnEdw a d x y → OnMont (montA a d) (montB a d) (edwToMontU y) (edwToMontV x y)`,
together with a purely constructive `CommRing` cleared-denominator cofactor identity, exact
rational residual, `iff` correspondence when `2 ≠ 0` and `1 + y ≠ 0`, negation equivariance
`Φ(-x, y) = (u, -v)`, smoothness identity `A^2 - 4 = 16 * a * d / (a - d)^2`, and
well-definedness of `u + 1 = 2 / (1 - y)`.
-/

namespace R1082

/-- Twisted Edwards curve predicate `E_{a,d} : a * x^2 + y^2 = 1 + d * x^2 * y^2`. -/
def OnEdw {K : Type*} [Field K] (a d x y : K) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Montgomery curve predicate `M_{A,B} : B * v^2 = u^3 + A * u^2 + u`. -/
def OnMont {K : Type*} [Field K] (A B u v : K) : Prop :=
  B * v ^ 2 = u ^ 3 + A * u ^ 2 + u

/-- Montgomery parameter `A = 2 * (a + d) / (a - d)`. -/
def montA {K : Type*} [Field K] (a d : K) : K :=
  2 * (a + d) / (a - d)

/-- Montgomery parameter `B = 4 / (a - d)`. -/
def montB {K : Type*} [Field K] (a d : K) : K :=
  4 / (a - d)

/-- Forward map `u`-coordinate `u = (1 + y) / (1 - y)`. -/
def edwToMontU {K : Type*} [Field K] (y : K) : K :=
  (1 + y) / (1 - y)

/-- Forward map `v`-coordinate `v = (1 + y) / ((1 - y) * x)`. -/
def edwToMontV {K : Type*} [Field K] (x y : K) : K :=
  (1 + y) / ((1 - y) * x)

/-- Target contract `R1082.H1`: forward soundness `E_{a,d} → M_{A,B}`. -/
def H1 (K : Type*) [Field K] : Prop :=
  ∀ (a d x y : K), a - d ≠ 0 → 1 - y ≠ 0 → x ≠ 0 → OnEdw a d x y →
    OnMont (montA a d) (montB a d) (edwToMontU y) (edwToMontV x y)

/-- Purely constructive `[CommRing R]` cleared-denominator polynomial cofactor identity. -/
theorem edwToMont_cleared_ring {R : Type*} [CommRing R] (a d x y : R) :
    4 * (1 + y) ^ 2 * (1 - y) -
      x ^ 2 * (1 + y) *
        ((a - d) * (1 + y) ^ 2 + 2 * (a + d) * (1 + y) * (1 - y) + (a - d) * (1 - y) ^ 2) =
    4 * (1 + y) * ((1 + d * x ^ 2 * y ^ 2) - (a * x ^ 2 + y ^ 2)) := by
  ring

/-- Exact rational residual identity over any `[Field K]` (all characteristics). -/
theorem edwToMont_diff {K : Type*} [Field K] {a d x y : K}
    (had : a - d ≠ 0) (hy : 1 - y ≠ 0) (hx : x ≠ 0) :
    montB a d * (edwToMontV x y) ^ 2 -
      ((edwToMontU y) ^ 3 + montA a d * (edwToMontU y) ^ 2 + edwToMontU y) =
    4 * (1 + y) * ((1 + d * x ^ 2 * y ^ 2) - (a * x ^ 2 + y ^ 2)) /
      ((a - d) * (1 - y) ^ 3 * x ^ 2) := by
  unfold montA montB edwToMontU edwToMontV
  field_simp [had, hy, hx]
  ring

/-- Exact Wave R1082 Step 1 target theorem over any `[Field K]` (all characteristics). -/
theorem h1_proof {K : Type*} [Field K] : R1082.H1 K := by
  intro a d x y had hy hx hon
  unfold OnEdw at hon
  unfold OnMont
  have hdiff := edwToMont_diff (a := a) (d := d) (x := x) (y := y) had hy hx
  have hzero : (1 + d * x ^ 2 * y ^ 2) - (a * x ^ 2 + y ^ 2) = 0 := by
    linear_combination -hon
  rw [hzero, mul_zero, zero_div] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Exact biconditional `OnEdw ↔ OnMont` whenever `2 ≠ 0` and `1 + y ≠ 0`. -/
theorem edwToMont_iff {K : Type*} [Field K] {a d x y : K}
    (h2 : (2 : K) ≠ 0) (had : a - d ≠ 0) (hy : 1 - y ≠ 0) (hy1 : 1 + y ≠ 0) (hx : x ≠ 0) :
    OnEdw a d x y ↔ OnMont (montA a d) (montB a d) (edwToMontU y) (edwToMontV x y) := by
  constructor
  · exact h1_proof a d x y had hy hx
  · intro hon
    unfold OnMont at hon
    unfold OnEdw
    have hdiff := edwToMont_diff (a := a) (d := d) (x := x) (y := y) had hy hx
    have hzero : montB a d * (edwToMontV x y) ^ 2 -
        ((edwToMontU y) ^ 3 + montA a d * (edwToMontU y) ^ 2 + edwToMontU y) = 0 :=
      sub_eq_zero.mpr hon
    rw [hzero] at hdiff
    have hden : (a - d) * (1 - y) ^ 3 * x ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero had (pow_ne_zero 3 hy)) (pow_ne_zero 2 hx)
    have hnum : 4 * (1 + y) * ((1 + d * x ^ 2 * y ^ 2) - (a * x ^ 2 + y ^ 2)) = 0 :=
      (div_eq_zero_iff.mp hdiff.symm).resolve_right hden
    have h4 : (4 : K) ≠ 0 := by
      have hpow : (4 : K) = (2 : K) ^ 2 := by norm_num
      rw [hpow]
      exact pow_ne_zero 2 h2
    have hpref : 4 * (1 + y) ≠ 0 := mul_ne_zero h4 hy1
    have hcurve : (1 + d * x ^ 2 * y ^ 2) - (a * x ^ 2 + y ^ 2) = 0 :=
      (mul_eq_zero.mp hnum).resolve_left hpref
    linear_combination -hcurve

/-- Negation equivariance: Edwards negation `(-x, y)` maps to Montgomery negation `(u, -v)`. -/
theorem edwToMont_neg_equiv {K : Type*} [Field K] (x y : K) :
    edwToMontU y = edwToMontU y ∧ edwToMontV (-x) y = -(edwToMontV x y) := by
  refine ⟨rfl, ?_⟩
  unfold edwToMontV
  have hden : (1 - y) * (-x) = -((1 - y) * x) := by ring
  rw [hden, div_neg]

/-- Exact Montgomery non-degeneracy (smoothness) identity `A^2 - 4 = 16 * a * d / (a - d)^2`. -/
theorem edwToMont_nondegenerate {K : Type*} [Field K] {a d : K} (had : a - d ≠ 0) :
    montA a d ^ 2 - 4 = 16 * a * d / (a - d) ^ 2 := by
  unfold montA
  field_simp [had]
  ring

/-- Inverse-map denominator identity `u + 1 = 2 / (1 - y)` (nonzero whenever `2 ≠ 0` and `1 - y ≠ 0`). -/
theorem edwToMont_u_add_one {K : Type*} [Field K] {y : K} (hy : 1 - y ≠ 0) :
    edwToMontU y + 1 = 2 / (1 - y) := by
  unfold edwToMontU
  field_simp [hy]
  ring

/-- Non-vanishing of `v = (1 + y) / ((1 - y) * x)` when `1 + y ≠ 0`, `1 - y ≠ 0`, `x ≠ 0`. -/
theorem edwToMont_v_ne_zero {K : Type*} [Field K] {x y : K}
    (hy1 : 1 + y ≠ 0) (hy : 1 - y ≠ 0) (hx : x ≠ 0) :
    edwToMontV x y ≠ 0 := by
  unfold edwToMontV
  exact div_ne_zero hy1 (mul_ne_zero hy hx)

/-- Order-2 Edwards point `(0, -1)` maps `u`-coordinate to `0` (`(0, 0) ∈ M_{A,B}`). -/
theorem edwToMont_twoTorsion_u {K : Type*} [Field K] (a d : K) :
    OnEdw a d 0 (-1) ∧ edwToMontU (-1 : K) = 0 := by
  unfold OnEdw edwToMontU
  refine ⟨by ring, ?_⟩
  simp

end R1082

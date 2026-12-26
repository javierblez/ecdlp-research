import Mathlib.Tactic

/-!
# T-9573: Affine Chord Addition on Short Weierstrass Curves `E_{a,b}`

Over an arbitrary field `K` (no characteristic restriction — valid even in char 2 and 3),
we define short Weierstrass curve membership `OnWeier` and the affine chord-addition maps
`chordSlope`, `addX`, and `addY`, and prove:
1. Commutativity of `chordSlope`, `addX`, and `addY` for `x1 ≠ x2`;
2. Negation equivariance of `chordSlope`, `addX`, and `addY` under `(x, y) ↦ (x, -y)`;
3. Curve soundness: `OnWeier a b x1 y1 → OnWeier a b x2 y2 → x1 ≠ x2 → OnWeier a b (addX ...) (addY ...)`;
4. Companion identities: purely constructive `CommRing` cleared-denominator soundness,
   secant collinearity, chord-inverse cancellation `(P + Q) + (-Q) = P`, and weighted-scaling
   equivariance `(a, b, x, y) ↦ (u^4 a, u^6 b, u^2 x, u^3 y)`.
-/

namespace ECDLP.ChordAdd

/-- Short Weierstrass curve membership `y^2 = x^3 + a*x + b`. -/
def OnWeier {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Affine chord slope `λ(x1, y1, x2, y2) = (y2 - y1) / (x2 - x1)`. -/
def chordSlope {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  (y2 - y1) / (x2 - x1)

/-- `x`-coordinate of affine chord addition: `addX = λ^2 - x1 - x2`. -/
def addX {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  (chordSlope x1 y1 x2 y2) ^ 2 - x1 - x2

/-- `y`-coordinate of affine chord addition: `addY = λ * (x1 - addX) - y1`. -/
def addY {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  chordSlope x1 y1 x2 y2 * (x1 - addX x1 y1 x2 y2) - y1

/-! ## 1. Commutativity -/

theorem chordSlope_comm {K : Type*} [Field K] (x1 y1 x2 y2 : K) (hx : x1 ≠ x2) :
    chordSlope x1 y1 x2 y2 = chordSlope x2 y2 x1 y1 := by
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  unfold chordSlope
  field_simp [h12, h21]
  ring

theorem addX_comm {K : Type*} [Field K] (x1 y1 x2 y2 : K) (hx : x1 ≠ x2) :
    addX x1 y1 x2 y2 = addX x2 y2 x1 y1 := by
  unfold addX
  rw [chordSlope_comm x1 y1 x2 y2 hx]
  ring

theorem addY_comm {K : Type*} [Field K] (x1 y1 x2 y2 : K) (hx : x1 ≠ x2) :
    addY x1 y1 x2 y2 = addY x2 y2 x1 y1 := by
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hsl : chordSlope x1 y1 x2 y2 = chordSlope x2 y2 x1 y1 :=
    chordSlope_comm x1 y1 x2 y2 hx
  have hx3 : addX x1 y1 x2 y2 = addX x2 y2 x1 y1 :=
    addX_comm x1 y1 x2 y2 hx
  have hlam : chordSlope x1 y1 x2 y2 * (x2 - x1) = y2 - y1 := by
    unfold chordSlope
    field_simp [h21]
  unfold addY
  rw [← hsl, ← hx3]
  linear_combination -hlam

theorem add_comm {K : Type*} [Field K] (x1 y1 x2 y2 : K) (hx : x1 ≠ x2) :
    addX x1 y1 x2 y2 = addX x2 y2 x1 y1 ∧
    addY x1 y1 x2 y2 = addY x2 y2 x1 y1 :=
  ⟨addX_comm x1 y1 x2 y2 hx, addY_comm x1 y1 x2 y2 hx⟩

/-! ## 2. Negation Equivariance -/

theorem onWeier_neg {R : Type*} [CommRing R] {a b x y : R}
    (h : OnWeier a b x y) : OnWeier a b x (-y) := by
  unfold OnWeier at *
  linear_combination h

theorem chordSlope_neg {K : Type*} [Field K] (x1 y1 x2 y2 : K) :
    chordSlope x1 (-y1) x2 (-y2) = -chordSlope x1 y1 x2 y2 := by
  unfold chordSlope
  have hnum : (-y2) - (-y1) = -(y2 - y1) := by ring
  rw [hnum, neg_div]

theorem addX_neg {K : Type*} [Field K] (x1 y1 x2 y2 : K) :
    addX x1 (-y1) x2 (-y2) = addX x1 y1 x2 y2 := by
  unfold addX
  rw [chordSlope_neg]
  ring

theorem addY_neg {K : Type*} [Field K] (x1 y1 x2 y2 : K) :
    addY x1 (-y1) x2 (-y2) = -addY x1 y1 x2 y2 := by
  unfold addY
  rw [chordSlope_neg, addX_neg]
  ring

theorem add_neg_equiv {K : Type*} [Field K] (x1 y1 x2 y2 : K) (_hx : x1 ≠ x2) :
    addX x1 (-y1) x2 (-y2) = addX x1 y1 x2 y2 ∧
    addY x1 (-y1) x2 (-y2) = -addY x1 y1 x2 y2 :=
  ⟨addX_neg x1 y1 x2 y2, addY_neg x1 y1 x2 y2⟩

/-! ## 3. Curve Soundness (Valid Over Every Field `K`, All Characteristics) -/

/-- Purely constructive `CommRing` secant-polynomial identity behind curve soundness. -/
theorem add_onWeier_ring {R : Type*} [CommRing R]
    {a b x1 y1 x2 y2 lam : R}
    (h1 : OnWeier a b x1 y1)
    (hsum : lam * (y2 + y1) = x2 ^ 2 + x1 * x2 + x1 ^ 2 + a)
    (hlam : lam * (x2 - x1) = y2 - y1) :
    OnWeier a b (lam ^ 2 - x1 - x2) (lam * (x1 - (lam ^ 2 - x1 - x2)) - y1) := by
  unfold OnWeier at *
  have h2ly : 2 * lam * y1 = x2 ^ 2 + x1 * x2 + x1 ^ 2 + a - lam ^ 2 * (x2 - x1) := by
    linear_combination hsum + lam * hlam
  linear_combination h1 - (x1 - (lam ^ 2 - x1 - x2)) * h2ly

theorem add_onWeier {K : Type*} [Field K] {a b x1 y1 x2 y2 : K}
    (hx : x1 ≠ x2) (h1 : OnWeier a b x1 y1) (h2 : OnWeier a b x2 y2) :
    OnWeier a b (addX x1 y1 x2 y2) (addY x1 y1 x2 y2) := by
  set lam := chordSlope x1 y1 x2 y2
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hlam : lam * (x2 - x1) = y2 - y1 := by
    dsimp [lam, chordSlope]
    field_simp [hdx]
  have hdiff : (x2 - x1) * (lam * (y2 + y1)) = (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 + a) := by
    unfold OnWeier at h1 h2
    linear_combination (y2 + y1) * hlam + (h2 - h1)
  have hsum : lam * (y2 + y1) = x2 ^ 2 + x1 * x2 + x1 ^ 2 + a :=
    mul_left_cancel₀ hdx hdiff
  change OnWeier a b (lam ^ 2 - x1 - x2) (lam * (x1 - (lam ^ 2 - x1 - x2)) - y1)
  exact add_onWeier_ring h1 hsum hlam

/-! ## 4. Combined Target Theorem & Companion Algebraic Identities -/

/-- All three target properties packaged into a single theorem over an arbitrary `[Field K]`. -/
theorem chordAdd_main {K : Type*} [Field K] (a b x1 y1 x2 y2 : K) (hx : x1 ≠ x2) :
    (addX x1 y1 x2 y2 = addX x2 y2 x1 y1 ∧
     addY x1 y1 x2 y2 = addY x2 y2 x1 y1) ∧
    (addX x1 (-y1) x2 (-y2) = addX x1 y1 x2 y2 ∧
     addY x1 (-y1) x2 (-y2) = -addY x1 y1 x2 y2) ∧
    (OnWeier a b x1 y1 → OnWeier a b x2 y2 →
      OnWeier a b (addX x1 y1 x2 y2) (addY x1 y1 x2 y2)) :=
  ⟨add_comm x1 y1 x2 y2 hx,
   add_neg_equiv x1 y1 x2 y2 hx,
   fun h1 h2 => add_onWeier hx h1 h2⟩

/-- Secant collinearity: `(addX, -addY)` lies on the chord through `(x1, y1)` and `(x2, y2)`. -/
theorem add_secant_collinear {K : Type*} [Field K] (x1 y1 x2 y2 : K) (hx : x1 ≠ x2) :
    (-addY x1 y1 x2 y2) - y1 = chordSlope x1 y1 x2 y2 * (addX x1 y1 x2 y2 - x1) ∧
    (-addY x1 y1 x2 y2) - y2 = chordSlope x1 y1 x2 y2 * (addX x1 y1 x2 y2 - x2) := by
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hlam : chordSlope x1 y1 x2 y2 * (x2 - x1) = y2 - y1 := by
    unfold chordSlope
    field_simp [hdx]
  constructor
  · unfold addY
    ring
  · unfold addY
    linear_combination hlam

/-- Chord-inverse cancellation: `(P + Q) + (-Q) = P` whenever `x(P + Q) ≠ x(Q)`. -/
theorem add_inv_cancel {K : Type*} [Field K] (x1 y1 x2 y2 : K)
    (hx : x1 ≠ x2) (hx3 : addX x1 y1 x2 y2 ≠ x2) :
    addX (addX x1 y1 x2 y2) (addY x1 y1 x2 y2) x2 (-y2) = x1 ∧
    addY (addX x1 y1 x2 y2) (addY x1 y1 x2 y2) x2 (-y2) = y1 := by
  set lam := chordSlope x1 y1 x2 y2
  set x3 := addX x1 y1 x2 y2
  set y3 := addY x1 y1 x2 y2
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hdx3 : x2 - x3 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx3)
  have hlam : lam * (x2 - x1) = y2 - y1 := by
    dsimp [lam, chordSlope]
    field_simp [hdx]
  have hy3 : y3 = lam * (x1 - x3) - y1 := rfl
  have hsl2 : chordSlope x3 y3 x2 (-y2) = -lam := by
    unfold chordSlope
    rw [div_eq_iff hdx3]
    linear_combination -hy3 + hlam
  have hx_back : addX x3 y3 x2 (-y2) = x1 := by
    unfold addX
    rw [hsl2]
    change (-lam) ^ 2 - (lam ^ 2 - x1 - x2) - x2 = x1
    ring
  have hy_back : addY x3 y3 x2 (-y2) = y1 := by
    unfold addY
    rw [hsl2, hx_back, hy3]
    ring
  exact ⟨hx_back, hy_back⟩

/-- Weighted-scaling equivariance under `(x, y) ↦ (u^2 x, u^3 y)` for `u ≠ 0`. -/
theorem add_scale_equiv {K : Type*} [Field K] (u x1 y1 x2 y2 : K) (hu : u ≠ 0) :
    chordSlope (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2) =
      u * chordSlope x1 y1 x2 y2 ∧
    addX (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2) =
      u ^ 2 * addX x1 y1 x2 y2 ∧
    addY (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2) =
      u ^ 3 * addY x1 y1 x2 y2 := by
  have hsl : chordSlope (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2) =
      u * chordSlope x1 y1 x2 y2 := by
    unfold chordSlope
    have hnum : u ^ 3 * y2 - u ^ 3 * y1 = u ^ 2 * (u * (y2 - y1)) := by ring
    have hden : u ^ 2 * x2 - u ^ 2 * x1 = u ^ 2 * (x2 - x1) := by ring
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    rw [hnum, hden, mul_div_mul_left _ _ hu2, mul_div_assoc]
  have hx : addX (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2) =
      u ^ 2 * addX x1 y1 x2 y2 := by
    unfold addX
    rw [hsl]
    ring
  have hy : addY (u ^ 2 * x1) (u ^ 3 * y1) (u ^ 2 * x2) (u ^ 3 * y2) =
      u ^ 3 * addY x1 y1 x2 y2 := by
    unfold addY
    rw [hsl, hx]
    ring
  exact ⟨hsl, hx, hy⟩

end ECDLP.ChordAdd

import Mathlib.Tactic


namespace ECDLP.TotalPsi

variable {K : Type} [Field K]

/-- Affine point on the short Weierstrass curve `y^2 = x^3 + a*x + b`. -/
def OnSW (a b x y : K) : Prop := y ^ 2 = x ^ 3 + a * x + b

/-- Points of the short Weierstrass curve including the point at infinity. -/
inductive Point (a b : K) : Type where
| infinity : Point a b
| affine (x y : K) (h : OnSW a b x y) : Point a b

/-- The scaling map `psi_u(x,y) = (u^2*x, u^3*y)`. -/
def psiCoord (u x y : K) : K × K := (u ^ 2 * x, u ^ 3 * y)

/-- x-coordinate of chord/tangent addition with slope `lam`. -/
def addX (x₁ x₂ lam : K) : K := lam ^ 2 - x₁ - x₂

/-- y-coordinate of chord/tangent addition with slope `lam`. -/
def addY (x₁ y₁ x₂ lam : K) : K := lam * (x₁ - addX x₁ x₂ lam) - y₁

theorem psiCoord_sound {a b u x y : K} (h : OnSW a b x y) :
    OnSW (u ^ 4 * a) (u ^ 6 * b) (psiCoord u x y).1 (psiCoord u x y).2 := by
  unfold OnSW psiCoord at *
  simp only
  have h' : (u ^ 3 * y) ^ 2 = u ^ 6 * (x ^ 3 + a * x + b) := by
    rw [← h]; ring
  rw [h']; ring

/-- Chord sum of two affine curved points with distinct x-coordinates is on the curve. -/
theorem chord_onSW {a b x₁ y₁ x₂ y₂ : K}
    (h₁ : OnSW a b x₁ y₁) (h₂ : OnSW a b x₂ y₂) (hx : x₁ ≠ x₂) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    OnSW a b (addX x₁ x₂ lam) (addY x₁ y₁ x₂ lam) := by
  unfold OnSW at *
  simp only [addX, addY]
  have hd : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [hd]
  linear_combination
    (x₂ - x₁) ^ 3 *
      (-a * x₂ - b + x₁ ^ 3 - 3 * x₁ * x₂ ^ 2 + x₂ ^ 3 - y₁ ^ 2 + 2 * y₁ * y₂) * h₁
    - (x₂ - x₁) ^ 3 *
      (-a * x₁ - b + x₁ ^ 3 - 3 * x₁ ^ 2 * x₂ + x₂ ^ 3 + 2 * y₁ * y₂ - y₂ ^ 2) * h₂

/-- Tangent doubling of an affine curved point is on the curve. -/
theorem tangent_onSW {a b x₁ y₁ x₂ y₂ : K} (h2 : (2 : K) ≠ 0)
    (h₁ : OnSW a b x₁ y₁) (h₂ : OnSW a b x₂ y₂)
    (hx : x₁ = x₂) (hs : y₁ + y₂ ≠ 0) :
    let lam := (3 * x₁ ^ 2 + a) / (2 * y₁)
    OnSW a b (addX x₁ x₂ lam) (addY x₁ y₁ x₂ lam) := by
  subst x₂
  have hy₂ : y₂ = y₁ := by
    have hsq : y₂ ^ 2 = y₁ ^ 2 := by rw [h₂, h₁]
    have hfac : (y₂ - y₁) * (y₂ + y₁) = 0 := by
      have hsub : y₂ ^ 2 - y₁ ^ 2 = 0 := sub_eq_zero.mpr hsq
      linear_combination hsub
    rcases mul_eq_zero.mp hfac with hd | hp
    · exact sub_eq_zero.mp hd
    · exfalso
      apply hs
      rw [add_comm]
      exact hp
  subst y₂
  have hy : y₁ ≠ 0 := by
    intro h0
    apply hs
    rw [h0]; ring
  unfold OnSW at *
  simp only [addX, addY]
  field_simp [hy, h2]
  linear_combination 64 * y₁ ^ 6 * h₁

/-- Negation of a point: infinity is fixed and `(x,y)` maps to `(x,-y)`. -/
def neg {a b : K} : Point a b → Point a b
| Point.infinity => Point.infinity
| Point.affine x y h => Point.affine x (-y) (by
    unfold OnSW at *
    rw [neg_sq]
    exact h)

open Classical in
/-- Total chord/tangent group-law addition, with explicit infinity, vertical and
tangent branches.  The hypothesis `h2 : (2 : K) ≠ 0` is needed to clear the
tangent slope denominator. -/
noncomputable def add {a b : K} (h2 : (2 : K) ≠ 0) : Point a b → Point a b → Point a b
| Point.infinity, Q => Q
| P, Point.infinity => P
| Point.affine x₁ y₁ h₁, Point.affine x₂ y₂ h₂p =>
    if hx : x₁ = x₂ then
      if hs : y₁ + y₂ = 0 then
        Point.infinity
      else
        let lam := (3 * x₁ ^ 2 + a) / (2 * y₁)
        Point.affine (addX x₁ x₂ lam) (addY x₁ y₁ x₂ lam)
          (tangent_onSW h2 h₁ h₂p hx hs)
    else
      let lam := (y₂ - y₁) / (x₂ - x₁)
      Point.affine (addX x₁ x₂ lam) (addY x₁ y₁ x₂ lam)
        (chord_onSW h₁ h₂p hx)

/-- Extension of `psi_u` to the point at infinity. -/
def psiPoint (u : K) {a b : K} : Point a b → Point (u ^ 4 * a) (u ^ 6 * b)
| Point.infinity => Point.infinity
| Point.affine x y h => Point.affine (u ^ 2 * x) (u ^ 3 * y) (psiCoord_sound h)

theorem psiPoint_inf (u : K) {a b : K} :
    psiPoint u (Point.infinity (a := a) (b := b)) =
      Point.infinity (a := u ^ 4 * a) (b := u ^ 6 * b) := rfl

theorem affine_eq {a b : K} {x y x' y' : K}
    {h : OnSW a b x y} {h' : OnSW a b x' y'}
    (hx : x = x') (hy : y = y') :
    Point.affine x y h = Point.affine x' y' h' := by
  subst hx
  subst hy
  rfl

theorem psiPoint_neg (u : K) {a b : K} (P : Point a b) :
    psiPoint u (neg P) = neg (psiPoint u P) := by
  cases P with
  | infinity => rfl
  | affine x y h =>
      exact affine_eq rfl (by ring)

/-- Affine chord-coordinate scaling under `psi_u`. -/
theorem psi_chord_coords {u x₁ y₁ x₂ y₂ : K} (hu : u ≠ 0) (hx : x₁ ≠ x₂) :
    let lam := (y₂ - y₁) / (x₂ - x₁)
    let lam' := ((u ^ 3 * y₂) - (u ^ 3 * y₁)) / ((u ^ 2 * x₂) - (u ^ 2 * x₁))
    lam' = u * lam ∧
      addX (u ^ 2 * x₁) (u ^ 2 * x₂) lam' = u ^ 2 * addX x₁ x₂ lam ∧
      addY (u ^ 2 * x₁) (u ^ 3 * y₁) (u ^ 2 * x₂) lam' =
        u ^ 3 * addY x₁ y₁ x₂ lam := by
  simp only [addX, addY]
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hlam : (u ^ 3 * y₂ - u ^ 3 * y₁) / (u ^ 2 * x₂ - u ^ 2 * x₁) =
      u * ((y₂ - y₁) / (x₂ - x₁)) := by
    field_simp
  refine ⟨hlam, ?_, ?_⟩ <;> rw [hlam] <;> ring

/-- Affine tangent-coordinate scaling under `psi_u`. -/
theorem psi_tangent_coords {a u x y : K} (hu : u ≠ 0) (hy : y ≠ 0)
    (h2 : (2 : K) ≠ 0) :
    let lam := (3 * x ^ 2 + a) / (2 * y)
    let lam' := (3 * (u ^ 2 * x) ^ 2 + u ^ 4 * a) / (2 * (u ^ 3 * y))
    lam' = u * lam ∧
      addX (u ^ 2 * x) (u ^ 2 * x) lam' = u ^ 2 * addX x x lam ∧
      addY (u ^ 2 * x) (u ^ 3 * y) (u ^ 2 * x) lam' =
        u ^ 3 * addY x y x lam := by
  simp only [addX, addY]
  have hlam : (3 * (u ^ 2 * x) ^ 2 + u ^ 4 * a) / (2 * (u ^ 3 * y)) =
      u * ((3 * x ^ 2 + a) / (2 * y)) := by
    field_simp [hy, h2]
  refine ⟨hlam, ?_, ?_⟩ <;> rw [hlam] <;> ring

/-- Total group-law equivariance of `psi_u`, including the point at infinity. -/
theorem psiPoint_add {a b u : K} (hu : u ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∀ P Q : Point a b,
      psiPoint u (add h2 P Q) = add h2 (psiPoint u P) (psiPoint u Q) := by
  intro P Q
  cases P with
  | infinity =>
      cases Q <;> rfl
  | affine x₁ y₁ h₁ =>
      cases Q with
      | infinity => rfl
      | affine x₂ y₂ h₂p =>
          by_cases hx : x₁ = x₂
          · subst x₂
            by_cases hs : y₁ + y₂ = 0
            · have hs' : u ^ 3 * y₁ + u ^ 3 * y₂ = 0 := by
                rw [← mul_add, hs, mul_zero]
              simp [add, psiPoint, hs, hs']
            · have hy₂ : y₂ = y₁ := by
                have hsq : y₂ ^ 2 = y₁ ^ 2 := by rw [h₂p, h₁]
                have hfac : (y₂ - y₁) * (y₂ + y₁) = 0 := by
                  have hsub : y₂ ^ 2 - y₁ ^ 2 = 0 := sub_eq_zero.mpr hsq
                  linear_combination hsub
                rcases mul_eq_zero.mp hfac with hd | hp
                · exact sub_eq_zero.mp hd
                · exfalso
                  apply hs
                  rw [add_comm]
                  exact hp
              subst y₂
              have hy₁ : y₁ ≠ 0 := by
                intro h0
                apply hs
                rw [h0]; ring
              have hs' : u ^ 3 * y₁ + u ^ 3 * y₁ ≠ 0 := by
                intro hzero
                have hmul : u ^ 3 * (y₁ + y₁) = 0 := by
                  rw [mul_add]
                  exact hzero
                exact hs ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hu))
              rcases psi_tangent_coords (a := a) (u := u) (x := x₁) (y := y₁)
                hu hy₁ h2 with ⟨hlam, hxeq, hyeq⟩
              simp [add, psiPoint, hs, hs', hxeq.symm, hyeq.symm]
          · have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
            have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := by
              intro heq
              exact hx (mul_left_cancel₀ hu2 heq)
            rcases psi_chord_coords (u := u) (x₁ := x₁) (y₁ := y₁)
              (x₂ := x₂) (y₂ := y₂) hu hx with ⟨hlam, hxeq, hyeq⟩
            simp [add, psiPoint, hx, hx', hxeq.symm, hyeq.symm]


/-- The total law also sends a point and its negation to infinity. -/
theorem add_neg_self {a b : K} (h2 : (2 : K) ≠ 0) (P : Point a b) :
    add h2 P (neg P) = Point.infinity := by
  cases P with
  | infinity => rfl
  | affine x y h =>
      simp [add, neg]

/-- The same equivariance stated with both requested characteristic hypotheses
`(2:K) != 0` and `(3:K) != 0`. -/
theorem psiPoint_add_total {a b u : K} (hu : u ≠ 0) (h2 : (2 : K) ≠ 0)
    (_h3 : (3 : K) ≠ 0) :
    ∀ P Q : Point a b,
      psiPoint u (add h2 P Q) = add h2 (psiPoint u P) (psiPoint u Q) :=
  psiPoint_add hu h2

end ECDLP.TotalPsi

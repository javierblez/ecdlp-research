import Mathlib

namespace R974

/-- Point `(x, y)` on the j = 0 curve `y^2 = x^3 + b`. -/
def OnJ0 {K : Type*} [Field K] (b x y : K) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- x-coordinate of the tangent-line double of `(x, y)` on `y^2 = x^3 + b`
    (slope `3x^2 / (2y)`). -/
def dblX0 {K : Type*} [Field K] (x y : K) : K :=
  (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x

/-- The order-3 endomorphism `phi(x, y) = (beta * x, y)` at the x-coordinate. -/
def phiX {K : Type*} [Field K] (beta x : K) : K :=
  beta * x

section BetaFacts
variable {K : Type*} [Field K] {beta : K}

/-- A primitive cube root of unity cubes to 1. -/
theorem beta_cube (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  have h : (beta - 1) * (beta ^ 2 + beta + 1) = beta ^ 3 - 1 := by ring
  rw [hbeta, mul_zero] at h
  linear_combination -h

/-- A primitive cube root of unity is nonzero. -/
theorem beta_ne_zero (hbeta : beta ^ 2 + beta + 1 = 0) : beta ≠ 0 := by
  intro h
  rw [h] at hbeta
  norm_num at hbeta

/-- `beta^2 ≠ 1` for a primitive cube root of unity. -/
theorem beta_sq_ne_one (hbeta : beta ^ 2 + beta + 1 = 0) (h1 : beta ≠ 1) :
    beta ^ 2 ≠ 1 := by
  intro h
  have h2 : beta + 2 = 0 := by linear_combination hbeta - h
  have h3 : beta ^ 2 = 4 := by
    have : beta = -2 := by linear_combination h2
    rw [this]; ring
  rw [h3] at h
  -- h : (4 : K) = 1, so (3 : K) = 0; then beta = -2 = 1, contradiction.
  have h3k : (3 : K) = 0 := by linear_combination h
  apply h1
  have : beta = -2 := by linear_combination h2
  rw [this]
  linear_combination -h3k

/-- `beta^2 ≠ beta` for a primitive cube root of unity. -/
theorem beta_sq_ne_beta (hbeta : beta ^ 2 + beta + 1 = 0) (h1 : beta ≠ 1) :
    beta ^ 2 ≠ beta := by
  intro h
  have hb0 : beta ≠ 0 := beta_ne_zero hbeta
  have : beta = 1 := by
    have h' : beta * beta = beta * 1 := by
      rw [mul_one]; linear_combination h
    exact mul_left_cancel₀ hb0 h'
  exact h1 this

end BetaFacts

section ThreeTorsionCriterion
variable {K : Type*} [Field K]

/-- Affine 3-torsion criterion on `y^2 = x^3 + b`: for `y ≠ 0` (so the point
    is not 2-torsion and doubling is given by the tangent formula),
    `x(2P) = x(P)` — i.e. `2P = -P`, so `P` has order 3 — iff
    `x = 0` or `x^3 = -4b`. Characteristic 2 and 3 are excluded. -/
theorem three_torsion_iff {b x y : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hy : y ≠ 0) (hon : OnJ0 b x y) :
    dblX0 x y = x ↔ x = 0 ∨ x ^ 3 = -4 * b := by
  have h4y : (4 : K) * y ^ 2 ≠ 0 := by
    apply mul_ne_zero _ (pow_ne_zero 2 hy)
    intro h4
    have : (2 : K) * 2 = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h | h <;> exact h2 h
  have hsq : (3 * x ^ 2 / (2 * y)) ^ 2 * (4 * y ^ 2) = 9 * x ^ 4 := by
    field_simp
    ring
  have key : (dblX0 x y - x) * (4 * y ^ 2) = -3 * x * (x ^ 3 + 4 * b) := by
    unfold OnJ0 at hon
    have step1 : (dblX0 x y - x) * (4 * y ^ 2) = 9 * x ^ 4 - 12 * x * y ^ 2 := by
      unfold dblX0
      linear_combination hsq
    rw [step1]
    linear_combination -12 * x * hon
  constructor
  · intro h
    have h0 : -3 * x * (x ^ 3 + 4 * b) = 0 := by
      rw [← key, h, sub_self, zero_mul]
    rcases mul_eq_zero.mp h0 with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exfalso; apply h3; linear_combination -h''
      · exact Or.inl h''
    · right
      linear_combination h'
  · intro h
    have h0 : -3 * x * (x ^ 3 + 4 * b) = 0 := by
      rcases h with hx | hx
      · rw [hx]; ring
      · have : x ^ 3 + 4 * b = 0 := by linear_combination hx
        rw [this]; ring
    have : (dblX0 x y - x) * (4 * y ^ 2) = 0 := by rw [key, h0]
    rcases mul_eq_zero.mp this with h' | h'
    · exact eq_of_sub_eq_zero h'
    · exact absurd h' h4y

end ThreeTorsionCriterion

section PhiOrbits
variable {K : Type*} [Field K] {beta b : K}

/-- `phi` preserves the j = 0 curve. -/
theorem phi_preserves (hbeta : beta ^ 2 + beta + 1 = 0) {x y : K}
    (hon : OnJ0 b x y) : OnJ0 b (phiX beta x) y := by
  unfold OnJ0 phiX at *
  have hc : beta ^ 3 = 1 := beta_cube hbeta
  calc y ^ 2 = x ^ 3 + b := hon
    _ = (beta * x) ^ 3 + b := by
        have : (beta * x) ^ 3 = x ^ 3 := by
          rw [mul_pow, hc, one_mul]
        rw [this]

/-- `phi^3` is the identity on x-coordinates. -/
theorem phi_cube_id (hbeta : beta ^ 2 + beta + 1 = 0) (x : K) :
    phiX beta (phiX beta (phiX beta x)) = x := by
  unfold phiX
  have hc : beta ^ 3 = 1 := beta_cube hbeta
  calc beta * (beta * (beta * x)) = beta ^ 3 * x := by ring
    _ = x := by rw [hc, one_mul]

/-- `phi` fixes the x-coordinate iff `x = 0`. -/
theorem phi_fixed_iff (h1 : beta ≠ 1) (x : K) :
    phiX beta x = x ↔ x = 0 := by
  unfold phiX
  constructor
  · intro h
    have : (beta - 1) * x = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exfalso; exact h1 (eq_of_sub_eq_zero h')
    · exact h'
  · intro h; rw [h, mul_zero]

/-- If `x^3 = -4b` with `b ≠ 0`, the three phi-images of `x` are pairwise
    distinct and each is again a root of `X^3 = -4b`. -/
theorem orbit_three_distinct (hbeta : beta ^ 2 + beta + 1 = 0)
    (h1 : beta ≠ 1) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) {x : K}
    (hx : x ^ 3 = -4 * b) :
    x ≠ 0 ∧ x ≠ beta * x ∧ x ≠ beta ^ 2 * x ∧ beta * x ≠ beta ^ 2 * x ∧
    (beta * x) ^ 3 = -4 * b ∧ (beta ^ 2 * x) ^ 3 = -4 * b := by
  have h4 : (4 : K) ≠ 0 := by
    intro h
    have h' : (2 : K) * 2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with hh | hh <;> exact h2 hh
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hx
    have h' : (4 : K) * b = 0 := by linear_combination hx
    rcases mul_eq_zero.mp h' with hh | hh
    · exact h4 hh
    · exact hb hh
  have hb0 : beta ≠ 0 := beta_ne_zero hbeta
  refine ⟨hx0, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have : (1 - beta) * x = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h1 (by linear_combination -h')
    · exact hx0 h'
  · intro h
    have : (1 - beta ^ 2) * x = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact beta_sq_ne_one hbeta h1 (by linear_combination -h')
    · exact hx0 h'
  · intro h
    have h' : beta * x = beta * (beta * x) := by
      linear_combination h
    have h'' : x = beta * x := mul_left_cancel₀ hb0 h'
    have : (1 - beta) * x = 0 := by linear_combination h''
    rcases mul_eq_zero.mp this with hh | hh
    · exact h1 (by linear_combination -hh)
    · exact hx0 hh
  · rw [mul_pow, beta_cube hbeta, one_mul]; exact hx
  · have : (beta ^ 2 * x) ^ 3 = (beta ^ 3) ^ 2 * x ^ 3 := by ring
    rw [this, beta_cube hbeta]; simp [hx]

/-- Every root of `X^3 = -4b` lies in the phi-orbit of any given root `x`:
    the root set is exactly `{x, beta*x, beta^2*x}`. -/
theorem root_mem_orbit (hbeta : beta ^ 2 + beta + 1 = 0)
    {x x' : K} (hx : x ^ 3 = -4 * b) (hx' : x' ^ 3 = -4 * b) (hx0 : x ≠ 0) :
    x' = x ∨ x' = beta * x ∨ x' = beta ^ 2 * x := by
  set t := x' / x with ht
  have ht3 : t ^ 3 = 1 := by
    rw [ht, div_pow, hx', hx]
    exact div_self (by
      intro h
      rw [← hx] at h
      exact pow_ne_zero 3 hx0 h)
  have hfact : (t - 1) * (t - beta) * (t - beta ^ 2) = 0 := by
    have h1 : t ^ 2 + t + 1 = (t - beta) * (t - beta ^ 2) := by
      have hc : beta ^ 3 = 1 := beta_cube hbeta
      linear_combination t * hbeta - hc
    have h2 : (t - 1) * (t ^ 2 + t + 1) = 0 := by
      have : (t - 1) * (t ^ 2 + t + 1) = t ^ 3 - 1 := by ring
      rw [this, ht3, sub_self]
    rw [h1] at h2
    linear_combination h2
  rcases mul_eq_zero.mp hfact with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · left
      have : t = 1 := eq_of_sub_eq_zero h'
      rw [ht] at this
      exact (div_eq_one_iff_eq hx0).mp this
    · right; left
      have : t = beta := eq_of_sub_eq_zero h'
      rw [ht] at this
      field_simp at this
      linear_combination this
  · right; right
    have : t = beta ^ 2 := eq_of_sub_eq_zero h
    rw [ht] at this
    field_simp at this
    linear_combination this

/-- **Phi-orbit partition of the affine 3-torsion** on `y^2 = x^3 + b`
    (`b ≠ 0`, char ≠ 2, 3, `beta` a primitive cube root of unity):
    an affine point `P = (x, y)`, `y ≠ 0`, with `x(2P) = x(P)` (order 3)
    is either

    * phi-fixed, with `x = 0` (the two points `(0, ±sqrt b)` when rational), or
    * in a phi-orbit of size exactly 3: `x^3 = -4b`, the three distinct
      x-coordinates `x, beta*x, beta^2*x` are all the roots of `X^3 = -4b`,
      phi cycles them, and the y-coordinate is unchanged throughout, so the
      orbit never mixes the `y` and `-y` sheets. -/
theorem phi_orbit_partition (hbeta : beta ^ 2 + beta + 1 = 0)
    (h1 : beta ≠ 1) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hb : b ≠ 0)
    {x y : K} (hy : y ≠ 0) (hon : OnJ0 b x y) (h3tors : dblX0 x y = x) :
    (x = 0 ∧ phiX beta x = x) ∨
    (x ^ 3 = -4 * b ∧ x ≠ 0 ∧ x ≠ beta * x ∧ x ≠ beta ^ 2 * x ∧
     beta * x ≠ beta ^ 2 * x ∧
     (∀ x' : K, x' ^ 3 = -4 * b → x' = x ∨ x' = beta * x ∨ x' = beta ^ 2 * x) ∧
     OnJ0 b (phiX beta x) y ∧ OnJ0 b (phiX beta (phiX beta x)) y) := by
  have hcrit := (three_torsion_iff h2 h3 hy hon).mp h3tors
  rcases hcrit with hx | hx
  · left
    exact ⟨hx, (phi_fixed_iff h1 x).mpr hx⟩
  · right
    have horb := orbit_three_distinct hbeta h1 h2 hb hx
    refine ⟨hx, horb.1, horb.2.1, horb.2.2.1, horb.2.2.2.1, ?_, ?_, ?_⟩
    · intro x' hx'
      exact root_mem_orbit hbeta hx hx' horb.1
    · exact phi_preserves hbeta hon
    · exact phi_preserves hbeta (phi_preserves hbeta hon)

end PhiOrbits

end R974


import Mathlib

namespace ECDLP.BetaOrbit

/-- The x-coordinate set of `E_b : y^2 = x^3 + b`: those `x` for which
`x^3 + b` is a square (the value `0` is included, as `0 = 0^2`). -/
def XSet {K : Type*} [Field K] (b : K) : Set K :=
  {x | IsSquare (x ^ 3 + b)}

/-- `beta^2 + beta + 1 = 0` implies `beta^3 = 1`. -/
lemma beta_cube {K : Type*} [Field K] (beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  have h : (beta - 1) * (beta ^ 2 + beta + 1) = beta ^ 3 - 1 := by ring
  have h' : beta ^ 3 - 1 = 0 := by
    rw [← h, hbeta, mul_zero]
  exact sub_eq_zero.mp h'

/-- `beta^2 + beta + 1 = 0` implies `beta ≠ 0`. -/
lemma beta_ne_zero {K : Type*} [Field K] (beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ≠ 0 := by
  intro h0
  rw [h0] at hbeta
  simp at hbeta

/-- `beta^2 + beta + 1 = 0` and `beta ≠ 1` imply `beta^2 ≠ 1`:
otherwise `beta = beta^3 = 1`. -/
lemma beta_sq_ne_one {K : Type*} [Field K] (beta : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) (h1 : beta ≠ 1) : beta ^ 2 ≠ 1 := by
  intro h2
  apply h1
  have hc := beta_cube beta hbeta
  have : beta ^ 3 = beta := by
    calc beta ^ 3 = beta ^ 2 * beta := by ring
      _ = 1 * beta := by rw [h2]
      _ = beta := one_mul beta
  rw [hc] at this
  exact this.symm

/-- `x^3` is unchanged by multiplication by `beta`. -/
lemma cube_beta_mul {K : Type*} [Field K] (beta x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) : (beta * x) ^ 3 = x ^ 3 := by
  rw [mul_pow, beta_cube beta hbeta, one_mul]

/-- `x^3` is unchanged by multiplication by `beta^2`. -/
lemma cube_beta_sq_mul {K : Type*} [Field K] (beta x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) : (beta ^ 2 * x) ^ 3 = x ^ 3 := by
  have h : (beta ^ 2) ^ 3 = 1 := by
    have hc := beta_cube beta hbeta
    calc (beta ^ 2) ^ 3 = (beta ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hc]; norm_num
  rw [mul_pow, h, one_mul]

/-- Beta-invariance of the x-coordinate set, in both directions:
`x ∈ XSet b ↔ beta * x ∈ XSet b`. -/
theorem mem_XSet_beta_mul {K : Type*} [Field K] (b beta x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    beta * x ∈ XSet b ↔ x ∈ XSet b := by
  unfold XSet
  simp only [Set.mem_ofPred_eq]
  rw [cube_beta_mul beta x hbeta]

/-- Beta-squared invariance of the x-coordinate set. -/
theorem mem_XSet_beta_sq_mul {K : Type*} [Field K] (b beta x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    beta ^ 2 * x ∈ XSet b ↔ x ∈ XSet b := by
  unfold XSet
  simp only [Set.mem_ofPred_eq]
  rw [cube_beta_sq_mul beta x hbeta]

/-- The beta-orbit of `x`, as a finset `{x, beta * x, beta^2 * x}`. -/
noncomputable def orbit {K : Type*} [Field K] (beta x : K) : Finset K := by
  classical
  exact {x, beta * x, beta ^ 2 * x}

/-- `x^3` is constant on the whole beta-orbit: every orbit element
has the same cube as `x`. -/
theorem cube_const_on_orbit {K : Type*} [Field K] (beta x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    ∀ y ∈ orbit beta x, y ^ 3 = x ^ 3 := by
  intro y hy
  unfold orbit at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · rfl
  · exact cube_beta_mul beta x hbeta
  · exact cube_beta_sq_mul beta x hbeta

/-- For `x ≠ 0` the three orbit elements are pairwise distinct,
so the beta-orbit has size exactly `3`. -/
theorem orbit_card_three_of_ne_zero {K : Type*} [Field K] (beta x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) (h1 : beta ≠ 1) (hx : x ≠ 0) :
    (orbit beta x).card = 3 := by
  have hb0 : beta ≠ 0 := beta_ne_zero beta hbeta
  have hne1 : x ≠ beta * x := by
    intro h
    have hfact : (beta - 1) * x = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hfact with h' | h'
    · exact h1 (sub_eq_zero.mp h')
    · exact hx h'
  have hne2 : x ≠ beta ^ 2 * x := by
    intro h
    have hfact : (beta ^ 2 - 1) * x = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hfact with h' | h'
    · exact beta_sq_ne_one beta hbeta h1 (sub_eq_zero.mp h')
    · exact hx h'
  have hne3 : beta * x ≠ beta ^ 2 * x := by
    intro h
    have hfact : beta * x = beta * (beta * x) := by
      linear_combination h
    have hbx : x = beta * x := mul_left_cancel₀ hb0 hfact
    exact hne1 hbx
  classical
  unfold orbit
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [hne3]
  · simp [hne1, hne2]

/-- Every beta-orbit has size `1` or `3`. -/
theorem orbit_card_one_or_three {K : Type*} [Field K] (beta x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) (h1 : beta ≠ 1) :
    (orbit beta x).card = 1 ∨ (orbit beta x).card = 3 := by
  by_cases hx : x = 0
  · left
    unfold orbit
    rw [hx]
    simp
  · exact Or.inr (orbit_card_three_of_ne_zero beta x hbeta h1 hx)

/-- The only size-1 beta-orbit is `{0}`: the orbit has card `1`
if and only if `x = 0`. -/
theorem orbit_card_one_iff {K : Type*} [Field K] (beta x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) (h1 : beta ≠ 1) :
    (orbit beta x).card = 1 ↔ x = 0 := by
  constructor
  · intro hcard
    by_contra hx
    have h3 := orbit_card_three_of_ne_zero beta x hbeta h1 hx
    omega
  · intro hx
    unfold orbit
    rw [hx]
    simp

/-- Bundled statement: for `x ∈ XSet b`, the whole beta-orbit lies in
`XSet b`, `x^3` is constant on it, its size is `1` or `3`, and size
`1` occurs only for `x = 0`. -/
theorem beta_orbit_collapse {K : Type*} [Field K] (b beta x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) (h1 : beta ≠ 1)
    (hx : x ∈ XSet b) :
    (∀ y ∈ orbit beta x, y ∈ XSet b) ∧
    (∀ y ∈ orbit beta x, y ^ 3 = x ^ 3) ∧
    ((orbit beta x).card = 1 ∨ (orbit beta x).card = 3) ∧
    ((orbit beta x).card = 1 → x = 0) := by
  refine ⟨?_, cube_const_on_orbit beta x hbeta,
    orbit_card_one_or_three beta x hbeta h1,
    fun h => (orbit_card_one_iff beta x hbeta h1).mp h⟩
  intro y hy
  unfold orbit at hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact hx
  · exact (mem_XSet_beta_mul b beta x hbeta).mpr hx
  · exact (mem_XSet_beta_sq_mul b beta x hbeta).mpr hx

end ECDLP.BetaOrbit

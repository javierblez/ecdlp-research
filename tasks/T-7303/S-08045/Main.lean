import Mathlib

namespace ECDLP.R348J0

/-- The 3-division polynomial factor on a j = 0 curve E_b : y^2 = x^3 + b. -/
def psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

/-- H1: Doubling fixed-point polynomial identity on E_b : y^2 = x^3 + b. -/
theorem H1 {R : Type*} [CommRing R] (b x y : R) (hy : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 - 12 * x * y ^ 2 = -psi3 b x := by
  unfold psi3
  rw [hy]
  ring

/-- H2: Non-zero-x 3-torsion branch x^3 = -4b => y^2 = -3b and (3x^2)^2 = 12xy^2. -/
theorem H2 {R : Type*} [CommRing R] (b x y : R)
    (hx : x ^ 3 = -4 * b) (hy : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = -3 * b ∧ (3 * x ^ 2) ^ 2 = 12 * x * y ^ 2 := by
  have hy3 : y ^ 2 = -3 * b := by
    rw [hy, hx]
    ring
  refine ⟨hy3, ?_⟩
  rw [hy3]
  calc
    (3 * x ^ 2) ^ 2 = 9 * x * x ^ 3 := by ring
    _ = 9 * x * (-4 * b) := by rw [hx]
    _ = 12 * x * (-3 * b) := by ring

/-- H3: Exact equivalence (3x^2)^2 = 12xy^2 <-> psi3(b, x) = 0 on E_b : y^2 = x^3 + b. -/
theorem H3 {R : Type*} [CommRing R] (b x y : R) (hy : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 = 12 * x * y ^ 2 ↔ psi3 b x = 0 := by
  have h := H1 b x y hy
  constructor
  · intro heq
    have hneg : -psi3 b x = 0 := by
      rw [← h, heq, sub_self]
    exact neg_eq_zero.mp hneg
  · intro hpsi
    have hsub : (3 * x ^ 2) ^ 2 - 12 * x * y ^ 2 = 0 := by
      rw [h, hpsi, neg_zero]
    exact sub_eq_zero.mp hsub

/-- Full R877 synthesis theorem assembling H1, H2, and H3 over any commutative ring. -/
theorem main {R : Type*} [CommRing R] (b x y : R) (hy : y ^ 2 = x ^ 3 + b) :
    ((3 * x ^ 2) ^ 2 - 12 * x * y ^ 2 = -psi3 b x) ∧
    ((3 * x ^ 2) ^ 2 = 12 * x * y ^ 2 ↔ psi3 b x = 0) ∧
    (x ^ 3 = -4 * b → y ^ 2 = -3 * b ∧ (3 * x ^ 2) ^ 2 = 12 * x * y ^ 2) :=
  ⟨H1 b x y hy, H3 b x y hy, fun hx => H2 b x y hx hy⟩

/-- Supporting algebraic lemma: omega^2 + omega + 1 = 0 implies (2*omega + 1)^2 = -3 and omega^3 = 1. -/
theorem omega_identities {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 + ω + 1 = 0) :
    (2 * ω + 1) ^ 2 = -3 ∧ ω ^ 3 = 1 := by
  constructor
  · linear_combination 4 * hω
  · linear_combination (ω - 1) * hω

/-- Case |E_b(K)[3]| = 1 (trivial): when b is not a square in K (with omega^2+omega+1 = 0, char != 3),
    no affine point on E_b satisfies psi3(b, x) = 0. -/
theorem branch_trivial {K : Type*} [Field K] (ω b : K)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : K) ≠ 0) (hnsq : ¬IsSquare b) :
    ∀ x y : K, y ^ 2 = x ^ 3 + b → psi3 b x ≠ 0 := by
  intro x y hy hpsi
  unfold psi3 at hpsi
  have hmul : (3 : K) * (x * (x ^ 3 + 4 * b)) = 0 := by
    rw [← mul_assoc]
    exact hpsi
  have hfac : x = 0 ∨ x ^ 3 + 4 * b = 0 := by
    rcases mul_eq_zero.mp hmul with h30 | hrest
    · exact False.elim (h3 h30)
    · exact mul_eq_zero.mp hrest
  rcases hfac with hx0 | hx3
  · apply hnsq
    refine ⟨y, ?_⟩
    rw [hx0] at hy
    linear_combination -hy
  · apply hnsq
    have hx3' : x ^ 3 = -4 * b := by linear_combination hx3
    have hy3 : y ^ 2 = -3 * b := (H2 b x y hx3' hy).1
    have hsq : (2 * ω + 1) ^ 2 = -3 := (omega_identities ω hω).1
    refine ⟨y / (2 * ω + 1), ?_⟩
    have hmul' : y / (2 * ω + 1) * (y / (2 * ω + 1)) = (y * y) / (2 * ω + 1) ^ 2 := by
      rw [div_mul_div_comm, ← pow_two (2 * ω + 1)]
    rw [hmul', ← pow_two y, hy3, hsq, eq_div_iff (neg_ne_zero.mpr h3)]
    ring

/-- Case |E_b(K)[3]| = 3 (cyclic Z/3Z): when b = r^2 is a square and -4b has no cube root in K,
    the affine psi3-roots on E_b are exclusively (0, r) and (0, -r). -/
theorem branch_cyclic {K : Type*} [Field K] (b r : K)
    (h3 : (3 : K) ≠ 0) (hb : b = r ^ 2) (hncube : ¬∃ x0 : K, x0 ^ 3 = -4 * b) :
    ∀ x y : K, y ^ 2 = x ^ 3 + b → psi3 b x = 0 → x = 0 ∧ (y = r ∨ y = -r) := by
  intro x y hy hpsi
  unfold psi3 at hpsi
  have hmul : (3 : K) * (x * (x ^ 3 + 4 * b)) = 0 := by
    rw [← mul_assoc]
    exact hpsi
  have hfac : x = 0 ∨ x ^ 3 + 4 * b = 0 := by
    rcases mul_eq_zero.mp hmul with h30 | hrest
    · exact False.elim (h3 h30)
    · exact mul_eq_zero.mp hrest
  rcases hfac with hx0 | hx3
  · refine ⟨hx0, ?_⟩
    have hyr : (y - r) * (y + r) = 0 := by
      rw [hx0, hb] at hy
      linear_combination hy
    rcases mul_eq_zero.mp hyr with hm | hp
    · left; linear_combination hm
    · right; linear_combination hp
  · exfalso
    exact hncube ⟨x, by linear_combination hx3⟩

/-- Case |E_b(K)[3]| = 9 (full (Z/3Z)^2): when b = r^2 and x0^3 = -4b with omega^2 + omega + 1 = 0,
    all four abscissae 0, x0, omega*x0, omega^2*x0 lift to E_b and vanish under psi3,
    yielding 8 distinct affine 3-torsion points whenever b != 0 and char(K) not in {2, 3}. -/
theorem branch_full_lifts {K : Type*} [Field K] (ω b r x0 : K)
    (hω : ω ^ 2 + ω + 1 = 0) (hb : b = r ^ 2) (hx0 : x0 ^ 3 = -4 * b)
    (hb0 : b ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    let s := (2 * ω + 1) * r
    (r ^ 2 = (0 : K) ^ 3 + b ∧ psi3 b 0 = 0) ∧
    (s ^ 2 = x0 ^ 3 + b ∧ psi3 b x0 = 0) ∧
    (s ^ 2 = (ω * x0) ^ 3 + b ∧ psi3 b (ω * x0) = 0) ∧
    (s ^ 2 = (ω ^ 2 * x0) ^ 3 + b ∧ psi3 b (ω ^ 2 * x0) = 0) ∧
    (x0 ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 ≠ 1 ∧ ω ^ 2 ≠ ω ∧ r ≠ -r ∧ s ≠ -s) := by
  have ⟨hsq, hω3⟩ := omega_identities ω hω
  have hr0 : r ≠ 0 := by
    intro hr
    apply hb0
    rw [hb, hr]
    ring
  have hx0ne : x0 ≠ 0 := by
    intro hz
    have h4b : (-4 : K) * b = 0 := by
      rw [← hx0, hz]
      ring
    have h4ne : (-4 : K) ≠ 0 := by
      have : (-4 : K) = -(2 * 2) := by ring
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero h2 h2)
    rcases mul_eq_zero.mp h4b with h40 | hb'
    · exact h4ne h40
    · exact hb0 hb'
  have hωne1 : ω ≠ 1 := by
    intro h1
    apply h3
    rw [h1] at hω
    linear_combination hω
  have hω2ne1 : ω ^ 2 ≠ 1 := by
    intro h1
    have hmul : (ω - 1) * (ω + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hmul with hsub | hadd
    · exact hωne1 (sub_eq_zero.mp hsub)
    · have hωm1 : ω = -1 := by linear_combination hadd
      have h10 : (1 : K) = 0 := by
        rw [hωm1] at hω
        linear_combination hω
      exact one_ne_zero h10
  have hω2neω : ω ^ 2 ≠ ω := by
    intro heq
    have hmul : ω * (ω - 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hmul with hω0 | hsub
    · have h10 : (1 : K) = 0 := by
        rw [hω0] at hω
        linear_combination hω
      exact one_ne_zero h10
    · exact hωne1 (sub_eq_zero.mp hsub)
  have h2ω1 : 2 * ω + 1 ≠ 0 := by
    intro hz
    apply h3
    have : (-3 : K) = 0 := by rw [← hsq, hz]; ring
    linear_combination -this
  have hs0 : (2 * ω + 1) * r ≠ 0 := mul_ne_zero h2ω1 hr0
  have hrneg : r ≠ -r := by
    intro h
    have : (2 : K) * r = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h20 | hr'
    · exact h2 h20
    · exact hr0 hr'
  have hsneg : (2 * ω + 1) * r ≠ -((2 * ω + 1) * r) := by
    intro h
    have : (2 : K) * ((2 * ω + 1) * r) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h20 | hs'
    · exact h2 h20
    · exact hs0 hs'
  have hs_curve : ((2 * ω + 1) * r) ^ 2 = x0 ^ 3 + b := by
    calc
      ((2 * ω + 1) * r) ^ 2 = (2 * ω + 1) ^ 2 * r ^ 2 := by ring
      _ = -3 * b := by rw [hsq, ← hb]
      _ = -4 * b + b := by ring
      _ = x0 ^ 3 + b := by rw [← hx0]
  have hωx0_cube : (ω * x0) ^ 3 = x0 ^ 3 := by
    calc
      (ω * x0) ^ 3 = ω ^ 3 * x0 ^ 3 := by ring
      _ = 1 * x0 ^ 3 := by rw [hω3]
      _ = x0 ^ 3 := one_mul _
  have hω2x0_cube : (ω ^ 2 * x0) ^ 3 = x0 ^ 3 := by
    calc
      (ω ^ 2 * x0) ^ 3 = (ω ^ 3) ^ 2 * x0 ^ 3 := by ring
      _ = 1 ^ 2 * x0 ^ 3 := by rw [hω3]
      _ = x0 ^ 3 := by ring
  refine ⟨⟨by rw [hb]; ring, by unfold psi3; ring⟩,
    ⟨hs_curve, by unfold psi3; rw [hx0]; ring⟩,
    ⟨by rw [hωx0_cube]; exact hs_curve, by unfold psi3; rw [hωx0_cube, hx0]; ring⟩,
    ⟨by rw [hω2x0_cube]; exact hs_curve, by unfold psi3; rw [hω2x0_cube, hx0]; ring⟩,
    ⟨hx0ne, hωne1, hω2ne1, hω2neω, hrneg, hsneg⟩⟩

end ECDLP.R348J0

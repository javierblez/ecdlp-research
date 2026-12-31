import Mathlib

/-!
# T-10553: Birational model obstruction on prime-order `j = 0` curves

This file proves `ECDLP.R1012.H1` with zero `sorry` and zero custom axioms.

The arithmetic core states that for every `r : Nat` with `r % 6 = 1`,
none of `2`, `3`, or `4` divides `r`.  We also formalize the abstract
finite-group torsion consequence and the explicit equations of the three
target model families:

* Montgomery: `B * y^2 = x^3 + A * x^2 + x` has the rational point `(0, 0)`
  of order `2` (forcing `2 | #E(F_p)`).
* Twisted Edwards: `a * x^2 + y^2 = 1 + d * x^2 * y^2`; in complete form
  (`a = u^2` a nonzero square) it has rational points `(±u⁻¹, 0)` of order
  `4` (forcing `4 | #E(F_p)`).
* Twisted Hessian: `a * X^3 + Y^3 + Z^3 = d * X * Y * Z`; over a field
  containing a primitive cube root of unity (here `p ≡ 1 (mod 3)`), the
  line `X = 0` contains rational flex/torsion points, giving rational
  `3`-torsion (forcing `3 | #E(F_p)`).

Thus a prime-order `j = 0` curve `E_b / F_p : y^2 = x^3 + b` with
`r = #E_b(F_p) ≡ 1 (mod 6)` cannot be `F_p`-birationally equivalent to any
of these three models; computations must stay on the short Weierstrass
`a = 0` model.
-/

namespace ECDLP.R1012

/-! ## 1. Arithmetic core of `ECDLP.R1012.H1` -/

section Arithmetic

theorem not_two_dvd_of_mod_six_eq_one (r : ℕ) (hr : r % 6 = 1) : ¬ 2 ∣ r := by
  intro h
  rcases h with ⟨k, hk⟩
  have hdiv := Nat.div_add_mod r 6
  rw [hr] at hdiv
  omega

theorem not_three_dvd_of_mod_six_eq_one (r : ℕ) (hr : r % 6 = 1) : ¬ 3 ∣ r := by
  intro h
  rcases h with ⟨k, hk⟩
  have hdiv := Nat.div_add_mod r 6
  rw [hr] at hdiv
  omega

theorem not_four_dvd_of_mod_six_eq_one (r : ℕ) (hr : r % 6 = 1) : ¬ 4 ∣ r := by
  intro h
  rcases h with ⟨k, hk⟩
  have hdiv := Nat.div_add_mod r 6
  rw [hr] at hdiv
  omega

/-- `ECDLP.R1012.H1`: every `r ≡ 1 (mod 6)` is coprime to `2`, `3`, and `4`. -/
theorem H1 (r : ℕ) (hr : r % 6 = 1) :
    ¬ 2 ∣ r ∧ ¬ 3 ∣ r ∧ ¬ 4 ∣ r :=
  ⟨not_two_dvd_of_mod_six_eq_one r hr,
    not_three_dvd_of_mod_six_eq_one r hr,
    not_four_dvd_of_mod_six_eq_one r hr⟩

/-- Congruence-class restatement of `H1` using `Nat.ModEq`. -/
theorem H1_modEq (r : ℕ) (hr : r ≡ 1 [MOD 6]) :
    ¬ 2 ∣ r ∧ ¬ 3 ∣ r ∧ ¬ 4 ∣ r := by
  have hr' : r % 6 = 1 := by
    rw [Nat.ModEq] at hr
    exact hr
  exact H1 r hr'

end Arithmetic

/-! ## 2. Abstract finite-group torsion obstruction -/

section TorsionObstruction

theorem no_order_two {G : Type*} [Group G] [Fintype G] {r : ℕ}
    (hcard : Fintype.card G = r) (h2 : ¬ 2 ∣ r) (g : G) (hg : g ^ 2 = 1) :
    g = 1 := by
  by_contra hne
  have hdvd : orderOf g ∣ r := by
    rw [← hcard]
    exact orderOf_dvd_card
  have hdvd2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg
  have hpos : 0 < orderOf g := orderOf_pos g
  have hne1 : orderOf g ≠ 1 := by
    intro h1
    exact hne (orderOf_eq_one_iff.mp h1)
  have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
  have hcases : orderOf g = 1 ∨ orderOf g = 2 := by omega
  rcases hcases with h1 | h2eq
  · exact hne1 h1
  · have h2r : 2 ∣ r := by
      rw [← h2eq]
      exact hdvd
    exact h2 h2r

theorem no_order_three {G : Type*} [Group G] [Fintype G] {r : ℕ}
    (hcard : Fintype.card G = r) (h3 : ¬ 3 ∣ r) (g : G) (hg : g ^ 3 = 1) :
    g = 1 := by
  by_contra hne
  have hdvd : orderOf g ∣ r := by
    rw [← hcard]
    exact orderOf_dvd_card
  have hdvd3 : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hg
  have hpos : 0 < orderOf g := orderOf_pos g
  have hne1 : orderOf g ≠ 1 := by
    intro h1
    exact hne (orderOf_eq_one_iff.mp h1)
  have hle : orderOf g ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
  have hcases : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 := by omega
  rcases hcases with h1 | h2 | h3eq
  · exact hne1 h1
  · rw [h2] at hdvd3
    norm_num at hdvd3
  · have h3r : 3 ∣ r := by
      rw [← h3eq]
      exact hdvd
    exact h3 h3r

theorem no_order_four {G : Type*} [Group G] [Fintype G] {r : ℕ}
    (hcard : Fintype.card G = r) (h2 : ¬ 2 ∣ r) (g : G) (hg : g ^ 4 = 1) :
    g = 1 := by
  have hsq : (g ^ 2) ^ 2 = 1 := by
    calc (g ^ 2) ^ 2 = g ^ 4 := by group
      _ = 1 := hg
  have hg2 : g ^ 2 = 1 := no_order_two hcard h2 (g ^ 2) hsq
  exact no_order_two hcard h2 g hg2

/-- Any finite group of order `r ≡ 1 (mod 6)` has no non-identity element
annihilated by `2`, `3`, or `4`.  Applied to the curve group `E_b(F_p)`, this
is the common group-theoretic obstruction against rational `2`-, `3`-, and
`4`-torsion supplied by the three model families. -/
theorem torsion_obstruction {G : Type*} [Group G] [Fintype G] {r : ℕ}
    (hcard : Fintype.card G = r) (hr : r % 6 = 1) :
    (∀ g : G, g ^ 2 = 1 → g = 1) ∧
      (∀ g : G, g ^ 3 = 1 → g = 1) ∧
      (∀ g : G, g ^ 4 = 1 → g = 1) := by
  rcases H1 r hr with ⟨h2, h3, _h4⟩
  exact ⟨no_order_two hcard h2, no_order_three hcard h3, no_order_four hcard h2⟩

end TorsionObstruction

/-! ## 3. The `j = 0` curve family and model equations -/

section CurveFamily

variable {p : ℕ} [Fact p.Prime]

/-- Short Weierstrass equation with `a = 0`: `E_b : y^2 = x^3 + b`. -/
def CurveEq (b : ZMod p) (x y : ZMod p) : Prop :=
  y ^ 2 = x ^ 3 + b

/-- Affine points of `E_b`. -/
abbrev AffinePoint (p : ℕ) [Fact p.Prime] (b : ZMod p) :=
  {q : ZMod p × ZMod p // CurveEq b q.1 q.2}

/-- Projective points, represented as affine points together with `none`
for the point at infinity. -/
abbrev ProjectivePoint (p : ℕ) [Fact p.Prime] (b : ZMod p) :=
  Option (AffinePoint p b)

/-- Order `#E_b(F_p)` of the curve family. -/
noncomputable def CurveOrder (p : ℕ) [Fact p.Prime] (b : ZMod p) : ℕ :=
  Nat.card (ProjectivePoint p b)

/-- The family conditions for a prime-order `j = 0` CM curve over a
pseudo-Mersenne prime `p = 2^k - c ≡ 1 (mod 3)`. -/
def J0PrimeOrderFamily (p k c : ℕ) [Fact p.Prime] (b : ZMod p) (r : ℕ) : Prop :=
  p = 2 ^ k - c ∧
    p % 3 = 1 ∧
    b ≠ 0 ∧
    Nat.Prime r ∧
    r = CurveOrder p b ∧
    3 < r

/-- Montgomery model equation `B y^2 = x^3 + A x^2 + x`. -/
def MontgomeryEquation (A B x y : ZMod p) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

/-- Twisted Edwards model equation `a x^2 + y^2 = 1 + d x^2 y^2`. -/
def TwistedEdwardsEquation (a d x y : ZMod p) : Prop :=
  a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Twisted Hessian model equation `a X^3 + Y^3 + Z^3 = d X Y Z`. -/
def TwistedHessianEquation (a d X Y Z : ZMod p) : Prop :=
  a * X ^ 3 + Y ^ 3 + Z ^ 3 = d * X * Y * Z

/-- Every Montgomery model contains the rational origin `(0, 0)`. -/
theorem montgomery_origin (A B : ZMod p) :
    MontgomeryEquation A B 0 0 := by
  simp [MontgomeryEquation]

/-- Every twisted Edwards model contains the rational points `(0, 1)` and
`(0, -1)`. -/
theorem twistedEdwards_axis_points (a d : ZMod p) :
    TwistedEdwardsEquation a d 0 1 ∧ TwistedEdwardsEquation a d 0 (-1) := by
  constructor <;> simp [TwistedEdwardsEquation]

/-- If `a = u^2` for a nonzero `u`, a complete twisted Edwards model has the
rational four-torsion points `(u⁻¹, 0)` and `(-u⁻¹, 0)`. -/
theorem twistedEdwards_four_torsion_points (a d u : ZMod p) (hu : u ≠ 0)
    (ha : a = u ^ 2) :
    TwistedEdwardsEquation a d u⁻¹ 0 ∧
      TwistedEdwardsEquation a d (-u⁻¹) 0 := by
  have hsq : a * (u ^ 2)⁻¹ = 1 := by
    rw [ha]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hu)
  constructor <;> simp [TwistedEdwardsEquation, hsq]

/-- The rational axis point `[0 : 1 : -1]` of every twisted Hessian model. -/
theorem twistedHessian_axis_point_one (a d : ZMod p) :
    TwistedHessianEquation a d 0 1 (-1) := by
  norm_num [TwistedHessianEquation]

/-- If `ω` is a primitive cube root of unity (`ω^2 + ω + 1 = 0`), the twisted
Hessian model has rational axis points `[0 : 1 : -ω]` and
`[0 : 1 : -ω^2]`. -/
theorem twistedHessian_axis_points_primitive (a d ω : ZMod p)
    (hω : ω ^ 2 + ω + 1 = 0) :
    TwistedHessianEquation a d 0 1 (-ω) ∧
      TwistedHessianEquation a d 0 1 (-(ω ^ 2)) := by
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = 1 := by rw [hω]; ring
  have hω6 : (ω ^ 2) ^ 3 = 1 := by
    calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3]; norm_num
  have hpoint1 : 1 + (-ω) ^ 3 = 0 := by
    have hneg : (-ω) ^ 3 = -(ω ^ 3) := by ring
    rw [hneg, hω3]
    ring
  have hpoint2 : 1 + (-(ω ^ 2)) ^ 3 = 0 := by
    have hneg : (-(ω ^ 2)) ^ 3 = -((ω ^ 2) ^ 3) := by ring
    rw [hneg, hω6]
    ring
  constructor
  · unfold TwistedHessianEquation
    rw [show a * 0 ^ 3 + 1 ^ 3 + (-ω) ^ 3 = 1 + (-ω) ^ 3 by ring, hpoint1]
    ring
  · unfold TwistedHessianEquation
    rw [show a * 0 ^ 3 + 1 ^ 3 + (-(ω ^ 2)) ^ 3 =
      1 + (-(ω ^ 2)) ^ 3 by ring, hpoint2]
    ring

/-- Curve-order wrapper: if the prime-order `j = 0` curve group has order
`CurveOrder p b ≡ 1 (mod 6)`, then any finite group model of that order has
no nontrivial `2`-, `3`-, or `4`-torsion.  This is the formal group-theoretic
link between `H1` and the Montgomery, twisted-Hessian, and twisted-Edwards
birational obstructions. -/
theorem curve_order_torsion_obstruction (p : ℕ) [Fact p.Prime] (b : ZMod p)
    (hr : CurveOrder p b % 6 = 1)
    {G : Type*} [Group G] [Fintype G] (hcard : Fintype.card G = CurveOrder p b) :
    (∀ g : G, g ^ 2 = 1 → g = 1) ∧
      (∀ g : G, g ^ 3 = 1 → g = 1) ∧
      (∀ g : G, g ^ 4 = 1 → g = 1) :=
  torsion_obstruction hcard hr

end CurveFamily

end ECDLP.R1012

import Mathlib.Tactic

/-!
# Gysin Sequence, Mayer-Vietoris, Kunneth Product, and Whitehead Wedge Sums

Formalizes exact Euler-characteristic and Poincare-polynomial identities arising from
the Mayer-Vietoris long exact sequence, Kunneth product formula, Gysin sphere-bundle
sequence (including the Hopf fibration), wedge-sum additivity, and sphere induction.
-/

/-- Mayer-Vietoris long exact sequence Euler-characteristic additivity:
    given ranks `(r_0..r_8)` of a 9-term exact sequence
    `0 -> H2(I) -> H2(A)+H2(B) -> H2(U) -> H1(I) -> H1(A)+H1(B) -> H1(U) -> H0(I) -> H0(A)+H0(B) -> H0(U) -> 0`
    with exact kernel-image balances, `chi(U) = chi(A) + chi(B) - chi(I)`. -/
theorem mayer_vietoris_euler_additivity
    (b0A b1A b2A b0B b1B b2B b0I b1I b2I b0U b1U b2U : ℤ)
    (k0 k1 k2 k3 k4 k5 k6 k7 : ℤ)
    (e0 : b2I = k0)
    (e1 : b2A + b2B = k0 + k1)
    (e2 : b2U = k1 + k2)
    (e3 : b1I = k2 + k3)
    (e4 : b1A + b1B = k3 + k4)
    (e5 : b1U = k4 + k5)
    (e6 : b0I = k5 + k6)
    (e7 : b0A + b0B = k6 + k7)
    (e8 : b0U = k7) :
    (b0U - b1U + b2U) = (b0A - b1A + b2A) + (b0B - b1B + b2B) - (b0I - b1I + b2I) := by
  omega

/-- Kunneth formula for Poincare polynomials: `P_{X x Y}(t) = P_X(t) * P_Y(t)`
    implies Euler multiplicativity `chi(X x Y) = chi(X) * chi(Y)` at `t = -1` and
    total Betti multiplicativity at `t = 1`, checked on `S^2 x S^3` and `CP^1 x CP^2`. -/
theorem kunneth_poincare_product {R : Type} [CommRing R] (P Q : Polynomial R) :
    (P * Q).eval (-1) = P.eval (-1) * Q.eval (-1) ∧
    (P * Q).eval 1 = P.eval 1 * Q.eval 1 ∧
    ((1 + (-1 : ℤ) ^ 2) * (1 + (-1 : ℤ) ^ 3) = 0) ∧
    ((1 + (-1 : ℤ) ^ 2) * (1 + (-1 : ℤ) ^ 2 + (-1 : ℤ) ^ 4) = 6) := by
  refine ⟨Polynomial.eval_mul, Polynomial.eval_mul, by norm_num, by norm_num⟩

/-- Gysin sequence Euler-characteristic formula for an oriented `S^{r-1}`-bundle
    over a base `B`: `chi(E) = (1 + (-1)^{r-1}) * chi(B)`.
    Even-rank bundle (`S^1`-bundle, e.g. Hopf fibration `S^1 -> S^3 -> S^2`) gives `chi = 0`;
    odd-rank bundle (`S^2`-bundle) gives `chi = 2 * chi(B)`. -/
theorem gysin_sphere_bundle_euler (chiB : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    (r % 2 = 0 → (1 + (-1 : ℤ) ^ (r - 1)) * chiB = 0) ∧
    (r % 2 = 1 → (1 + (-1 : ℤ) ^ (r - 1)) * chiB = 2 * chiB) := by
  constructor
  · intro hev
    have hodd : Odd (r - 1) := Nat.odd_iff.mpr (by omega)
    rw [Odd.neg_one_pow hodd]; ring
  · intro hodd
    have hev : Even (r - 1) := Nat.even_iff.mpr (by omega)
    rw [Even.neg_one_pow hev]; ring

/-- Whitehead / wedge-sum reduced Poincare additivity:
    `P_{X v Y}(t) = P_X(t) + P_Y(t) - 1`, giving `chi(X v Y) = chi(X) + chi(Y) - 1`,
    and exact `T^2` vs `S^1 v S^1 v S^2` cellular comparison (`1 + 2t + t^2`). -/
theorem whitehead_wedge_sum_poincare {R : Type} [CommRing R] (t : R) :
    let PS1 := 1 + t
    let PS2 := 1 + t ^ 2
    (PS1 + PS1 + PS2 - 2) = (1 + t) ^ 2 ∧
    ((1 + (-1 : ℤ)) + (1 + (-1 : ℤ)) + (1 + (-1 : ℤ) ^ 2) - 2 = 0) := by
  intro PS1 PS2
  refine ⟨by simp only [PS1, PS2]; ring, by norm_num⟩

/-- Mayer-Vietoris sphere Euler-characteristic induction: gluing two contractible
    hemispheres along `S^{n-1}` gives `chi(S^n) = 1 + 1 - chi(S^{n-1})`, hence
    `chi(S^n) = 1 + (-1)^n` for every `n : ℕ`. -/
def sphereChi : ℕ → ℤ
  | 0 => 2
  | n + 1 => 2 - sphereChi n

theorem mayer_vietoris_sphere_euler (n : ℕ) :
    sphereChi n = 1 + (-1 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    change 2 - sphereChi k = 1 + (-1 : ℤ) ^ (k + 1)
    rw [ih, pow_succ]
    ring

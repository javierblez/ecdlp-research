import Mathlib

/-!
# Genus-2 Hyperelliptic Curves: Mumford Representation, Cantor (1987) Composition & Reduction,
# & Gaudry (2007) Kummer Surface `K = Jac(C)/{±1}` Hadamard Transform & Quartic Symmetries

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Mumford Representation & Cantor (Math. Comp. 1987) Jacobian Group Law**:
   - **Exact Mumford Negation (`mumford_neg_valid`)**: on any hyperelliptic curve
     `y^2 + h(x)*y = f(x)`, if `u ∣ (v^2 + h*v - f)`, then `u ∣ ((-v - h)^2 + h*(-v - h) - f)`,
     and shifting `v` by any multiple `q * u` preserves divisibility (`mumford_mod_shift_valid`).
   - **Exact Cantor Coprime Composition (`cantor_coprime_composition_valid`)**: given two coprime
     Mumford divisors `(u1, v1)` and `(u2, v2)` (`e1*u1 + e2*u2 = 1`, `u1 ∣ (v1^2 - f)`,
     `u2 ∣ (v2^2 - f)`), their CRT composition `u3 = u1 * u2`, `v3 = e1*u1*v2 + e2*u2*v1`
     satisfies BOTH `u1 ∣ (v3 - v1)`, `u2 ∣ (v3 - v2)`, AND `u3 ∣ (v3^2 - f)`!
   - **Exact Cantor Genus-2 Reduction Step (`cantor_reduction_step_valid`)**:
     if `v^2 - f = u * w`, then for EVERY polynomial `q` (in particular `v' = (-v) % w`),
     `w ∣ ((-v + q * w)^2 - f)`!
   - **Exact Genus-2 Cantor Degree Drop (`cantor_genus2_degree_drop`)**:
     when `deg f = 5` (genus 2), `deg u ∈ {3, 4}`, `deg v < deg u`, and `u * w = v^2 - f` with
     `w ≠ 0`, `w.natDegree ≤ 2` — proving every genus-2 Cantor composition reduces in ONE step
     back to degree `≤ 2`!
2. **Gaudry (2007) Genus-2 Kummer Surface `K = Jac(C)/{±1}` (`P^3` Theta Coordinates)**:
   - **4-Point Walsh-Hadamard Transform Exact Involution (`kummer_hadamard_involution`)**:
     `H(H(x, y, z, t)) = (4*x, 4*y, 4*z, 4*t)` and exact Parseval sum-of-squares identity
     `kummer_hadamard_parseval` powering the `16M + 8S` Kummer differential doubling/ladder.
   - **Gaudry Kummer Quartic Homogeneity & `E[2]` Even-Sign-Flip Invariance
     (`kummer_quartic_homog`, `kummer_quartic_two_torsion_invariance`)**:
     the Kummer quartic `K(x, y, z, t)` is homogeneous of degree `4` and invariant under all
     even sign-flips `(±x, ±y, ±z, ±t)` (exact `2`-torsion group action on `K`)!
-/

namespace HyperellipticKummer

open Polynomial

/-! ## Section 1: Mumford Representation & Cantor (1987) Composition / Reduction -/

/-- **Mumford Negation Validity (`(u, v) ↦ (u, -v - h)`)**:
    on `y^2 + h(x)*y = f(x)` over any commutative ring `R`, if `u ∣ (v^2 + h*v - f)`,
    then `u ∣ ((-v - h)^2 + h*(-v - h) - f)`. -/
theorem mumford_neg_valid {R : Type*} [CommRing R] (f h u v : Polynomial R)
    (hdvd : u ∣ (v ^ 2 + h * v - f)) :
    u ∣ ((-v - h) ^ 2 + h * (-v - h) - f) := by
  have heq : (-v - h) ^ 2 + h * (-v - h) - f = v ^ 2 + h * v - f := by ring
  rw [heq]
  exact hdvd

/-- **Mumford Modular Reduction Invariance (`v ↦ v + q * u`)**:
    shifting `v` by any multiple `q * u` preserves `u ∣ (v^2 + h*v - f)`. -/
theorem mumford_mod_shift_valid {R : Type*} [CommRing R] (f h u v q : Polynomial R)
    (hdvd : u ∣ (v ^ 2 + h * v - f)) :
    u ∣ ((v + q * u) ^ 2 + h * (v + q * u) - f) := by
  rcases hdvd with ⟨w, hw⟩
  refine ⟨w + 2 * v * q + q ^ 2 * u + h * q, ?_⟩
  linear_combination hw

/-- **Cantor (1987) Coprime Divisor Composition Theorem (`u3 = u1*u2`, `v3 = e1*u1*v2 + e2*u2*v1`)**:
    given two coprime Mumford divisors `(u1, v1)` and `(u2, v2)` (`e1*u1 + e2*u2 = 1`,
    `u1 ∣ (v1^2 - f)`, `u2 ∣ (v2^2 - f)`), their CRT composition `(u3, v3)` satisfies:
    1. `v3 ≡ v1 [mod u1]` and `v3 ≡ v2 [mod u2]`,
    2. `u1 * u2 ∣ (v3^2 - f)`! -/
theorem cantor_coprime_composition_valid {R : Type*} [CommRing R]
    (f u1 v1 u2 v2 e1 e2 : Polynomial R)
    (hbez : e1 * u1 + e2 * u2 = 1)
    (hd1 : u1 ∣ (v1 ^ 2 - f)) (hd2 : u2 ∣ (v2 ^ 2 - f)) :
    let v3 := e1 * u1 * v2 + e2 * u2 * v1
    u1 ∣ (v3 - v1) ∧ u2 ∣ (v3 - v2) ∧ (u1 * u2) ∣ (v3 ^ 2 - f) := by
  intro v3
  have hc1 : u1 ∣ (v3 - v1) := by
    refine ⟨e1 * (v2 - v1), ?_⟩
    dsimp only [v3]
    linear_combination v1 * hbez
  have hc2 : u2 ∣ (v3 - v2) := by
    refine ⟨e2 * (v1 - v2), ?_⟩
    dsimp only [v3]
    linear_combination v2 * hbez
  refine ⟨hc1, hc2, ?_⟩
  have h1 : u1 ∣ (v3 ^ 2 - f) := by
    rcases hc1 with ⟨q1, hq1⟩
    rcases hd1 with ⟨w1, hw1⟩
    refine ⟨w1 + q1 * (v3 + v1), ?_⟩
    linear_combination hw1 + (v3 + v1) * hq1
  have h2 : u2 ∣ (v3 ^ 2 - f) := by
    rcases hc2 with ⟨q2, hq2⟩
    rcases hd2 with ⟨w2, hw2⟩
    refine ⟨w2 + q2 * (v3 + v2), ?_⟩
    linear_combination hw2 + (v3 + v2) * hq2
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨e1 * k2 + e2 * k1, ?_⟩
  linear_combination (v3 ^ 2 - f) * (-hbez) + e1 * u1 * hk2 + e2 * u2 * hk1

/-- **Cantor (1987) Reduction Step Validity (`w ∣ ((-v + q * w)^2 - f)`)**:
    if `v^2 - f = u * w`, then for ANY quotient polynomial `q` (in particular taking
    `v' = (-v) % w = -v + q * w`), the reduced divisor `(w, -v + q * w)` satisfies
    `w ∣ ((-v + q * w)^2 - f)`! -/
theorem cantor_reduction_step_valid {R : Type*} [CommRing R] (f u v w q : Polynomial R)
    (heq : v ^ 2 - f = u * w) :
    w ∣ ((-v + q * w) ^ 2 - f) := by
  refine ⟨u - 2 * v * q + q ^ 2 * w, ?_⟩
  linear_combination heq

/-- **Cantor (1987) Exact Genus-2 One-Step Degree Reduction (`deg u' ≤ 2`)**:
    over any field `F` for a genus-2 curve (`f.natDegree = 5`), if a semireduced divisor `(u, v)`
    has `3 ≤ u.natDegree ≤ 4`, `v.natDegree < u.natDegree`, and `u * w = v^2 - f` with `w ≠ 0`,
    then `w.natDegree ≤ 2` (proving ONE Cantor reduction step reduces every genus-2 sum back to
    a reduced divisor of degree `≤ 2`!)! -/
theorem cantor_genus2_degree_drop {F : Type*} [Field F] (f u v w : Polynomial F)
    (hf : f.natDegree = 5)
    (hu_lo : 3 ≤ u.natDegree) (hu_hi : u.natDegree ≤ 4)
    (hv : v.natDegree < u.natDegree)
    (hw : w ≠ 0) (heq : u * w = v ^ 2 - f) :
    w.natDegree ≤ 2 := by
  have hu : u ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hu_lo; omega
  have hmul : (u * w).natDegree = u.natDegree + w.natDegree := natDegree_mul hu hw
  have hv2 : (v ^ 2).natDegree ≤ 2 * v.natDegree := by
    rw [sq, two_mul]
    exact natDegree_mul_le
  have hsub : (v ^ 2 - f).natDegree ≤ max (2 * v.natDegree) 5 := by
    refine le_trans (natDegree_sub_le (v ^ 2) f) ?_
    rw [hf]
    exact max_le_max_right 5 hv2
  rw [← heq, hmul] at hsub
  omega

/-! ## Section 2: Gaudry (2007) Genus-2 Kummer Surface K = Jac(C)/{±1} -/

/-- 4-point Walsh-Hadamard transform `H(x, y, z, t)` on Kummer `P^3` theta coordinates. -/
def kummerHadamard {R : Type*} [CommRing R] (x y z t : R) : R × R × R × R :=
  (x + y + z + t, x + y - z - t, x - y + z - t, x - y - z + t)

/-- **Kummer Surface 4-Point Hadamard Exact Involution (`H(H(v)) = 4 • v`)**:
    applying `kummerHadamard` twice scales all four projective theta coordinates by `4`
    (fixing the point in `P^3`!). -/
theorem kummer_hadamard_involution {R : Type*} [CommRing R] (x y z t : R) :
    let h := kummerHadamard x y z t
    kummerHadamard h.1 h.2.1 h.2.2.1 h.2.2.2 = (4 * x, 4 * y, 4 * z, 4 * t) := by
  intro h
  dsimp only [h]
  unfold kummerHadamard
  dsimp only
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- **Kummer Surface Hadamard Parseval Identity (`∑ (H v)_i^2 = 4 * ∑ v_i^2`)**. -/
theorem kummer_hadamard_parseval {R : Type*} [CommRing R] (x y z t : R) :
    let h := kummerHadamard x y z t
    h.1 ^ 2 + h.2.1 ^ 2 + h.2.2.1 ^ 2 + h.2.2.2 ^ 2 =
      4 * (x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2) := by
  intro h
  dsimp only [h]
  unfold kummerHadamard
  dsimp only
  ring

/-- Gaudry (2007) genus-2 Kummer surface quartic equation in `P^3`:
    `K(x, y, z, t) = (x^4 + y^4 + z^4 + t^4) - E*x*y*z*t - F*(x^2*y^2 + z^2*t^2) -
    G*(x^2*z^2 + y^2*t^2) - H*(x^2*t^2 + y^2*z^2)`. -/
def kummerQuartic {R : Type*} [CommRing R] (E F G H x y z t : R) : R :=
  (x ^ 4 + y ^ 4 + z ^ 4 + t ^ 4) -
  E * x * y * z * t -
  F * (x ^ 2 * y ^ 2 + z ^ 2 * t ^ 2) -
  G * (x ^ 2 * z ^ 2 + y ^ 2 * t ^ 2) -
  H * (x ^ 2 * t ^ 2 + y ^ 2 * z ^ 2)

/-- **Kummer Quartic Degree-4 Projective Homogeneity**:
    `K(λx, λy, λz, λt) = λ^4 * K(x, y, z, t)`, certifying well-definedness on `P^3`. -/
theorem kummer_quartic_homog {R : Type*} [CommRing R] (E F G H lam x y z t : R) :
    kummerQuartic E F G H (lam * x) (lam * y) (lam * z) (lam * t) =
      lam ^ 4 * kummerQuartic E F G H x y z t := by
  unfold kummerQuartic
  ring

/-- **Kummer Quartic `E[2]` Even-Sign-Flip & Coordinate-Swap Symmetries**:
    the Kummer quartic is strictly invariant under all even sign-flips (e.g. `(-x, -y, z, t)`,
    `(-x, y, -z, t)`, `(-x, y, z, -t)`) and pair-swaps (`(y, x, t, z)`), reflecting the
    `2`-torsion translation group `(ℤ/2ℤ)^4` acting on `K = Jac(C)/{±1}`! -/
theorem kummer_quartic_two_torsion_invariance {R : Type*} [CommRing R] (E F G H x y z t : R) :
    kummerQuartic E F G H (-x) (-y) z t = kummerQuartic E F G H x y z t ∧
    kummerQuartic E F G H (-x) y (-z) t = kummerQuartic E F G H x y z t ∧
    kummerQuartic E F G H (-x) y z (-t) = kummerQuartic E F G H x y z t ∧
    kummerQuartic E F G H y x t z = kummerQuartic E F G H x y z t := by
  unfold kummerQuartic
  refine ⟨by ring, by ring, by ring, by ring⟩

end HyperellipticKummer

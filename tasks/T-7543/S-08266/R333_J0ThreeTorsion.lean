import Mathlib.Tactic

namespace ECDLP.R333

/-- `3`-division polynomial on a `j = 0` curve `y^2 = x^3 + b`:
`ψ_3(x) = 3x^4 + 12bx = 3x(x^3 + 4b)`. -/
def j0Psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x ^ 4 + 12 * b * x

/-- CM automorphism `φ(x,y) = (ω x, y)` on `j = 0` curves. -/
def cmPhi {R : Type*} [CommRing R] (ω x y : R) : R × R :=
  (ω * x, y)

/-- Factorization `ψ_3(x) = 3x(x^3 + 4b)`. -/
theorem j0_psi3_factor {R : Type*} [CommRing R] (b x : R) :
    j0Psi3 b x = 3 * x * (x ^ 3 + 4 * b) := by
  unfold j0Psi3
  ring

/-- Doubling fixed-point equivalence:
`x(2P) = x` (i.e. `x^4 - 8bx = 4x(x^3+b)`) iff `ψ_3(x) = 0`. -/
theorem j0_doubling_fixed_iff_psi3 {R : Type*} [CommRing R] (b x : R) :
    x ^ 4 - 8 * b * x = 4 * x * (x ^ 3 + b) ↔ j0Psi3 b x = 0 := by
  unfold j0Psi3
  constructor
  · intro h
    have hz : (x ^ 4 - 8 * b * x) - 4 * x * (x ^ 3 + b) = 0 :=
      sub_eq_zero.mpr h
    have hneg : (x ^ 4 - 8 * b * x) - 4 * x * (x ^ 3 + b) =
        -(3 * x ^ 4 + 12 * b * x) := by ring
    rw [hneg] at hz
    exact neg_eq_zero.mp hz
  · intro h
    apply sub_eq_zero.mp
    have hneg : (x ^ 4 - 8 * b * x) - 4 * x * (x ^ 3 + b) =
        -(3 * x ^ 4 + 12 * b * x) := by ring
    rw [hneg, h]
    ring

/-- Cubic branch flex criterion: on `y^2 = x^3 + b`, the nonzero roots of
`x^3 + 4b = 0` satisfy `y^2 = -3b` and are roots of `ψ_3`. -/
theorem j0_cubic_branch_flex {R : Type*} [CommRing R]
    (b x y : R) (hcurve : y ^ 2 = x ^ 3 + b) :
    (x ^ 3 = -4 * b ↔ y ^ 2 = -3 * b) ∧
    (x ^ 3 = -4 * b → j0Psi3 b x = 0) := by
  constructor
  · constructor
    · intro hx
      rw [hcurve, hx]
      ring
    · intro hy
      rw [hcurve] at hy
      linear_combination hy
  · intro hx
    rw [j0_psi3_factor, hx]
    ring

/-- CM `ω`-equivariance modulo `p`: `ψ_3(ω x) = ω ψ_3(x)` whenever
`ω^2 + ω + 1 = 0` in `ZMod p`. -/
theorem j0_psi3_cm_equivariance_mod (p : ℕ) [Fact (Nat.Prime p)]
    (b x ω : ZMod p) (hω : ω ^ 2 + ω + 1 = 0) :
    j0Psi3 b (ω * x) = ω * j0Psi3 b x := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rw [j0_psi3_factor, j0_psi3_factor]
  have hcube : (ω * x) ^ 3 = ω ^ 3 * x ^ 3 := by ring
  rw [hcube, hω3]
  ring

/-- Kernel invariance: the CM automorphism fixes the `x = 0` 3-isogeny
kernel points `(0, y)`. -/
theorem j0_phi_kernel_fixed {R : Type*} [CommRing R] (ω y : R) :
    cmPhi ω 0 y = (0, y) := by
  simp [cmPhi]

/-- Eisenstein norm identity `N(ω - 1) = (ω - 1)(ω² - 1) = 3` whenever
`ω² + ω + 1 = 0`. -/
theorem j0_norm_omega_minus_one {R : Type*} [CommRing R] (ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (ω - 1) * (ω ^ 2 - 1) = 3 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  linear_combination hω3 - hω

/-- Cofactor divisibility criterion: an element of order `3` in a finite
group forces `3 ∣ |G|`. -/
theorem j0_three_torsion_cofactor {G : Type*} [Group G] [Fintype G]
    (P : G) (hP : orderOf P = 3) :
    3 ∣ Fintype.card G := by
  rw [← hP]
  exact orderOf_dvd_card

/-- Prime-order non-residue criterion: a finite group of prime order `r ≠ 3`
cannot contain an order-`3` point. Hence on a prime-order `j = 0` curve with
`r > 3` (e.g. secp256k1), `x = 0` cannot lift rationally (`b` must be a
quadratic non-residue). -/
theorem j0_prime_order_forbids_order_three {G : Type*} [Group G] [Fintype G]
    (r : ℕ) (hcard : Fintype.card G = r) (hr : Nat.Prime r) (hr3 : r ≠ 3)
    (P : G) (hP : orderOf P = 3) : False := by
  have hdvd : 3 ∣ r := by
    rw [← hcard, ← hP]
    exact orderOf_dvd_card
  rcases hr.eq_one_or_self_of_dvd 3 hdvd with h31 | h3r
  · norm_num at h31
  · exact hr3 h3r.symm

/-- Packaged `j = 0` 3-torsion and 3-isogeny synthesis. -/
theorem main (p : ℕ) [Fact (Nat.Prime p)] (b x y ω : ZMod p)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (j0Psi3 b x = 3 * x * (x ^ 3 + 4 * b)) ∧
    (x ^ 4 - 8 * b * x = 4 * x * (x ^ 3 + b) ↔ j0Psi3 b x = 0) ∧
    (j0Psi3 b (ω * x) = ω * j0Psi3 b x) ∧
    (cmPhi ω 0 y = (0, y)) ∧
    ((ω - 1) * (ω ^ 2 - 1) = 3) := by
  exact ⟨j0_psi3_factor b x,
    j0_doubling_fixed_iff_psi3 b x,
    j0_psi3_cm_equivariance_mod p b x ω hω,
    j0_phi_kernel_fixed ω y,
    j0_norm_omega_minus_one ω hω⟩

end ECDLP.R333

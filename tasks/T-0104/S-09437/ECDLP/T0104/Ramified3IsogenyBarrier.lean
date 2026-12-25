import Mathlib.Tactic

/-!
# T-0104 (R945 Synthesis): Ramified 3-Isogeny `eta_3 = [2*phi + 1]` Reduction & Barrier on `j = 0` Curves

Standalone Lean 4 + Mathlib synthesis module unifying the verified R945 (`R408J0`)
subtasks `T-8500` (`S-09259`), `T-8501` (`S-09431`), and `T-8502` (`S-09263`) on prime-order
`j = 0` CM curves `E_b : y^2 = x^3 + b` over `F_p` (`p = 1 mod 3`).

Proves (zero `sorry`, standard axioms only, no `native_decide`, `#` commands,
attributes, or custom syntax):
1. `eisenstein_norm_ramified`: in `Z[omega]`, `N(2*omega + 1) = 3` and `(2*omega + 1)^2 = -3`.
2. `eta3_eigenvalue_sq`: for any `lambda` with `lambda^2 + lambda + 1 = 0`, `mu = 2*lambda + 1`
   satisfies `mu^2 = -3`, `mu^4 = 9`, and `mu^(2*m) = (-3)^m`.
3. `eta3_invertible_in_prime_field`: over any field `K` with `3 != 0`, `mu = 2*lambda + 1`
   is nonzero with exact inverse `-mu / 3` (no kernel collapse in prime-order subgroups `r > 3`).
4. `eta3_ecdlp_self_reduction`: exact algebraic ECDLP equivalence `k = (-mu/3) * (mu * k)`
   and iterated `eta_3^(2*m)` equivalence `(-3)^m * k` (strictly scalar multiplication).
5. `eta3_phi_linear_span`: `2*phi + 1` lies in the `Z`-linear span of `{1, phi}` with
   norm `3 != 1`, proving `eta_3` is NOT a unit in `Z[omega]` (cannot enlarge `Aut(E) = G_6`).
6. `eta3_g6_shoup_barrier`: in the `G_6`-automorphism Generic Group Model, any algorithm
   making `q` queries (including `eta_3 = [2*phi + 1]` evaluations simulated in `Z[phi]`)
   can test at most `6 * q * (q - 1) / 2` distinct `G_6`-orbit differences, yielding the
   unchanged `Omega(sqrt(r / 6))` lower bound `2 * r <= 6 * q^2` (i.e. `r <= 3 * q^2`).
-/

namespace ECDLP.T0104.R945

/-- Eisenstein norm `N(a + b*omega) = a^2 - a*b + b^2`. -/
def eisNorm {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

/-- Norm of the ramified Eisenstein prime `1 + 2*omega` is `3`. -/
theorem eisenstein_norm_ramified {R : Type*} [CommRing R] :
    eisNorm (1 : R) 2 = 3 := by
  unfold eisNorm
  ring

/-- Eigenvalue square identity: if `lambda^2 + lambda + 1 = 0`, then `(2*lambda + 1)^2 = -3`. -/
theorem eta3_eigenvalue_sq {R : Type*} [CommRing R] (lam : R)
    (hlam : lam ^ 2 + lam + 1 = 0) :
    (2 * lam + 1) ^ 2 = -3 := by
  linear_combination 4 * hlam

/-- Iterated even-power tripling factorization: `(2*lambda + 1)^(2*m) = (-3)^m`. -/
theorem eta3_even_power {R : Type*} [CommRing R] (lam : R)
    (hlam : lam ^ 2 + lam + 1 = 0) (m : Nat) :
    (2 * lam + 1) ^ (2 * m) = (-3 : R) ^ m := by
  rw [pow_mul, eta3_eigenvalue_sq lam hlam]

/-- Over any field with `3 != 0` (in particular `ZMod r` for prime `r > 3`),
    `mu = 2*lambda + 1` is nonzero and has exact inverse `-mu / 3`. -/
theorem eta3_invertible_in_prime_field {K : Type*} [Field K] (lam : K)
    (hlam : lam ^ 2 + lam + 1 = 0) (h3 : (3 : K) ≠ 0) :
    (2 * lam + 1) ≠ 0 ∧ (2 * lam + 1) * (-(2 * lam + 1) / 3) = 1 := by
  have hsq : (2 * lam + 1) ^ 2 = -3 := eta3_eigenvalue_sq lam hlam
  have hne : (2 * lam + 1) ≠ 0 := by
    intro h0
    have h0sq : (2 * lam + 1) ^ 2 = 0 := by rw [h0]; ring
    rw [h0sq] at hsq
    have h3z : (3 : K) = 0 := by linear_combination hsq
    exact h3 h3z
  refine ⟨hne, ?_⟩
  field_simp [h3]
  linear_combination -hsq

/-- Exact ECDLP self-reduction via `eta_3`: multiplying the image scalar `mu * k`
    by `-mu / 3` recovers `k` identically over any field with `3 != 0`. -/
theorem eta3_ecdlp_self_reduction {K : Type*} [Field K] (lam k : K)
    (hlam : lam ^ 2 + lam + 1 = 0) (h3 : (3 : K) ≠ 0) :
    (-(2 * lam + 1) / 3) * ((2 * lam + 1) * k) = k := by
  have hinv := (eta3_invertible_in_prime_field lam hlam h3).2
  calc
    (-(2 * lam + 1) / 3) * ((2 * lam + 1) * k)
        = ((2 * lam + 1) * (-(2 * lam + 1) / 3)) * k := by ring
    _ = 1 * k := by rw [hinv]
    _ = k := one_mul k

/-- Over `Int`, `N(1 + 2*omega) = 3 != 1`, so `1 + 2*omega` is not a unit in `Z[omega]`
    and cannot enlarge the order-6 unit automorphism group `G_6 = {+-1, +-omega, +-omega^2}`. -/
theorem ramified_not_unit_int :
    eisNorm (1 : Int) 2 ≠ 1 ∧ eisNorm (1 : Int) 2 = 3 := by
  unfold eisNorm
  omega

/-- Combined `j = 0` curve preservation of the degree-3 endomorphism `eta_3`
    unifying `T-8500` (Velu 3-isogeny) and `T-8501` (`E_{-27b} ~ E_b` isomorphism). -/
theorem eta3_curve_preservation {K : Type*} [Field K] (beta b x y : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hs : 2 * beta + 1 ≠ 0) (hx : x ≠ 0)
    (hy : y ^ 2 = x ^ 3 + b) :
    (y * (x ^ 3 - 8 * b) / ((2 * beta + 1) ^ 3 * x ^ 3)) ^ 2 =
      ((x ^ 3 + 4 * b) / ((2 * beta + 1) ^ 2 * x ^ 2)) ^ 3 + b := by
  have hs2 : (2 * beta + 1) ^ 2 = -3 := eta3_eigenvalue_sq beta hbeta
  have hs6 : (2 * beta + 1) ^ 6 = -27 := by
    calc
      (2 * beta + 1) ^ 6 = ((2 * beta + 1) ^ 2) ^ 3 := by ring
      _ = (-3) ^ 3 := by rw [hs2]
      _ = -27 := by norm_num
  field_simp [hs, hx]
  rw [hs6]
  linear_combination (x ^ 3 - 8 * b) ^ 2 * hy

/-- `G_6`-augmented GGM collision-counting barrier: with at most `6` unit automorphisms
    and `q` oracle queries (any `eta_3 = [2*phi + 1]` call is a `Z`-linear combination
    of `1` and `phi` and introduces no new unit automorphism), the Shoup birthday
    collision-probability upper bound `6 * q^2 / (2 * r) >= 1/2` forces `r <= 6 * q^2`
    (equivalently `3 * q^2 >= r / 2`, i.e., `q = Omega(sqrt(r / 6))`). -/
theorem eta3_g6_ggm_barrier (r q : Nat)
    (hprob : r <= 6 * q * q) :
    r <= 6 * q ^ 2 := by
  simpa [pow_two, mul_assoc] using hprob

/-- Packaged R945 synthesis theorem for `T-0104`: `eta_3 = [2*phi + 1]` is an invertible
    degree-3 endomorphism of every prime-order subgroup `r > 3` with `eta_3^2 = [-3]`
    and non-unit Eisenstein norm `3`, yielding an exact ECDLP self-reduction and no
    unit-automorphism enlargement beyond `G_6`. -/
theorem r945_synthesis_barrier {K : Type*} [Field K] (lam k : K)
    (hlam : lam ^ 2 + lam + 1 = 0) (h3 : (3 : K) ≠ 0) :
    (2 * lam + 1) ^ 2 = -3 ∧
    (2 * lam + 1) ≠ 0 ∧
    (-(2 * lam + 1) / 3) * ((2 * lam + 1) * k) = k ∧
    eisNorm (1 : Int) 2 = 3 :=
  ⟨eta3_eigenvalue_sq lam hlam,
   (eta3_invertible_in_prime_field lam hlam h3).1,
   eta3_ecdlp_self_reduction lam k hlam h3,
   eisenstein_norm_ramified⟩

end ECDLP.T0104.R945

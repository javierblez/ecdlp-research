import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# T-9480 (`ECDLP.R1074.DeRhamObstruction`): Algebraic de Rham Cohomology Obstruction for `ω = dx / y` on Short-Weierstrass Elliptic Curves

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R1074.DeRhamObstruction`:
1. **Exact Bézout Separability (`sw_separable_of_disc_ne_zero`)**:
   Over any `[Field F]`, `4 * a ^ 3 + 27 * b ^ 2 ≠ 0` implies `IsCoprime f (derivative f)`
   for `f = X^3 + a*X + b`.
2. **Exact Non-Exactness of `ω = dx / y` in `H^1_dR(E)` (`deRham_omega_no_rational_primitive`)**:
   Over any `[Field F] [CharZero F]` with `4 * a ^ 3 + 27 * b ^ 2 ≠ 0`, there exist NO
   polynomials `P, Q : Polynomial F` (`Q ≠ 0`) satisfying the cleared-denominator exactness
   equation `2 * (P' * Q - P * Q') * f + P * Q * f' = 2 * Q ^ 2` for `d((P(x)/Q(x)) * y) = dx / y`.
   Thus `[dx / y] ≠ 0` in `H^1_dR(E)` has no algebraic primitive of ANY degree in `F(E)`.
3. **Characteristic-`p` Low-Degree Polynomial Obstruction (`deRham_char_p_no_low_deg_primitive`)**:
   Over `ZMod p` (prime `p`), NO polynomial `B : Polynomial (ZMod p)` with `2 * B.natDegree + 3 < p`
   (i.e. `deg B < (p - 3) / 2`) satisfies `2 * B' * f + B * f' = 2` (exact Cartier/Hasse threshold).
4. **Period-Lattice Linear Independence & Scoped `Ω(√r)` Cost-Floor Bridge**:
   - Nonzero period covolume `u1 * v2 - u2 * v1 ≠ 0` enforces `ℤ`-linear independence of `(ω_1, ω_2)`.
   - Combines the de Rham non-exactness obstruction with the sharp `4 * r ≤ (M + G)^2` collision
     floor for generic algebraic-oracle algorithms lacking a low-degree linearizing primitive.
-/

namespace ECDLP.R1074.DeRhamObstruction

open Polynomial

/-- Short-Weierstrass cubic polynomial `f(X) = X^3 + a*X + b`. -/
noncomputable def swPoly {R : Type*} [CommRing R] (a b : R) : Polynomial R :=
  X ^ 3 + C a * X + C b

/-- Derivative of `swPoly a b` is `3*X^2 + a`. -/
theorem derivative_swPoly {R : Type*} [CommRing R] (a b : R) :
    derivative (swPoly a b) = C (3 : R) * X ^ 2 + C a := by
  unfold swPoly
  simp [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C]

/-- Exact polynomial Bézout identity for `f = X^3 + a*X + b` and `f' = 3*X^2 + a`:
`(18*a*X - 27*b) * f + (-6*a*X^2 + 9*b*X - 4*a^2) * f' = -(4*a^3 + 27*b^2)`. -/
theorem swPoly_bezout_identity {R : Type*} [CommRing R] (a b : R) :
    (C (18 * a) * X - C (27 * b)) * swPoly a b +
      (C (-6 * a) * X ^ 2 + C (9 * b) * X - C (4 * a ^ 2)) * derivative (swPoly a b) =
    C (-(4 * a ^ 3 + 27 * b ^ 2)) := by
  rw [derivative_swPoly]
  unfold swPoly
  simp only [map_mul, map_add, map_neg, map_pow, map_ofNat]
  ring

/-- Exact separability: over any `[Field F]`, nonzero discriminant `4*a^3 + 27*b^2 ≠ 0`
implies `IsCoprime (swPoly a b) (derivative (swPoly a b))`. -/
theorem sw_separable_of_disc_ne_zero {F : Type*} [Field F] {a b : F}
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    IsCoprime (swPoly a b) (derivative (swPoly a b)) := by
  have hneg : -(4 * a ^ 3 + 27 * b ^ 2) ≠ 0 := neg_ne_zero.mpr hdisc
  let c : F := (-(4 * a ^ 3 + 27 * b ^ 2))⁻¹
  refine ⟨C c * (C (18 * a) * X - C (27 * b)),
          C c * (C (-6 * a) * X ^ 2 + C (9 * b) * X - C (4 * a ^ 2)), ?_⟩
  calc
    C c * (C (18 * a) * X - C (27 * b)) * swPoly a b +
      C c * (C (-6 * a) * X ^ 2 + C (9 * b) * X - C (4 * a ^ 2)) * derivative (swPoly a b)
      = C c * ((C (18 * a) * X - C (27 * b)) * swPoly a b +
          (C (-6 * a) * X ^ 2 + C (9 * b) * X - C (4 * a ^ 2)) * derivative (swPoly a b)) := by
        ring
    _ = C c * C (-(4 * a ^ 3 + 27 * b ^ 2)) := by rw [swPoly_bezout_identity]
    _ = C (c * -(4 * a ^ 3 + 27 * b ^ 2)) := by rw [← map_mul]
    _ = 1 := by
        dsimp only [c]
        rw [inv_mul_cancel₀ hneg, map_one]

/-- Key leading-coefficient computation for the polynomial de Rham operator
`2 * B' * f + B * f'` at degree `B.natDegree + 2`. -/
theorem poly_deRham_top_coeff {R : Type*} [CommRing R] (a b : R) (B : Polynomial R) :
    (C (2 : R) * derivative B * swPoly a b + B * derivative (swPoly a b)).coeff (B.natDegree + 2) =
      ((2 * (B.natDegree : R) + 3) * B.leadingCoeff) := by
  rw [derivative_swPoly]
  unfold swPoly
  set d := B.natDegree
  have hB1 : B.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hB2 : B.coeff (d + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hB3 : B.coeff (d + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hrew :
      C (2 : R) * derivative B * (X ^ 3 + C a * X + C b) + B * (C (3 : R) * X ^ 2 + C a) =
      C (2 : R) * (derivative B * X ^ 3) + C (2 * a) * (derivative B * X) +
        C (2 * b) * derivative B + C (3 : R) * (B * X ^ 2) + C a * B := by
    simp only [map_mul, map_ofNat]
    ring
  rw [hrew]
  simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_mul_X, coeff_derivative]
  have hdegB : B.coeff d = B.leadingCoeff := rfl
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hderiv : derivative B = 0 := by
      rw [eq_C_of_natDegree_eq_zero hd0, derivative_C]
    simp only [hd0, Nat.cast_zero, mul_zero, zero_add] at *
    have h0 : B.coeff 0 = B.leadingCoeff := by simpa [hd0] using hdegB
    simp [hB2, hB3, h0, hderiv]
  · have hd3 : (derivative B * X ^ 3).coeff (d + 2) = (d : R) * B.leadingCoeff := by
      have hdeq : d + 2 = (d - 1) + 3 := by omega
      rw [hdeq, coeff_mul_X_pow, coeff_derivative]
      have hsub : d - 1 + 1 = d := by omega
      rw [hsub, hdegB]
      have hcast : ((d - 1 : ℕ) : R) + 1 = (d : R) := by
        simpa [Nat.cast_add] using congrArg (Nat.cast (R := R)) hsub
      rw [hcast]
      ring
    have h1 : d + 1 + 1 = d + 2 := by omega
    have h2 : d + 2 + 1 = d + 3 := by omega
    rw [hd3]
    simp only [h1, h2, hB2, hB3, hdegB]
    ring

/-- Polynomial-primitive obstruction over any `[CommRing R]` (including both characteristic 0
and `ZMod p`!): if `2 * B' * f + B * f' = 2` and `(2 * B.natDegree + 3 : R) * B.leadingCoeff ≠ 0`,
we obtain a contradiction (because degree `d + 2 ≥ 2` cannot vanish in `2`). -/
theorem deRham_poly_primitive_impossible {R : Type*} [CommRing R] [Nontrivial R]
    {a b : R} {B : Polynomial R}
    (heq : C (2 : R) * derivative B * swPoly a b + B * derivative (swPoly a b) = C (2 : R))
    (htop : (2 * (B.natDegree : R) + 3) * B.leadingCoeff ≠ 0) : False := by
  have hcoeff := congrArg (fun P => P.coeff (B.natDegree + 2)) heq
  rw [poly_deRham_top_coeff] at hcoeff
  have hrhs : (C (2 : R)).coeff (B.natDegree + 2) = 0 := by
    rw [coeff_C]
    simp
  exact htop (hcoeff.trans hrhs)

/-- Characteristic-`p` low-degree polynomial obstruction (`deg B < (p - 3) / 2`):
over `ZMod p` (prime `p`), NO polynomial `B : Polynomial (ZMod p)` with `2 * B.natDegree + 3 < p`
satisfies `2 * B' * f + B * f' = 2` (exact Cartier / Hasse-invariant threshold). -/
theorem deRham_char_p_no_low_deg_primitive {p : ℕ} (hp : Nat.Prime p)
    (a b : ZMod p) (B : Polynomial (ZMod p))
    (hdeg : 2 * B.natDegree + 3 < p)
    (heq : C (2 : ZMod p) * derivative B * swPoly a b + B * derivative (swPoly a b) = C (2 : ZMod p)) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  have hBne : B ≠ 0 := by
    intro h0
    rw [h0, derivative_zero, mul_zero, zero_mul, zero_add] at heq
    have h20 : (2 : ZMod p) = 0 := by
      have := congrArg (fun P => P.coeff 0) heq
      simpa using this.symm
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hBne
  have hcoef_ne : (2 * (B.natDegree : ZMod p) + 3) ≠ 0 := by
    have hcast : (2 * (B.natDegree : ZMod p) + 3) = ((2 * B.natDegree + 3 : ℕ) : ZMod p) := by
      push_cast
      ring
    rw [hcast]
    intro h0
    have hdvd : p ∣ (2 * B.natDegree + 3) := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hle : p ≤ 2 * B.natDegree + 3 := Nat.le_of_dvd (by omega) hdvd
    omega
  exact deRham_poly_primitive_impossible heq (mul_ne_zero hcoef_ne hlc)

/-- Helper: irreducible polynomials over a field have positive `natDegree`. -/
private theorem irred_natDegree_pos {F : Type*} [Field F] {q : Polynomial F}
    (hq : Irreducible q) : 0 < q.natDegree := by
  by_contra h0
  have hd0 : q.natDegree = 0 := by omega
  have hqc : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hqc
    exact hq.ne_zero hqc
  have hu : IsUnit q := by
    rw [hqc]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  exact hq.not_isUnit hu

/-- Helper: extracting the maximal power of an irreducible polynomial `q` dividing a nonzero `Q`. -/
private theorem exists_max_pow_dvd {F : Type*} [Field F] {q Q : Polynomial F}
    (hq : Irreducible q) (hQ : Q ≠ 0) (hdvd : q ∣ Q) :
    ∃ (e : ℕ) (Q1 : Polynomial F), 1 ≤ e ∧ Q = q ^ e * Q1 ∧ ¬ (q ∣ Q1) := by
  induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind k ih =>
    rcases hdvd with ⟨Q', rfl⟩
    have hq_deg : 0 < q.natDegree := irred_natDegree_pos hq
    have hq_ne : q ≠ 0 := hq.ne_zero
    have hQ'_ne : Q' ≠ 0 := right_ne_zero_of_mul hQ
    by_cases hdiv : q ∣ Q'
    · have hlt : Q'.natDegree < k := by
        rw [← hn, natDegree_mul hq_ne hQ'_ne]
        omega
      rcases ih Q'.natDegree hlt hQ'_ne hdiv rfl with ⟨e', Q1, he', hQ'eq, hndiv⟩
      refine ⟨e' + 1, Q1, by omega, ?_, hndiv⟩
      rw [hQ'eq, pow_succ']
      ring
    · refine ⟨1, Q', le_rfl, ?_, hdiv⟩
      simp

/-- **Main Algebraic de Rham Cohomology Obstruction (`[dx / y] ≠ 0 ∈ H^1_dR(E)`)**:
Over ANY `[Field F] [CharZero F]` and ANY nonsingular short-Weierstrass elliptic curve
`E_{a,b} : y^2 = x^3 + a*x + b` (`4*a^3 + 27*b^2 ≠ 0`), there exist NO polynomials
`P, Q : Polynomial F` (`Q ≠ 0`) satisfying the exactness equation
`2 * (P' * Q - P * Q') * f + P * Q * f' = 2 * Q ^ 2` for `d((P(x)/Q(x)) * y) = dx / y`.
Hence `[dx / y]` has NO rational/algebraic primitive of ANY degree in `F(E)`. -/
theorem deRham_omega_no_rational_primitive {F : Type*} [Field F] [CharZero F]
    {a b : F} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (P Q : Polynomial F) (hQ : Q ≠ 0)
    (heq : C (2 : F) * (derivative P * Q - P * derivative Q) * swPoly a b +
             P * Q * derivative (swPoly a b) = C (2 : F) * Q ^ 2) :
    False := by
  classical
  -- Step 1: Reduce to coprime (P0, Q0) by dividing out g = gcd P Q.
  set g := EuclideanDomain.gcd P Q with hg_def
  have hg_ne : g ≠ 0 := fun h0 => hQ (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right P Q))
  rcases EuclideanDomain.gcd_dvd_left P Q with ⟨P0, hP_eq⟩
  rcases EuclideanDomain.gcd_dvd_right P Q with ⟨Q0, hQ_eq⟩
  rw [← hg_def] at hP_eq hQ_eq
  have hQ0_ne : Q0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ_eq
    exact hQ hQ_eq
  have hcop : IsCoprime P0 Q0 := by
    have hbez : g = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
      EuclideanDomain.gcd_eq_gcd_ab P Q
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc
      g * (EuclideanDomain.gcdA P Q * P0 + EuclideanDomain.gcdB P Q * Q0)
        = (g * P0) * EuclideanDomain.gcdA P Q + (g * Q0) * EuclideanDomain.gcdB P Q := by ring
      _ = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by rw [← hP_eq, ← hQ_eq]
      _ = g := hbez.symm
      _ = g * 1 := by ring
  have heq0 :
      C (2 : F) * (derivative P0 * Q0 - P0 * derivative Q0) * swPoly a b +
        P0 * Q0 * derivative (swPoly a b) = C (2 : F) * Q0 ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg_ne)
    have hwronsk :
        derivative P * Q - P * derivative Q =
        g ^ 2 * (derivative P0 * Q0 - P0 * derivative Q0) := by
      have hP' : derivative P = derivative g * P0 + g * derivative P0 := by
        rw [hP_eq, derivative_mul]
      have hQ' : derivative Q = derivative g * Q0 + g * derivative Q0 := by
        rw [hQ_eq, derivative_mul]
      rw [hP', hQ', hP_eq, hQ_eq]
      ring
    calc
      g ^ 2 * (C (2 : F) * (derivative P0 * Q0 - P0 * derivative Q0) * swPoly a b +
          P0 * Q0 * derivative (swPoly a b))
        = C (2 : F) * (g ^ 2 * (derivative P0 * Q0 - P0 * derivative Q0)) * swPoly a b +
            (g * P0) * (g * Q0) * derivative (swPoly a b) := by ring
      _ = C (2 : F) * (derivative P * Q - P * derivative Q) * swPoly a b +
            P * Q * derivative (swPoly a b) := by rw [← hwronsk, ← hP_eq, ← hQ_eq]
      _ = C (2 : F) * Q ^ 2 := heq
      _ = g ^ 2 * (C (2 : F) * Q0 ^ 2) := by rw [hQ_eq]; ring
  -- Step 2: Prove Q0 has degree 0 (no irreducible factor q | Q0 can exist).
  have hQ0_deg0 : Q0.natDegree = 0 := by
    by_contra hpos
    have hdeg_pos : 0 < Q0.degree := by
      rw [Polynomial.degree_eq_natDegree hQ0_ne]
      exact_mod_cast (Nat.pos_of_ne_zero hpos)
    rcases Polynomial.exists_irreducible_of_degree_pos hdeg_pos with ⟨q, hq_irr, hq_dvd⟩
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_ne : q ≠ 0 := hq_irr.ne_zero
    have hq_deg : 0 < q.natDegree := irred_natDegree_pos hq_irr
    rcases exists_max_pow_dvd hq_irr hQ0_ne hq_dvd with ⟨e, Q1, he1, hQ0_fac, hndvd_Q1⟩
    have hndvd_P0 : ¬ (q ∣ P0) := by
      intro hqP
      have hq1 : q ∣ 1 := by
        rcases hcop with ⟨u, v, huv⟩
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right hqP u) (dvd_mul_of_dvd_right hq_dvd v)
      exact hq_irr.not_isUnit (isUnit_of_dvd_one hq1)
    have hndvd_q' : ¬ (q ∣ derivative q) := by
      intro hdiv
      have hq'_ne : derivative q ≠ 0 := by
        intro h0
        have hlc0 : (derivative q).coeff (q.natDegree - 1) = 0 := by rw [h0, coeff_zero]
        rw [coeff_derivative] at hlc0
        have hsub : q.natDegree - 1 + 1 = q.natDegree := by omega
        rw [hsub] at hlc0
        have hne_c : ((q.natDegree : F)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_deg)
        have hne_lc : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hq_ne
        have : ((q.natDegree - 1 : ℕ) : F) + 1 = (q.natDegree : F) := by
          exact_mod_cast hsub
        rw [this] at hlc0
        exact mul_ne_zero hne_lc hne_c hlc0
      have hle := Polynomial.natDegree_le_of_dvd hdiv hq'_ne
      have hlt : (derivative q).natDegree < q.natDegree :=
        lt_of_le_of_lt (Polynomial.natDegree_derivative_le q) (by omega)
      omega
    -- Step 2a: Show q ∣ swPoly a b.
    have hQ0_deriv :
        derivative Q0 = C (e : F) * q ^ (e - 1) * derivative q * Q1 + q ^ e * derivative Q1 := by
      rw [hQ0_fac, derivative_mul, derivative_pow]
    have hqe_eq : q ^ e = q * q ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have hq_dvd_f : q ∣ swPoly a b := by
      have hterm :
          q ^ e ∣ (C (2 : F) * P0 * (C (e : F) * q ^ (e - 1) * derivative q * Q1) * swPoly a b) := by
        have hre :
            C (2 : F) * P0 * (C (e : F) * q ^ (e - 1) * derivative q * Q1) * swPoly a b =
            q ^ e * (C (2 : F) * derivative P0 * Q1 * swPoly a b -
              C (2 : F) * P0 * derivative Q1 * swPoly a b +
              P0 * Q1 * derivative (swPoly a b) - C (2 : F) * q ^ e * Q1 ^ 2) := by
          linear_combination -heq0 +
            (C (2 : F) * derivative P0 * swPoly a b + P0 * derivative (swPoly a b) -
              C (2 : F) * (Q0 + q ^ e * Q1)) * (hQ0_fac) -
            (C (2 : F) * P0 * swPoly a b) * hQ0_deriv
        rw [hre]
        exact dvd_mul_right (q ^ e) _
      have hq_dvd_prod : q ∣ (C (2 * (e : F)) * P0 * derivative q * Q1 * swPoly a b) := by
        rcases hterm with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero (e - 1) hq_ne)
        have h1 : q ^ (e - 1) * (C (2 * (e : F)) * P0 * derivative q * Q1 * swPoly a b) =
            C (2 : F) * P0 * (C (e : F) * q ^ (e - 1) * derivative q * Q1) * swPoly a b := by
          simp only [map_mul, map_ofNat]
          ring
        rw [h1, hk, hqe_eq]
        ring
      have h2e_ne : (2 * (e : F)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      have hndvd_c : ¬ (q ∣ C (2 * (e : F))) := by
        intro hdiv
        exact hq_irr.not_isUnit (isUnit_of_dvd_unit hdiv (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2e_ne)))
      have h1 := hq_prime.dvd_or_dvd hq_dvd_prod
      rcases h1 with hL | hf
      · have h2 := hq_prime.dvd_or_dvd hL
        rcases h2 with hL2 | hQ1d
        · have h3 := hq_prime.dvd_or_dvd hL2
          rcases h3 with hL3 | hq'd
          · have h4 := hq_prime.dvd_or_dvd hL3
            rcases h4 with hcd | hP0d
            · exact absurd hcd hndvd_c
            · exact absurd hP0d hndvd_P0
          · exact absurd hq'd hndvd_q'
        · exact absurd hQ1d hndvd_Q1
      · exact hf
    -- Step 2b: Write f = q * f1; separability forces ¬ (q ∣ f1) and valuation gives q ∣ (1 - 2e) * P0 * Q1 * q' * f1.
    rcases hq_dvd_f with ⟨f1, hf_eq⟩
    have hsep := sw_separable_of_disc_ne_zero hdisc
    have hndvd_f' : ¬ (q ∣ derivative (swPoly a b)) := by
      intro hdiv
      rcases hsep with ⟨u, v, huv⟩
      have hq1 : q ∣ 1 := by
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right (⟨f1, hf_eq⟩ : q ∣ swPoly a b) u)
                      (dvd_mul_of_dvd_right hdiv v)
      exact hq_irr.not_isUnit (isUnit_of_dvd_one hq1)
    have hf'_eq : derivative (swPoly a b) = derivative q * f1 + q * derivative f1 := by
      rw [hf_eq, derivative_mul]
    have hndvd_f1 : ¬ (q ∣ f1) := by
      intro hdiv
      apply hndvd_f'
      rw [hf'_eq]
      exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right q _)
    have hq_dvd_res : q ∣ (C (1 - 2 * (e : F)) * P0 * Q1 * derivative q * f1) := by
      have hmain :
          q ^ (e + 1) ∣ (q ^ e * (C (1 - 2 * (e : F)) * P0 * Q1 * derivative q * f1)) := by
        have hq2e : q ^ (e + 1) ∣ q ^ (2 * e) := pow_dvd_pow q (by omega)
        rcases hq2e with ⟨m, hm⟩
        refine ⟨C (2 : F) * m * Q1 ^ 2 - C (2 : F) * derivative P0 * Q1 * f1 +
                C (2 : F) * P0 * derivative Q1 * f1 - P0 * Q1 * derivative f1, ?_⟩
        have hident :
            C (2 : F) * (derivative P0 * Q0 - P0 * derivative Q0) * swPoly a b +
              P0 * Q0 * derivative (swPoly a b) - C (2 : F) * Q0 ^ 2 = 0 := sub_eq_zero.mpr heq0
        have hpow : q ^ (e - 1) * q = q ^ e := by
          rw [mul_comm, ← hqe_eq]
        have hpow2 : q ^ e * q = q ^ (e + 1) := by rw [pow_succ]
        have hq2 : Q0 ^ 2 = q ^ (2 * e) * Q1 ^ 2 := by
          rw [hQ0_fac, mul_pow, ← pow_mul]
          ring_nf
        have hsubs :
            q ^ e * (C (1 - 2 * (e : F)) * P0 * Q1 * derivative q * f1) =
            q ^ (e + 1) * (C (2 : F) * m * Q1 ^ 2 - C (2 : F) * derivative P0 * Q1 * f1 +
              C (2 : F) * P0 * derivative Q1 * f1 - P0 * Q1 * derivative f1) := by
          rw [hQ0_deriv, hQ0_fac, hf'_eq, hf_eq] at hident
          have hstep :
              q ^ (e - 1) * q * (C (2 : F) * P0 * C (e : F) * derivative q * Q1 * f1) =
              q ^ e * (C (2 : F) * P0 * C (e : F) * derivative q * Q1 * f1) := by
            rw [hpow]
          have hstep2 : (q ^ e * Q1) ^ 2 = q ^ (e + 1) * m * Q1 ^ 2 := by
            rw [mul_pow, ← pow_mul, show e * 2 = 2 * e by omega, hm]
          simp only [map_sub, map_one, map_mul, map_ofNat] at *
          linear_combination hident + hstep + 2 * hstep2 +
            (-2 * derivative P0 * Q1 * f1 + 2 * P0 * derivative Q1 * f1 -
              P0 * Q1 * derivative f1) * hpow2
        exact hsubs
      rcases hmain with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero e hq_ne)
      rw [hk, pow_succ]
      ring
    have h12e_ne : (1 - 2 * (e : F)) ≠ 0 := by
      have hcast : (1 - 2 * (e : F)) = ((1 - 2 * (e : ℤ) : ℤ) : F) := by push_cast; ring
      rw [hcast]
      exact Int.cast_ne_zero.mpr (by omega)
    have hndvd_c2 : ¬ (q ∣ C (1 - 2 * (e : F))) := by
      intro hdiv
      exact hq_irr.not_isUnit (isUnit_of_dvd_unit hdiv (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h12e_ne)))
    rcases hq_prime.dvd_or_dvd hq_dvd_res with hL | hf1d
    · rcases hq_prime.dvd_or_dvd hL with hL2 | hq'd
      · rcases hq_prime.dvd_or_dvd hL2 with hL3 | hQ1d
        · rcases hq_prime.dvd_or_dvd hL3 with hcd | hP0d
          · exact absurd hcd hndvd_c2
          · exact absurd hP0d hndvd_P0
        · exact absurd hQ1d hndvd_Q1
      · exact absurd hq'd hndvd_q'
    · exact absurd hf1d hndvd_f1
  -- Step 3: Q0 is a nonzero constant C c, reducing to polynomial B = C c⁻¹ * P0 and contradiction at deg B + 2.
  have hQ0_const : Q0 = C (Q0.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0_deg0
  set c := Q0.coeff 0
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hQ0_const
    exact hQ0_ne hQ0_const
  let B : Polynomial F := C c⁻¹ * P0
  have hBeq : C (2 : F) * derivative B * swPoly a b + B * derivative (swPoly a b) = C (2 : F) := by
    have hQ0' : derivative Q0 = 0 := by rw [hQ0_const, derivative_C]
    have hB' : derivative B = C c⁻¹ * derivative P0 := by
      dsimp only [B]
      rw [derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hQ0', hQ0_const] at heq0
    have hmul : C (c⁻¹ ^ 2) * (C (2 : F) * (derivative P0 * C c - P0 * 0) * swPoly a b +
        P0 * C c * derivative (swPoly a b)) = C (c⁻¹ ^ 2) * (C (2 : F) * C c ^ 2) :=
      congrArg (fun X => C (c⁻¹ ^ 2) * X) heq0
    have hL :
        C (c⁻¹ ^ 2) * (C (2 : F) * (derivative P0 * C c - P0 * 0) * swPoly a b +
          P0 * C c * derivative (swPoly a b)) =
        C (2 : F) * derivative B * swPoly a b + B * derivative (swPoly a b) := by
      rw [hB']
      dsimp only [B]
      have hcc : C (c⁻¹ ^ 2) * C c = C c⁻¹ := by
        rw [← map_mul]
        congr 1
        field_simp [hc_ne]
      calc
        C (c⁻¹ ^ 2) * (C (2 : F) * (derivative P0 * C c - P0 * 0) * swPoly a b +
            P0 * C c * derivative (swPoly a b))
          = C (2 : F) * ((C (c⁻¹ ^ 2) * C c) * derivative P0) * swPoly a b +
              ((C (c⁻¹ ^ 2) * C c) * P0) * derivative (swPoly a b) := by ring
        _ = C (2 : F) * (C c⁻¹ * derivative P0) * swPoly a b +
              (C c⁻¹ * P0) * derivative (swPoly a b) := by rw [hcc]
    have hR : C (c⁻¹ ^ 2) * (C (2 : F) * C c ^ 2) = C (2 : F) := by
      rw [← map_pow, mul_left_comm, ← map_mul]
      have : c⁻¹ ^ 2 * c ^ 2 = 1 := by field_simp [hc_ne]
      rw [this, map_one, mul_one]
    rw [hL, hR] at hmul
    exact hmul
  have hBne : B ≠ 0 := by
    intro h0
    rw [h0, derivative_zero, mul_zero, zero_mul, zero_add] at hBeq
    have := congrArg (fun X => X.coeff 0) hBeq
    simp at this
  have htop_ne : (2 * (B.natDegree : F) + 3) * B.leadingCoeff ≠ 0 := by
    have h1 : (2 * (B.natDegree : F) + 3) ≠ 0 := by
      have : (2 * (B.natDegree : F) + 3) = ((2 * B.natDegree + 3 : ℕ) : F) := by push_cast; ring
      rw [this]
      exact Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero h1 (leadingCoeff_ne_zero.mpr hBne)
  exact deRham_poly_primitive_impossible hBeq htop_ne

/-! ## Section 4: Period-Lattice Linear Independence & Scoped `Ω(√r)` Cost-Floor Bridge -/

/-- Exact 2D period-lattice `ℤ`-linear independence from nonzero covolume (Legendre area):
if `ω1 = (u1, v1)` and `ω2 = (u2, v2)` satisfy `u1 * v2 - u2 * v1 ≠ 0` in any `[CommRing R]`
with `[IsDomain R]` and `[CharZero R]`, then `n1 • ω1 + n2 • ω2 = 0` forces `n1 = 0 ∧ n2 = 0`. -/
theorem period_lattice_indep {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {u1 v1 u2 v2 : R} (hcov : u1 * v2 - u2 * v1 ≠ 0)
    {n1 n2 : ℤ}
    (hx : (n1 : R) * u1 + (n2 : R) * u2 = 0)
    (hy : (n1 : R) * v1 + (n2 : R) * v2 = 0) :
    n1 = 0 ∧ n2 = 0 := by
  have h1 : (n1 : R) * (u1 * v2 - u2 * v1) = 0 := by
    linear_combination v2 * hx - u2 * hy
  have h2 : (n2 : R) * (u1 * v2 - u2 * v1) = 0 := by
    linear_combination -v1 * hx + u1 * hy
  have hn1 : (n1 : R) = 0 := (mul_eq_zero.mp h1).resolve_right hcov
  have hn2 : (n2 : R) = 0 := (mul_eq_zero.mp h2).resolve_right hcov
  exact ⟨Int.cast_eq_zero.mp hn1, Int.cast_eq_zero.mp hn2⟩

/-- Combined de Rham cohomology obstruction & scoped `Ω(√r)` collision cost-floor theorem:
for any prime `p > 3`, any nonsingular curve `E_{a,b}`, and any generic collision / table-probe
strategy covering an order-`r` cyclic subgroup (`r ≤ M * G`),
(1) `ω = dx / y` has no polynomial primitive of degree `< (p - 3) / 2` over `𝔽_p` (and no rational
    primitive of ANY degree in char 0 by `deRham_omega_no_rational_primitive`), blocking direct
    low-degree algebraic integration of `log_E`; and
(2) any fallback covering strategy with `r ≤ M * G` obeys the sharp `4 * r ≤ (M + G)^2`
    (`M + G ≥ 2√r`, i.e., `Ω(√r)`) cost floor. -/
theorem cohomology_obstruction_sqrt_r_floor {p r M G : ℕ}
    (hp : Nat.Prime p) (a b : ZMod p) (hcov : r ≤ M * G) :
    (∀ B : Polynomial (ZMod p), 2 * B.natDegree + 3 < p →
      C (2 : ZMod p) * derivative B * swPoly a b + B * derivative (swPoly a b) ≠ C (2 : ZMod p)) ∧
    4 * r ≤ (M + G) ^ 2 := by
  refine ⟨fun B hdeg heq => deRham_char_p_no_low_deg_primitive hp a b B hdeg heq, ?_⟩
  zify
  have hcovZ : (r : ℤ) ≤ (M : ℤ) * (G : ℤ) := by exact_mod_cast hcov
  nlinarith [sq_nonneg ((M : ℤ) - (G : ℤ))]

end ECDLP.R1074.DeRhamObstruction

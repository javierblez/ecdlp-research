import Mathlib

/-!
# Pocklington (1914) Partial-Factorization Primality Theorem +
# Jacobi Quartic (2003) & Twisted Hessian (BKL 2015) Elliptic-Curve Addition Laws in Lean 4 + Mathlib

Self-contained machine-checked formalization of a classical `N - 1` primality theorem and two
alternative complete/unified elliptic-curve models:

1. **Pocklington (1914) Partial-Factorization Primality Theorem**:
   - **Full Pocklington `N - 1` Primality Theorem (`pocklington_primality_theorem`)**:
     for `n ≥ 2` and a positive factored divisor `F ∣ (n - 1)` with `n < (F + 1) ^ 2`:
     if for every prime `q ∣ F` there exists `a : ZMod n` satisfying `a ^ (n - 1) = 1` and
     `IsUnit (a ^ ((n - 1) / q) - 1)` (i.e. `gcd(a^((n-1)/q) - 1, n) = 1`), then **`Nat.Prime n`**!

2. **Jacobi Quartic Elliptic Curves (`y^2 = x^4 + 2*a*x^2 + 1`, Billet-Joye 2003)**:
   - **Unified Addition Curve Closure (`jacobi_quartic_add_on_curve`)**:
     over ANY field `F`, for ANY two points `(x1, y1)` and `(x2, y2)` on `y^2 = x^4 + 2*a*x^2 + 1`
     with `1 - x1^2 * x2^2 ≠ 0`, their unified sum `(x3, y3)` lies on `y3^2 = x3^4 + 2*a*x3^2 + 1`!
   - **Identity `(0, 1)` & Negation `(-x, y)` (`jacobi_quartic_identity_and_neg`)**:
     adding `(0, 1)` leaves `(x, y)` fixed, and `(-x, y)` lies on the curve and adds to `(0, 1)`!

3. **Twisted Hessian Elliptic Curves (`a * X^3 + Y^3 + Z^3 = d * X * Y * Z`, BKL AFRICACRYPT 2015)**:
   - **Complete Rotated Projective Addition Closure (`twisted_hessian_rotated_add_on_curve`)**:
     over ANY `[CommRing R]` (zero divisions, arbitrary characteristic!), Bernstein-Kohel-Lange's
     rotated addition `(X1*Z1*Z2^2 - X2*Y1^2*Y2, Y1*Z1*Y2^2 - a*X1^2*X2*Z2, a*X1*X2^2*Y1 - Z1^2*Y2*Z2)`
     preserves `a * X^3 + Y^3 + Z^3 = d * X * Y * Z` identically!
   - **Projective Identity `(0 : -1 : 1)` & Negation `(X : Z : Y)` (`twisted_hessian_id_and_neg`)**:
     adding `(0, -1, 1)` scales `(X, Y, Z)` by `Z`, and swapping `(Y, Z)` preserves the curve equation!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace PocklingtonJacobiHessian

/-! ### Section 1: Pocklington (1914) Partial-Factorization Primality Theorem -/

/-- **Pocklington's Primality Theorem (1914)**:
    let `n ≥ 2` and `F ∣ (n - 1)` with `0 < F` and `n < (F + 1) * (F + 1)`.
    If for every prime `q ∣ F` there exists `a : ZMod n` with `a ^ (n - 1) = 1` and
    `IsUnit (a ^ ((n - 1) / q) - 1)`, then **`Nat.Prime n`**! -/
theorem pocklington_primality_theorem (n F : ℕ) (hn : 2 ≤ n) (hFpos : 0 < F)
    (hFdvd : F ∣ n - 1) (hFbound : n < (F + 1) * (F + 1))
    (hwit : ∀ q : ℕ, Nat.Prime q → q ∣ F →
      ∃ a : ZMod n, a ^ (n - 1) = 1 ∧ IsUnit (a ^ ((n - 1) / q) - 1)) :
    Nat.Prime n := by
  by_cases hn2 : n = 2
  · subst hn2; exact Nat.prime_two
  have hn_ge3 : 3 ≤ n := by omega
  have hn1_ne0 : n - 1 ≠ 0 := by omega
  have hprime_bound : ∀ p : ℕ, Nat.Prime p → p ∣ n → F + 1 ≤ p := by
    intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    have hpm1_ne0 : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hFdvd_pm1 : F ∣ p - 1 := by
      rw [← Nat.factorization_le_iff_dvd hFpos.ne' hpm1_ne0]
      intro q
      by_cases hq : Nat.Prime q
      · by_cases hqF : q ∣ F
        · rcases hwit q hq hqF with ⟨a, ha_full, ha_unit⟩
          let b : ZMod p := ZMod.castHom hdvd (ZMod p) a
          have hb_full : b ^ (n - 1) = 1 := by
            change (ZMod.castHom hdvd (ZMod p) a) ^ (n - 1) = 1
            rw [← map_pow, ha_full, map_one]
          have hb_ne0 : b ≠ 0 := by
            intro hb0
            rw [hb0, zero_pow hn1_ne0] at hb_full
            exact zero_ne_one hb_full
          have hb_sub_unit : IsUnit (b ^ ((n - 1) / q) - 1) := by
            have hmap := ha_unit.map (ZMod.castHom hdvd (ZMod p))
            simpa [b, map_sub, map_pow, map_one] using hmap
          have hb_sub_ne1 : b ^ ((n - 1) / q) ≠ 1 := by
            intro heq
            have h0 : b ^ ((n - 1) / q) - 1 = 0 := sub_eq_zero.mpr heq
            exact hb_sub_unit.ne_zero h0
          have hord_dvd_n1 : orderOf b ∣ n - 1 := orderOf_dvd_of_pow_eq_one hb_full
          have hord_ndvd : ¬ orderOf b ∣ (n - 1) / q := by
            intro hd
            exact hb_sub_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
          have hord_dvd_pm1 : orderOf b ∣ p - 1 :=
            orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb_ne0)
          have hord_ne0 : orderOf b ≠ 0 := by
            intro h0
            rw [h0, zero_dvd_iff] at hord_dvd_n1
            exact hn1_ne0 hord_dvd_n1
          have hqn1 : q ∣ n - 1 := dvd_trans hqF hFdvd
          have hdiv_ne0 : (n - 1) / q ≠ 0 :=
            (Nat.div_pos (Nat.le_of_dvd (by omega) hqn1) hq.pos).ne'
          have hmul_div : q * ((n - 1) / q) = n - 1 := Nat.mul_div_cancel' hqn1
          have hord_le_n1 := (Nat.factorization_le_iff_dvd hord_ne0 hn1_ne0).mpr hord_dvd_n1
          have hord_ge_n1_q : (n - 1).factorization q ≤ (orderOf b).factorization q := by
            by_contra hlt
            push Not at hlt
            apply hord_ndvd
            rw [← Nat.factorization_le_iff_dvd hord_ne0 hdiv_ne0]
            intro r
            have hfac_split : (n - 1).factorization r =
                q.factorization r + ((n - 1) / q).factorization r := by
              conv_lhs => rw [← hmul_div]
              rw [Nat.factorization_mul hq.ne_zero hdiv_ne0, Finsupp.add_apply]
            by_cases hrq : r = q
            · subst hrq
              rw [hq.factorization_self] at hfac_split
              omega
            · have hqr0 : q.factorization r = 0 := by
                by_cases hrp : Nat.Prime r
                · exact Nat.factorization_eq_zero_of_not_dvd fun hrd =>
                    hrq ((hq.eq_one_or_self_of_dvd r hrd).resolve_left hrp.ne_one)
                · exact Nat.factorization_eq_zero_of_not_prime q hrp
              rw [hqr0, zero_add] at hfac_split
              rw [← hfac_split]
              exact hord_le_n1 r
          have hF_le_n1 := (Nat.factorization_le_iff_dvd hFpos.ne' hn1_ne0).mpr hFdvd q
          have hord_le_pm1 := (Nat.factorization_le_iff_dvd hord_ne0 hpm1_ne0).mpr hord_dvd_pm1 q
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hqF]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime F hq]
        exact Nat.zero_le _
    have hFle : F ≤ p - 1 := Nat.le_of_dvd (by omega) hFdvd_pm1
    omega
  by_contra hnotp
  set p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
  have hp_ge : F + 1 ≤ p := hprime_bound p hp hp_dvd
  nlinarith

/-! ### Section 2: Jacobi Quartic Elliptic Curves (`y^2 = x^4 + 2*a*x^2 + 1`) -/

/-- **Jacobi Quartic Unified Addition Curve Closure (Billet-Joye 2003)**:
    over ANY field `F`, for ANY `(x1, y1)` and `(x2, y2)` on `y^2 = x^4 + 2*a*x^2 + 1` with
    `1 - x1^2 * x2^2 ≠ 0`, their unified sum `(x3, y3)` lies on `y3^2 = x3^4 + 2*a*x3^2 + 1`! -/
theorem jacobi_quartic_add_on_curve {F : Type*} [Field F] (a x1 y1 x2 y2 : F)
    (h1 : y1 ^ 2 = x1 ^ 4 + 2 * a * x1 ^ 2 + 1)
    (h2 : y2 ^ 2 = x2 ^ 4 + 2 * a * x2 ^ 2 + 1)
    (hden : 1 - x1 ^ 2 * x2 ^ 2 ≠ 0) :
    let d := 1 - x1 ^ 2 * x2 ^ 2
    let x3 := (x1 * y2 + y1 * x2) / d
    let y3 := ((1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) / d ^ 2
    y3 ^ 2 = x3 ^ 4 + 2 * a * x3 ^ 2 + 1 := by
  intro d x3 y3
  dsimp only [x3, y3, d]
  have hd : 1 - x1 ^ 2 * x2 ^ 2 ≠ 0 := hden
  have hnum :
      ((1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) ^ 2 =
        (x1 * y2 + y1 * x2) ^ 4 + 2 * a * (x1 * y2 + y1 * x2) ^ 2 * (1 - x1 ^ 2 * x2 ^ 2) ^ 2 +
          (1 - x1 ^ 2 * x2 ^ 2) ^ 4 := by
    apply sub_eq_zero.mp
    have hdecomp :
        ((1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) ^ 2 -
          ((x1 * y2 + y1 * x2) ^ 4 + 2 * a * (x1 * y2 + y1 * x2) ^ 2 * (1 - x1 ^ 2 * x2 ^ 2) ^ 2 +
            (1 - x1 ^ 2 * x2 ^ 2) ^ 4) =
        (y1 * y2) * (2 * (1 + x1 ^ 2 * x2 ^ 2) *
            ((1 + x1 ^ 2 * x2 ^ 2) * (2 * a * x1 * x2) + 2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) -
            4 * x1 ^ 3 * x2 * y2 ^ 2 - 4 * x1 * x2 ^ 3 * y1 ^ 2 -
            4 * a * x1 * x2 * (1 - x1 ^ 2 * x2 ^ 2) ^ 2) +
        ((1 + x1 ^ 2 * x2 ^ 2) ^ 2 * y1 ^ 2 * y2 ^ 2 +
          ((1 + x1 ^ 2 * x2 ^ 2) * (2 * a * x1 * x2) + 2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)) ^ 2 -
          x1 ^ 4 * (y2 ^ 2) ^ 2 - 6 * x1 ^ 2 * x2 ^ 2 * y1 ^ 2 * y2 ^ 2 - x2 ^ 4 * (y1 ^ 2) ^ 2 -
          2 * a * (x1 ^ 2 * y2 ^ 2 + x2 ^ 2 * y1 ^ 2) * (1 - x1 ^ 2 * x2 ^ 2) ^ 2 -
          (1 - x1 ^ 2 * x2 ^ 2) ^ 4) := by ring
    rw [hdecomp, h1, h2]
    ring
  field_simp [hd]
  linear_combination hnum

/-- **Jacobi Quartic Identity `(0, 1)` & Inverse `(-x, y)`**:
    adding `(0, 1)` is the exact identity, and `(-x, y)` lies on the curve with
    `(x, y) + (-x, y) = (0, 1)` whenever `1 - x^4 ≠ 0`! -/
theorem jacobi_quartic_identity_and_neg {F : Type*} [Field F] (a x y : F)
    (h : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) (hden : 1 - x ^ 4 ≠ 0) :
    let d0 := 1 - x ^ 2 * (0 : F) ^ 2
    ((x * 1 + y * 0) / d0 = x ∧
     ((1 + x ^ 2 * 0 ^ 2) * (y * 1 + 2 * a * x * 0) + 2 * x * 0 * (x ^ 2 + 0 ^ 2)) / d0 ^ 2 = y) ∧
    (y ^ 2 = (-x) ^ 4 + 2 * a * (-x) ^ 2 + 1) ∧
    ((x * y + y * (-x)) / (1 - x ^ 2 * (-x) ^ 2) = 0 ∧
     ((1 + x ^ 2 * (-x) ^ 2) * (y * y + 2 * a * x * (-x)) + 2 * x * (-x) * (x ^ 2 + (-x) ^ 2)) /
       (1 - x ^ 2 * (-x) ^ 2) ^ 2 = 1) := by
  refine ⟨⟨by simp, by simp⟩, by rw [h]; ring, ⟨by rw [mul_neg, mul_comm y x, add_neg_cancel, zero_div], ?_⟩⟩
  have hd : 1 - x ^ 2 * (-x) ^ 2 ≠ 0 := by
    have : 1 - x ^ 2 * (-x) ^ 2 = 1 - x ^ 4 := by ring
    rw [this]; exact hden
  field_simp [hd]
  rw [h]
  ring

/-! ### Section 3: Twisted Hessian Elliptic Curves (`a * X^3 + Y^3 + Z^3 = d * X * Y * Z`, BKL 2015) -/

/-- **Bernstein-Kohel-Lange (AFRICACRYPT 2015) Complete Rotated Twisted Hessian Addition Closure**:
    over ANY commutative ring `R` (zero divisions, arbitrary characteristic!), if `(X1, Y1, Z1)`
    and `(X2, Y2, Z2)` lie on `a * X^3 + Y^3 + Z^3 = d * X * Y * Z`, then their rotated sum
    `X3 = X1*Z1*Z2^2 - X2*Y1^2*Y2`, `Y3 = Y1*Z1*Y2^2 - a*X1^2*X2*Z2`, `Z3 = a*X1*X2^2*Y1 - Z1^2*Y2*Z2`
    SATISFIES **`a * X3^3 + Y3^3 + Z3^3 = d * X3 * Y3 * Z3`** identically! -/
theorem twisted_hessian_rotated_add_on_curve {R : Type*} [CommRing R]
    (a d X1 Y1 Z1 X2 Y2 Z2 : R)
    (h1 : a * X1 ^ 3 + Y1 ^ 3 + Z1 ^ 3 = d * X1 * Y1 * Z1)
    (h2 : a * X2 ^ 3 + Y2 ^ 3 + Z2 ^ 3 = d * X2 * Y2 * Z2) :
    let X3 := X1 * Z1 * Z2 ^ 2 - X2 * Y1 ^ 2 * Y2
    let Y3 := Y1 * Z1 * Y2 ^ 2 - a * X1 ^ 2 * X2 * Z2
    let Z3 := a * X1 * X2 ^ 2 * Y1 - Z1 ^ 2 * Y2 * Z2
    a * X3 ^ 3 + Y3 ^ 3 + Z3 ^ 3 = d * X3 * Y3 * Z3 := by
  intro X3 Y3 Z3
  dsimp only [X3, Y3, Z3]
  linear_combination
    (-(Z1 ^ 3 * Y2 ^ 3 * Z2 ^ 3 + a ^ 2 * X1 ^ 3 * X2 ^ 3 * Z2 ^ 3 + a * Y1 ^ 3 * X2 ^ 3 * Y2 ^ 3) +
      3 * a * X1 * Y1 * Z1 * (X2 * Y2 * Z2) ^ 2) * h1 +
    ((a * X1 ^ 3 * Z1 ^ 3 * Z2 ^ 3 + Y1 ^ 3 * Z1 ^ 3 * Y2 ^ 3 + a ^ 2 * X1 ^ 3 * Y1 ^ 3 * X2 ^ 3) -
      3 * a * (X1 * Y1 * Z1) ^ 2 * X2 * Y2 * Z2) * h2

/-- **Twisted Hessian Identity `(0 : -1 : 1)` & Negation `(X : Z : Y)`**:
    adding `(0, -1, 1)` scales `(X, Y, Z)` homogeneously by `Z`, and swapping `(Y, Z)` preserves
    `a * X^3 + Y^3 + Z^3 = d * X * Y * Z`! -/
theorem twisted_hessian_id_and_neg {R : Type*} [CommRing R] (a d X Y Z : R)
    (h : a * X ^ 3 + Y ^ 3 + Z ^ 3 = d * X * Y * Z) :
    (X * Z * (1 : R) ^ 2 - 0 * Y ^ 2 * (-1) = Z * X ∧
     Y * Z * (-1 : R) ^ 2 - a * X ^ 2 * 0 * 1 = Z * Y ∧
     a * X * 0 ^ 2 * Y - Z ^ 2 * (-1) * 1 = Z * Z) ∧
    (a * X ^ 3 + Z ^ 3 + Y ^ 3 = d * X * Z * Y) :=
  ⟨⟨by ring, by ring, by ring⟩, by linear_combination h⟩

end PocklingtonJacobiHessian

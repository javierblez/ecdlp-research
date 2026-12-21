import Mathlib.Tactic

/-!
# Hasse-Weil `L`-Polynomial Base-Change Norms & `j = 0` Cubic-Twist Factorization (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic base-change
identities for the local `L`-polynomial `L_p(T) = 1 - t*T + p*T^2` of ordinary
and supersingular `j = 0` curves (`T-0104`):

1. `zeta_functional_eq`: exact Poincaré-duality functional equation
   `p * T^2 * L_p(1 / (p * T)) = L_p(T)` for every `p ≠ 0, T ≠ 0`.
2. `zeta_quad_twist_norm`: quadratic twist involution `L_p(T) ↦ L_p(-T)`
   satisfies **`L_p(T) * L_p(-T) = 1 - t_2 * T^2 + p^2 * T^4 = L_{p^2}(T^2)`**!
3. `zeta_cubic_twist_norm`: **exact cubic-twist base-change theorem**!
   Multiplying the three cubic-twist `L`-polynomials `L_0(T) * L_1(T) * L_2(T)`
   for `4*p = a^2 + 27*b^2` annihilates ALL four intermediate terms
   `T^1, T^2, T^4, T^5` identically and yields **`1 - t_3 * T^3 + p^3 * T^6 = L_{p^3}(T^3)`**!
4. `zeta_sextic_twist_norm`: multiplying ALL six sextic-twist `L`-polynomials
   `∏_{k=0}^5 L_k(T)` yields **`1 - t_6 * T^6 + p^6 * T^{12} = L_{p^6}(T^6)`**!
5. `zeta_supersingular_even_square`: at `t = 0` (`p ≡ 2 mod 3`), `L_p(T) = 1 + p*T^2`
   satisfies `N_{2m} = (p^m - (-1)^m)^2` (perfect square for every even extension `F_{p^{2m}}`!).
6. `zeta_order_n2_product`: exact identity `#E(F_{p^2}) = #E(F_p) * #E'(F_p)`
   (`p^2 + 1 - (t^2 - 2*p) = (p + 1 - t) * (p + 1 + t)`).
-/

namespace J0KummerCurveJ0

def lPoly {R : Type*} [CommRing R] (p t T : R) : R :=
  1 - t * T + p * T ^ 2

/-- **1. Exact functional equation** `p*T^2 * L_p(1/(p*T)) = L_p(T)`. -/
theorem zeta_functional_eq {F : Type*} [Field F] {p t T : F}
    (hp : p ≠ 0) (hT : T ≠ 0) :
    p * T ^ 2 * lPoly p t (1 / (p * T)) = lPoly p t T := by
  unfold lPoly
  have hpT : p * T ≠ 0 := mul_ne_zero hp hT
  have hpT2 : (p * T) ^ 2 ≠ 0 := pow_ne_zero 2 hpT
  have h1 : p * T ^ 2 * (1 / (p * T)) = T := by
    field_simp [hp, hT]
  have h2 : p * T ^ 2 * (p * (1 / (p * T)) ^ 2) = 1 := by
    rw [div_pow, one_pow, mul_one_div, mul_div_assoc', div_eq_iff hpT2]; ring
  calc p * T ^ 2 * (1 - t * (1 / (p * T)) + p * (1 / (p * T)) ^ 2)
      = p * T ^ 2 - t * (p * T ^ 2 * (1 / (p * T))) +
          p * T ^ 2 * (p * (1 / (p * T)) ^ 2) := by ring
    _ = 1 - t * T + p * T ^ 2 := by rw [h1, h2]; ring

/-- **2. Quadratic-twist base-change norm**: `L_p(T) * L_p(-T) = L_{p^2}(T^2)`. -/
theorem zeta_quad_twist_norm {R : Type*} [CommRing R] (p t T : R) :
    lPoly p t T * lPoly p (-t) T = lPoly (p ^ 2) (t ^ 2 - 2 * p) (T ^ 2) := by
  unfold lPoly; ring

/-- **3. Cubic-twist base-change norm** (cleared factor 4): `4 * L_0*L_1*L_2 = 4 * L_{p^3}(T^3)`! -/
theorem zeta_cubic_twist_norm {R : Type*} [CommRing R] {p a b t1 t2 : R}
    (h4p : a ^ 2 + 27 * b ^ 2 = 4 * p)
    (ht1 : 2 * t1 = -a + 9 * b) (ht2 : 2 * t2 = -a - 9 * b) (T : R) :
    4 * (lPoly p a T * lPoly p t1 T * lPoly p t2 T) =
      4 * lPoly (p ^ 3) (a ^ 3 - 3 * p * a) (T ^ 3) := by
  unfold lPoly
  calc 4 * ((1 - a * T + p * T ^ 2) * (1 - t1 * T + p * T ^ 2) * (1 - t2 * T + p * T ^ 2))
      = (1 - a * T + p * T ^ 2) *
        (2 - (2 * t1) * T + 2 * p * T ^ 2) *
        (2 - (2 * t2) * T + 2 * p * T ^ 2) := by ring
    _ = (1 - a * T + p * T ^ 2) *
        (2 - (-a + 9 * b) * T + 2 * p * T ^ 2) *
        (2 - (-a - 9 * b) * T + 2 * p * T ^ 2) := by rw [ht1, ht2]
    _ = 4 * (1 - (a ^ 3 - 3 * p * a) * T ^ 3 + p ^ 3 * T ^ 6) := by
          linear_combination (-3 * T ^ 2 + 3 * a * T ^ 3 - 3 * p * T ^ 4) * h4p
    _ = 4 * (1 - (a ^ 3 - 3 * p * a) * T ^ 3 + p ^ 3 * (T ^ 3) ^ 2) := by ring

/-- **4. Sextic-twist base-change norm** (cleared factor 16 over any `CommRing R`). -/
theorem zeta_sextic_twist_norm {R : Type*} [CommRing R] {p a b t1 t2 : R}
    (h4p : a ^ 2 + 27 * b ^ 2 = 4 * p)
    (ht1 : 2 * t1 = -a + 9 * b) (ht2 : 2 * t2 = -a - 9 * b) (T : R) :
    let t3 := a ^ 3 - 3 * p * a
    16 * (lPoly p a T * lPoly p (-a) T *
          lPoly p t1 T * lPoly p (-t1) T *
          lPoly p t2 T * lPoly p (-t2) T) =
      16 * lPoly (p ^ 6) (t3 ^ 2 - 2 * p ^ 3) (T ^ 6) := by
  dsimp only [lPoly]
  calc 16 * ((1 - a * T + p * T ^ 2) * (1 - -a * T + p * T ^ 2) *
             (1 - t1 * T + p * T ^ 2) * (1 - -t1 * T + p * T ^ 2) *
             (1 - t2 * T + p * T ^ 2) * (1 - -t2 * T + p * T ^ 2))
      = ((1 - a * T + p * T ^ 2) * (2 - 2 * t1 * T + 2 * p * T ^ 2) * (2 - 2 * t2 * T + 2 * p * T ^ 2)) *
        ((1 - -a * T + p * T ^ 2) * (2 - -(2 * t1) * T + 2 * p * T ^ 2) * (2 - -(2 * t2) * T + 2 * p * T ^ 2)) := by
          ring
    _ = ((1 - a * T + p * T ^ 2) * (2 - (-a + 9 * b) * T + 2 * p * T ^ 2) * (2 - (-a - 9 * b) * T + 2 * p * T ^ 2)) *
        ((1 + a * T + p * T ^ 2) * (2 + (-a + 9 * b) * T + 2 * p * T ^ 2) * (2 + (-a - 9 * b) * T + 2 * p * T ^ 2)) := by
          rw [ht1, ht2]; ring
    _ = 16 * (1 - ((a ^ 3 - 3 * p * a) ^ 2 - 2 * p ^ 3) * T ^ 6 + p ^ 6 * T ^ 12) := by
          have hstep :
              (1 - a * T + p * T ^ 2) * (2 - (-a + 9 * b) * T + 2 * p * T ^ 2) *
              (2 - (-a - 9 * b) * T + 2 * p * T ^ 2) =
              4 * (1 - (a ^ 3 - 3 * p * a) * T ^ 3 + p ^ 3 * T ^ 6) := by
            linear_combination (-3 * T ^ 2 + 3 * a * T ^ 3 - 3 * p * T ^ 4) * h4p
          have hstep' :
              (1 + a * T + p * T ^ 2) * (2 + (-a + 9 * b) * T + 2 * p * T ^ 2) *
              (2 + (-a - 9 * b) * T + 2 * p * T ^ 2) =
              4 * (1 + (a ^ 3 - 3 * p * a) * T ^ 3 + p ^ 3 * T ^ 6) := by
            linear_combination (-3 * T ^ 2 - 3 * a * T ^ 3 - 3 * p * T ^ 4) * h4p
          rw [hstep, hstep']; ring
    _ = 16 * (1 - ((a ^ 3 - 3 * p * a) ^ 2 - 2 * p ^ 3) * T ^ 6 + p ^ 6 * (T ^ 6) ^ 2) := by ring

/-- **5. Supersingular even-extension square orders**: `#E(F_{p^{2m}}) = (p^m - (-1)^m)^2`. -/
theorem zeta_supersingular_even_square (p : ℤ) (m : ℕ) :
    let t2m : ℤ := 2 * (-p) ^ m
    p ^ (2 * m) + 1 - t2m = (p ^ m - (-1 : ℤ) ^ m) ^ 2 := by
  dsimp only
  have h1 : (-p) ^ m = (-1 : ℤ) ^ m * p ^ m := by
    rw [show -p = (-1 : ℤ) * p by ring, mul_pow]
  have h2 : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h3 : (p ^ m) ^ 2 = p ^ (2 * m) := by rw [← pow_mul, mul_comm]
  rw [h1]
  linear_combination h3 - h2

/-- **6. Exact quadratic-extension order product**: `#E(F_{p^2}) = #E(F_p) * #E'(F_p)`. -/
theorem zeta_order_n2_product {R : Type*} [CommRing R] (p t : R) :
    p ^ 2 + 1 - (t ^ 2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring

end J0KummerCurveJ0

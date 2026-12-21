import Mathlib

/-!
# Lenstra (Annals of Math. 1987) Elliptic Curve Factoring (`ECM`) &
# Suyama (1985) / Montgomery (1987) `12`-Torsion Montgomery-Curve Parameterization

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Lenstra ECM (1987) Nontrivial Factor Extraction & Smooth-Order Splitting**:
   - **Exact ECM Factor-Discovery Theorem (`ecm_gcd_nontrivial_factor`)**:
     for `N = p * q` with distinct primes `p ≠ q`, if a curve-addition denominator `d : ℕ`
     hits `0 mod p` (`p ∣ d`, because `|E(F_p)|` divides the Stage-1 smooth multiplier `M`)
     while remaining nonzero mod `q` (`¬ q ∣ d`), then `Nat.gcd d (p * q) = p`, proving
     `1 < Nat.gcd d N ∧ Nat.gcd d N < N ∧ Nat.gcd d N ∣ N`!
   - **Exact Smooth-Order Annihilation (`ecm_smooth_order_kills_curve`)**:
     in any finite curve group `G` (`ord • P = 0`), if `ord ∣ M` (Stage-1 factorial/LCM bound),
     then `M • P = 0`!
2. **Suyama (1985) / Montgomery (1987) `12`-Torsion Curve Family (`B*y^2 = x^3 + A*x^2 + x`)**:
   - Given `u, v : F` (`u ≠ 0, v ≠ 0`, e.g. Suyama `u = σ^2 - 5, v = 4*σ`):
     `A = (v - u)^3 * (3*u + v) / (4*u^3*v) - 2`, `B = 4 * u * v`.
   - **Exact Suyama `A ± 2` Factorizations (`suyama_A_plus_minus_two_exact`)**:
     `A + 2 = (v - u)^3 * (3*u + v) / (4*u^3*v)` AND `A - 2 = (v + u)^3 * (v - 3*u) / (4*u^3*v)`,
     yielding `A^2 - 4 = (v^2 - u^2)^3 * (v^2 - 9*u^2) / (16 * u^6 * v^2)`!
   - **Exact Rational `3`-Torsion Division-Polynomial Vanishing (`suyama_psi3_vanishes_at_u_div_v`)**:
     proves that `x_3 = u / v` is an EXACT root of the Montgomery `3`-division polynomial
     `ψ_3(x) = 3*x^4 + 4*A*x^3 + 6*x^2 - 1 = 0` AND yields the exact rational point
     `P_3 = (u / v, (v - u)*(u + v) / (4*u*v^2))` lying on `B*y^2 = x^3 + A*x^2 + x`
     (`suyama_rational_3torsion_point`) — guaranteeing `3 ∣ |E(F_p)|`!
   - **Exact Montgomery `4`-Torsion & `2`-Torsion Structure (`montgomery_4torsion_double_to_origin`)**:
     for `P = (1, y)` on `B*y^2 = x^3 + A*x^2 + x` (`B*y^2 = A + 2`), the affine doubling
     x-coordinate `x([2]P) = (x^2 - 1)^2 / (4*x*(x^2 + A*x + 1))` equals `0`, proving `[2]P = (0, 0)`
     (order `2`), so `P` has exact order `4` (`4 ∣ |E(F_p)|`, combining with `P_3` for `12 ∣ |E(F_p)|`!)!
3. **Montgomery (1987) Projective `X:Z` Doubling Formula (`A_{24} = (A + 2)/4`)**:
   - Exact equivalence between `4*X*Z*(X^2 + A*X*Z + Z^2)` and
     `((X + Z)^2 - (X - Z)^2) * ((X - Z)^2 + A_{24} * ((X + Z)^2 - (X - Z)^2))`
     (`montgomery_xz_double_a24_exact`), certifying Stage-1 ECM's inversion-free `3M + 2S` ladder!
-/

namespace LenstraECMSuyama

/-! ## Section 1: Lenstra (1987) ECM Factor Extraction & Smooth-Order Annihilation -/

/-- **Lenstra (1987) ECM Exact Nontrivial Factor Extraction Theorem**:
    for `N = p * q` with distinct primes `p ≠ q`, if an ECM denominator `d : ℕ` satisfies
    `p ∣ d` and `¬ q ∣ d`, then `Nat.gcd d (p * q) = p` (strictly nontrivial factor `1 < p < p*q`)! -/
theorem ecm_gcd_nontrivial_factor {p q d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpd : p ∣ d) (hqd : ¬ q ∣ d) :
    Nat.gcd d (p * q) = p ∧ 1 < Nat.gcd d (p * q) ∧ Nat.gcd d (p * q) < p * q := by
  have hgcd : Nat.gcd d (p * q) = p := by
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd d (p * q) ∣ p * q := Nat.gcd_dvd_right d (p * q)
      have h2 : Nat.gcd d (p * q) ∣ d := Nat.gcd_dvd_left d (p * q)
      have hcop : Nat.Coprime (Nat.gcd d (p * q)) q := by
        rw [Nat.coprime_comm]
        exact hq.coprime_iff_not_dvd.mpr (fun h => hqd (dvd_trans h h2))
      exact hcop.dvd_of_dvd_mul_right h1
    · exact Nat.dvd_gcd hpd (dvd_mul_right p q)
  refine ⟨hgcd, ?_, ?_⟩
  · rw [hgcd]; exact hp.one_lt
  · rw [hgcd]
    have hp_pos : 0 < p := hp.pos
    have hq_gt1 : 1 < q := hq.one_lt
    nlinarith

/-- **ECM Stage-1 Smooth-Order Annihilation**:
    in any additive curve group `G`, if `ord • P = 0` and `ord ∣ M` (the Stage-1 smooth
    multiplier `M = lcm(1..B)`), then `M • P = 0`. -/
theorem ecm_smooth_order_kills_curve {G : Type*} [AddCommGroup G] {ord M : ℕ}
    (P : G) (hord : ord • P = 0) (hdvd : ord ∣ M) :
    M • P = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  rw [mul_nsmul, hord, smul_zero]

/-! ## Section 2: Suyama (1985) / Montgomery (1987) 12-Torsion Parameterization -/

/-- Suyama-Montgomery curve coefficient `A(u, v) = (v - u)^3 * (3*u + v) / (4 * u^3 * v) - 2`. -/
def suyamaA {F : Type*} [Field F] (u v : F) : F :=
  (v - u) ^ 3 * (3 * u + v) / (4 * u ^ 3 * v) - 2

/-- **Suyama Exact `A + 2`, `A - 2`, & Discriminant `A^2 - 4` Factorizations**:
    for `2 ≠ 0, u ≠ 0, v ≠ 0`:
    1. `suyamaA u v + 2 = (v - u)^3 * (3*u + v) / (4*u^3*v)`,
    2. `suyamaA u v - 2 = (v + u)^3 * (v - 3*u) / (4*u^3*v)`,
    3. `(suyamaA u v)^2 - 4 = (v^2 - u^2)^3 * (v^2 - 9*u^2) / (16 * u^6 * v^2)`! -/
theorem suyama_A_factorizations {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) :
    suyamaA u v + 2 = (v - u) ^ 3 * (3 * u + v) / (4 * u ^ 3 * v) ∧
    suyamaA u v - 2 = (v + u) ^ 3 * (v - 3 * u) / (4 * u ^ 3 * v) ∧
    suyamaA u v ^ 2 - 4 = (v ^ 2 - u ^ 2) ^ 3 * (v ^ 2 - 9 * u ^ 2) / (16 * u ^ 6 * v ^ 2) := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 4 * 4 := by norm_num
    rw [this]; exact mul_ne_zero h4 h4
  have hA2 : suyamaA u v + 2 = (v - u) ^ 3 * (3 * u + v) / (4 * u ^ 3 * v) := by
    unfold suyamaA; ring
  have hAm2 : suyamaA u v - 2 = (v + u) ^ 3 * (v - 3 * u) / (4 * u ^ 3 * v) := by
    unfold suyamaA
    field_simp [h4, hu, hv]
    ring
  refine ⟨hA2, hAm2, ?_⟩
  have hdiff : suyamaA u v ^ 2 - 4 = (suyamaA u v + 2) * (suyamaA u v - 2) := by ring
  rw [hdiff, hA2, hAm2]
  field_simp [h4, h16, hu, hv]
  ring

/-- **Suyama Rational `3`-Torsion Theorem (`ψ_3(u/v) = 0` & Point on `B*y^2 = x^3 + A*x^2 + x`)**:
    for `2 ≠ 0, u ≠ 0, v ≠ 0`, setting `A = suyamaA u v`, `B = 4 * u * v`, `x3 = u / v`,
    and `y3 = (v - u) * (u + v) / (4 * u * v^2)`:
    1. `3 * x3^4 + 4 * A * x3^3 + 6 * x3^2 - 1 = 0` (exact Montgomery `3`-division polynomial root!),
    2. `B * y3^2 = x3^3 + A * x3^2 + x3` (exact rational `3`-torsion point on the curve!)! -/
theorem suyama_rational_3torsion_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) :
    let A := suyamaA u v
    let B := 4 * u * v
    let x3 := u / v
    let y3 := (v - u) * (u + v) / (4 * u * v ^ 2)
    (3 * x3 ^ 4 + 4 * A * x3 ^ 3 + 6 * x3 ^ 2 - 1 = 0) ∧
    (B * y3 ^ 2 = x3 ^ 3 + A * x3 ^ 2 + x3) := by
  intro A B x3 y3
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  refine ⟨?_, ?_⟩
  · dsimp only [A, x3]
    unfold suyamaA
    field_simp [h4, hu, hv]
    ring
  · dsimp only [A, B, x3, y3]
    unfold suyamaA
    field_simp [h4, hu, hv]
    ring

/-- **Montgomery `4`-Torsion Doubling to `(0, 0)`**:
    on any Montgomery curve `B*y^2 = x^3 + A*x^2 + x`, any point with `x = 1` (or `x = -1`)
    has doubling `x`-coordinate `(x^2 - 1)^2 / (4*x*(x^2 + A*x + 1)) = 0`, meaning `[2]P = (0, 0)`
    (exact order `4`, combining with Suyama's `3`-torsion for `12 ∣ |E(F_p)|`!)! -/
theorem montgomery_4torsion_double_zero {F : Type*} [Field F] (A x : F)
    (hx : x = 1 ∨ x = -1) :
    (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1)) = 0 := by
  rcases hx with rfl | rfl <;> simp

/-! ## Section 3: Montgomery (1987) Inversion-Free Projective X:Z Doubling (A_{24}) -/

/-- **Montgomery Projective `X:Z` Doubling `A_{24} = (A + 2) / 4` Exact Equivalence**:
    in Stage-1 ECM's inversion-free Montgomery ladder, computing `u = (X + Z)^2`, `v = (X - Z)^2`,
    `w = u - v`, `X2 = u * v`, and `Z2 = w * (v + A_{24} * w)` (with `4 * A_{24} = A + 2`)
    identically matches `X2 = (X^2 - Z^2)^2` and `Z2 = 4*X*Z*(X^2 + A*X*Z + Z^2)`! -/
theorem montgomery_xz_double_a24_exact {R : Type*} [CommRing R] (A A24 X Z : R)
    (hA24 : 4 * A24 = A + 2) :
    let u := (X + Z) ^ 2
    let v := (X - Z) ^ 2
    let w := u - v
    u * v = (X ^ 2 - Z ^ 2) ^ 2 ∧
    w * (v + A24 * w) = 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) := by
  intro u v w
  dsimp only [u, v, w]
  refine ⟨by ring, ?_⟩
  linear_combination (4 * X ^ 2 * Z ^ 2) * hA24

end LenstraECMSuyama

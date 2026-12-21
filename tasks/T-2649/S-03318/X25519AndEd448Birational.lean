import Mathlib

/-!
# Curve25519 / Ed25519 (RFC 7748 / RFC 8032) & Curve448 / Ed448 Goldilocks-448:
# Montgomery–Twisted-Edwards Birational Equivalence, Clamping Cofactor Clearing, &
# Solinas/Hamburg Karatsuba Identity in Lean 4 + Mathlib

Self-contained machine-checked formalization of the exact algebraic foundations of IETF
RFC 7748 (X25519 / X448) and RFC 8032 (Ed25519 / Ed448):

1. **RFC 7748 Prime Arithmetic & Clamping Cofactor Annihilation**:
   - Exact Curve25519 prime congruence (`curve25519_prime_mod8`): `(2^255 - 19) % 8 = 5`
     (ensuring `2^((p-1)/4)` is a square root of `-1` in `F_p`) and Goldilocks-448 identity
     `(2^448 - 2^224 - 1 : ℤ) = (2^224)^2 - 2^224 - 1`.
   - **RFC 7748 Clamping Small-Subgroup Annihilation (`rfc7748_clamping_cofactor_clear`)**:
     in any additive abelian group `G`, if cofactor `h ∣ s` (`8 ∣ s` for X25519, `4 ∣ s` for X448)
     and `h • T = 0`, then **`s • (P + T) = s • P`** (exact immunity to small-subgroup injection!).

2. **Exact Montgomery ↔ Twisted-Edwards Birational Equivalence (RFC 7748 §4.1)**:
   - Exact Curve25519/Ed25519 parameter specialization (`ed25519_parameters_exact`):
     for `A = 486662`, `B = -486664` (`486664 ≠ 0`), `(A + 2)/B = -1` and
     `(A - 2)/B = -121665 / 121666`.
   - **Forward Birational Map (`montgomery_to_twisted_edwards_exact`)**:
     `(u, v)` on `B * v^2 = u^3 + A * u^2 + u` (`v ≠ 0`, `u + 1 ≠ 0`, `B ≠ 0`) maps via
     `x = u / v`, `y = (u - 1) / (u + 1)` onto `((A + 2)/B) * x^2 + y^2 = 1 + ((A - 2)/B) * x^2 * y^2`.
   - **Inverse Birational Map (`twisted_edwards_to_montgomery_exact`)**:
     `(x, y)` on `((A + 2)/B) * x^2 + y^2 = 1 + ((A - 2)/B) * x^2 * y^2` (`x ≠ 0`, `1 - y ≠ 0`,
     `B ≠ 0`) maps via `u = (1 + y)/(1 - y)`, `v = (1 + y)/((1 - y)*x)` onto `B * v^2 = u^3 + A * u^2 + u`.
   - **Two-Sided Birational Inverse Identity (`montgomery_edwards_two_sided_inverse`)**:
     exact round-trip inversion in both directions whenever `(2 : F) ≠ 0` and denominators are nonzero!

3. **Hamburg's Ed448 Goldilocks-448 (`φ = 2^224`, `φ^2 = φ + 1`) Karatsuba Multiplication**:
   - **`ed448_goldilocks_karatsuba_exact`**: in ANY commutative ring `R`, `φ^2 = φ + 1` implies
     `(a + b * φ) * (c + d * φ) = (a * c + b * d) + ((a + b) * (c + d) - a * c) * φ`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace X25519Ed448

/-! ### Section 1: RFC 7748 Prime Arithmetic & Clamping Cofactor Clearing -/

/-- **Curve25519 (`2^255 - 19 ≡ 5 mod 8`) & Curve448 Goldilocks (`φ^2 - φ - 1`) Prime Identities**. -/
theorem rfc7748_prime_identities :
    (2 ^ 255 - 19 : ℕ) % 8 = 5 ∧
    (2 ^ 448 - 2 ^ 224 - 1 : ℤ) = (2 ^ 224 : ℤ) ^ 2 - (2 ^ 224 : ℤ) - 1 := by
  constructor
  · norm_num
  · have h448 : (2 : ℤ) ^ 448 = ((2 : ℤ) ^ 224) ^ 2 := by rw [← pow_mul]
    rw [h448]

/-- **RFC 7748 Scalar-Clamping Small-Subgroup Annihilation**:
    in ANY additive abelian group `G`, if the clamped scalar `s` is divisible by the cofactor `h`
    (`h ∣ s`, e.g. `h = 8` for X25519 or `h = 4` for X448) and `T` is any `h`-torsion point
    (`h • T = 0`), then `s • (P + T) = s • P`! -/
theorem rfc7748_clamping_cofactor_clear {G : Type*} [AddCommGroup G]
    (h s : ℕ) (hdvd : h ∣ s) (P T : G) (htors : h • T = 0) :
    s • (P + T) = s • P := by
  rcases hdvd with ⟨k, rfl⟩
  have hT : (h * k) • T = 0 := by
    rw [mul_nsmul, htors, smul_zero]
  rw [smul_add, hT, add_zero]

/-! ### Section 2: Exact Montgomery ↔ Twisted-Edwards Birational Equivalence (RFC 7748 §4.1) -/

/-- **Ed25519 / Curve25519 Exact Parameter Specialization (`a = -1`, `d = -121665 / 121666`)**:
    over ANY field `F` with `(486664 : F) ≠ 0` and `(121666 : F) ≠ 0`, setting `A = 486662` and
    `B = -486664` gives `(A + 2) / B = -1` and `(A - 2) / B = -121665 / 121666`. -/
theorem ed25519_parameters_exact {F : Type*} [Field F]
    (h486 : (486664 : F) ≠ 0) (h121 : (121666 : F) ≠ 0) :
    let A : F := 486662
    let B : F := -486664
    (A + 2) / B = -1 ∧ (A - 2) / B = -(121665 : F) / 121666 := by
  intro A B
  dsimp only [A, B]
  have hB : (-486664 : F) ≠ 0 := neg_ne_zero.mpr h486
  constructor
  · rw [div_eq_iff hB]; ring
  · rw [div_eq_div_iff hB h121]; ring

/-- **Forward Birational Map: Montgomery → Twisted Edwards (`RFC 7748 §4.1`)**:
    for ANY `(u, v)` on the Montgomery curve `B * v^2 = u^3 + A * u^2 + u` with `B ≠ 0`, `v ≠ 0`,
    and `u + 1 ≠ 0`, the point `(x, y) = (u / v, (u - 1) / (u + 1))` lies EXACTLY on the Twisted
    Edwards curve `a * x^2 + y^2 = 1 + d * x^2 * y^2` with `a = (A + 2) / B`, `d = (A - 2) / B`! -/
theorem montgomery_to_twisted_edwards_exact {F : Type*} [Field F]
    (A B u v : F) (hB : B ≠ 0) (hv : v ≠ 0) (hu1 : u + 1 ≠ 0)
    (hmont : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u) :
    let a : F := (A + 2) / B
    let d : F := (A - 2) / B
    let x : F := u / v
    let y : F := (u - 1) / (u + 1)
    a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 := by
  intro a d x y
  dsimp only [a, d, x, y]
  have hdenom : B * v ^ 2 * (u + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB (pow_ne_zero 2 hv)) (pow_ne_zero 2 hu1)
  have hclear : ((A + 2) / B * (u / v) ^ 2 + ((u - 1) / (u + 1)) ^ 2 -
      (1 + (A - 2) / B * (u / v) ^ 2 * ((u - 1) / (u + 1)) ^ 2)) *
      (B * v ^ 2 * (u + 1) ^ 2) = 0 := by
    have h1 : (A + 2) / B * (u / v) ^ 2 * (B * v ^ 2 * (u + 1) ^ 2) =
        (A + 2) * u ^ 2 * (u + 1) ^ 2 := by
      field_simp [hB, hv]
    have h2 : ((u - 1) / (u + 1)) ^ 2 * (B * v ^ 2 * (u + 1) ^ 2) =
        B * v ^ 2 * (u - 1) ^ 2 := by
      field_simp [hu1]
    have h3 : (A - 2) / B * (u / v) ^ 2 * ((u - 1) / (u + 1)) ^ 2 *
        (B * v ^ 2 * (u + 1) ^ 2) = (A - 2) * u ^ 2 * (u - 1) ^ 2 := by
      field_simp [hB, hv, hu1]
    calc ((A + 2) / B * (u / v) ^ 2 + ((u - 1) / (u + 1)) ^ 2 -
          (1 + (A - 2) / B * (u / v) ^ 2 * ((u - 1) / (u + 1)) ^ 2)) *
          (B * v ^ 2 * (u + 1) ^ 2)
        = (A + 2) / B * (u / v) ^ 2 * (B * v ^ 2 * (u + 1) ^ 2) +
          ((u - 1) / (u + 1)) ^ 2 * (B * v ^ 2 * (u + 1) ^ 2) -
          B * v ^ 2 * (u + 1) ^ 2 -
          (A - 2) / B * (u / v) ^ 2 * ((u - 1) / (u + 1)) ^ 2 * (B * v ^ 2 * (u + 1) ^ 2) := by ring
      _ = (A + 2) * u ^ 2 * (u + 1) ^ 2 + B * v ^ 2 * (u - 1) ^ 2 -
          B * v ^ 2 * (u + 1) ^ 2 - (A - 2) * u ^ 2 * (u - 1) ^ 2 := by rw [h1, h2, h3]
      _ = 0 := by linear_combination -4 * u * hmont
  have hsub := (mul_eq_zero.mp hclear).resolve_right hdenom
  exact sub_eq_zero.mp hsub

/-- **Inverse Birational Map: Twisted Edwards → Montgomery (`RFC 7748 §4.1`)**:
    for ANY `(x, y)` on `((A + 2)/B) * x^2 + y^2 = 1 + ((A - 2)/B) * x^2 * y^2` with `B ≠ 0`,
    `x ≠ 0`, and `1 - y ≠ 0`, the point `(u, v) = ((1 + y)/(1 - y), (1 + y)/((1 - y)*x))` lies
    EXACTLY on the Montgomery curve `B * v^2 = u^3 + A * u^2 + u`! -/
theorem twisted_edwards_to_montgomery_exact {F : Type*} [Field F]
    (A B x y : F) (hB : B ≠ 0) (hx : x ≠ 0) (hy1 : 1 - y ≠ 0)
    (hedw : ((A + 2) / B) * x ^ 2 + y ^ 2 = 1 + ((A - 2) / B) * x ^ 2 * y ^ 2) :
    let u : F := (1 + y) / (1 - y)
    let v : F := (1 + y) / ((1 - y) * x)
    B * v ^ 2 = u ^ 3 + A * u ^ 2 + u := by
  intro u v
  dsimp only [u, v]
  have hedw_clear : (A + 2) * x ^ 2 + B * y ^ 2 = B + (A - 2) * x ^ 2 * y ^ 2 := by
    have hmul := congrArg (· * B) hedw
    have h1 : (A + 2) / B * x ^ 2 * B = (A + 2) * x ^ 2 := by field_simp [hB]
    have h2 : (A - 2) / B * x ^ 2 * y ^ 2 * B = (A - 2) * x ^ 2 * y ^ 2 := by field_simp [hB]
    linear_combination hmul - h1 + h2
  have hdenom : x ^ 2 * (1 - y) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 3 hy1)
  have hclear : (B * ((1 + y) / ((1 - y) * x)) ^ 2 -
      (((1 + y) / (1 - y)) ^ 3 + A * ((1 + y) / (1 - y)) ^ 2 + (1 + y) / (1 - y))) *
      (x ^ 2 * (1 - y) ^ 3) = 0 := by
    have h1 : B * ((1 + y) / ((1 - y) * x)) ^ 2 * (x ^ 2 * (1 - y) ^ 3) =
        B * (1 + y) ^ 2 * (1 - y) := by field_simp [hx, hy1]
    have h2 : ((1 + y) / (1 - y)) ^ 3 * (x ^ 2 * (1 - y) ^ 3) =
        x ^ 2 * (1 + y) ^ 3 := by field_simp [hy1]
    have h3 : A * ((1 + y) / (1 - y)) ^ 2 * (x ^ 2 * (1 - y) ^ 3) =
        A * x ^ 2 * (1 + y) ^ 2 * (1 - y) := by field_simp [hy1]
    have h4 : (1 + y) / (1 - y) * (x ^ 2 * (1 - y) ^ 3) =
        x ^ 2 * (1 + y) * (1 - y) ^ 2 := by field_simp [hy1]
    calc (B * ((1 + y) / ((1 - y) * x)) ^ 2 -
          (((1 + y) / (1 - y)) ^ 3 + A * ((1 + y) / (1 - y)) ^ 2 + (1 + y) / (1 - y))) *
          (x ^ 2 * (1 - y) ^ 3)
        = B * ((1 + y) / ((1 - y) * x)) ^ 2 * (x ^ 2 * (1 - y) ^ 3) -
          ((1 + y) / (1 - y)) ^ 3 * (x ^ 2 * (1 - y) ^ 3) -
          A * ((1 + y) / (1 - y)) ^ 2 * (x ^ 2 * (1 - y) ^ 3) -
          (1 + y) / (1 - y) * (x ^ 2 * (1 - y) ^ 3) := by ring
      _ = B * (1 + y) ^ 2 * (1 - y) - x ^ 2 * (1 + y) ^ 3 -
          A * x ^ 2 * (1 + y) ^ 2 * (1 - y) - x ^ 2 * (1 + y) * (1 - y) ^ 2 := by
          rw [h1, h2, h3, h4]
      _ = 0 := by linear_combination -(1 + y) * hedw_clear
  have hsub := (mul_eq_zero.mp hclear).resolve_right hdenom
  exact sub_eq_zero.mp hsub

/-- **Two-Sided Birational Map Inverse Identity**:
    in any field `F` with `(2 : F) ≠ 0`, the Montgomery↔Twisted-Edwards maps
    `(u, v) ↦ (u / v, (u - 1)/(u + 1))` and `(x, y) ↦ ((1 + y)/(1 - y), (1 + y)/((1 - y)*x))`
    are exact two-sided inverses on the open dense locus `u ≠ 0, v ≠ 0, u + 1 ≠ 0, x ≠ 0, 1 - y ≠ 0`! -/
theorem montgomery_edwards_two_sided_inverse {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (u v x y : F) (hu : u ≠ 0) (hv : v ≠ 0) (hu1 : u + 1 ≠ 0)
    (hx : x ≠ 0) (hy1 : 1 - y ≠ 0) (hy1p : 1 + y ≠ 0) :
    (let x' := u / v; let y' := (u - 1) / (u + 1);
     ((1 + y') / (1 - y') = u ∧ (1 + y') / ((1 - y') * x') = v)) ∧
    (let u' := (1 + y) / (1 - y); let v' := (1 + y) / ((1 - y) * x);
     (u' / v' = x ∧ (u' - 1) / (u' + 1) = y)) := by
  constructor
  · dsimp only
    have h1my : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by
      field_simp [hu1]; ring
    have h1py : 1 + (u - 1) / (u + 1) = 2 * u / (u + 1) := by
      field_simp [hu1]; ring
    constructor
    · rw [h1py, h1my]; field_simp [h2, hu1]
    · rw [h1py, h1my]; field_simp [h2, hu, hv, hu1]
  · dsimp only
    have hu'1 : (1 + y) / (1 - y) + 1 = 2 / (1 - y) := by
      field_simp [hy1]; ring
    have hu'm1 : (1 + y) / (1 - y) - 1 = 2 * y / (1 - y) := by
      field_simp [hy1]; ring
    constructor
    · field_simp [hy1p, hx, hy1]
    · rw [hu'm1, hu'1]; field_simp [h2, hy1]

/-! ### Section 3: Hamburg's Ed448 Goldilocks-448 (`φ^2 = φ + 1`) Karatsuba Identity -/

/-- **Hamburg (2015) Ed448 Goldilocks-448 Exact 3-Mul Karatsuba Reduction**:
    in ANY commutative ring `R`, if `φ^2 = φ + 1` (modeling `φ = 2^224 mod (2^448 - 2^224 - 1)`),
    then `(a + b * φ) * (c + d * φ) = (a * c + b * d) + ((a + b) * (c + d) - a * c) * φ`! -/
theorem ed448_goldilocks_karatsuba_exact {R : Type*} [CommRing R] (φ a b c d : R)
    (hφ : φ ^ 2 = φ + 1) :
    (a + b * φ) * (c + d * φ) = (a * c + b * d) + ((a + b) * (c + d) - a * c) * φ := by
  linear_combination b * d * hφ

end X25519Ed448

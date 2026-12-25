import Mathlib.Tactic

/-!
# T-8461 (ECDLP.R373.H1): RFC 7748 Montgomery `xDBL` Projective Doubling Identity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only)
in namespace `ECDLP.R373` proving:

1. `H1`: Over any `CommRing R`, on a Montgomery curve `B * y^2 = x^3 + A * x^2 + x`
   with `A = 4 * a24 - 2`:
   - the affine tangent doubling numerator reduces to `(x^2 - 1)^2`;
   - the homogenized projective tangent doubling numerator reduces to `(X^2 - Z^2)^2`;
   - setting `U = (X + Z)^2`, `V = (X - Z)^2`, `E = U - V` gives
     `U * V = (X^2 - Z^2)^2` and
     `E * (V + a24 * E) = 4 * X * Z * (X^2 + A * X * Z + Z^2)`.
2. `H1_field`: Over any `Field K` (with `2 ≠ 0`, `B ≠ 0`, `y ≠ 0`, `Z ≠ 0`),
   projective `xDBL` on `(X : Z)` representing `x = X / Z` equals the exact
   affine Montgomery doubling abscissa `B * lam^2 - A - 2 * x`.
3. `xdbl_homogeneity`: Projective `(X : Z) ↦ (t * X : t * Z)` scales `(X2, Z2)`
   uniformly by `t^4`.
4. `curve25519_a24`: Concrete RFC 7748 constant `4 * 121666 - 2 = 486662`.
-/

namespace ECDLP.R373

/-- Projective `xDBL` numerator `X2 = (X + Z)^2 * (X - Z)^2`. -/
def xdblX {R : Type*} [CommRing R] (X Z : R) : R :=
  (X + Z) ^ 2 * (X - Z) ^ 2

/-- Projective `xDBL` denominator `Z2 = E * (V + a24 * E)` where
`U = (X + Z)^2`, `V = (X - Z)^2`, `E = U - V`. -/
def xdblZ {R : Type*} [CommRing R] (a24 X Z : R) : R :=
  let U := (X + Z) ^ 2
  let V := (X - Z) ^ 2
  let E := U - V
  E * (V + a24 * E)

section CommRing

variable {R : Type*} [CommRing R]

/-- **T-8461 target theorem `ECDLP.R373.H1` over any commutative ring**:
affine and projective tangent doubling numerator reduction, plus exact RFC 7748
Montgomery `xDBL` numerator and denominator identities for `A = 4 * a24 - 2`. -/
theorem H1 (A B a24 x y X Z : R)
    (hA : A = 4 * a24 - 2)
    (hcurve : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    let U : R := (X + Z) ^ 2
    let V : R := (X - Z) ^ 2
    let E : R := U - V
    (3 * x ^ 2 + 2 * A * x + 1) ^ 2 - 4 * (B * y ^ 2) * (A + 2 * x) = (x ^ 2 - 1) ^ 2 ∧
    (3 * X ^ 2 + 2 * A * X * Z + Z ^ 2) ^ 2 -
        4 * (X ^ 3 + A * X ^ 2 * Z + X * Z ^ 2) * (A * Z + 2 * X) =
      (X ^ 2 - Z ^ 2) ^ 2 ∧
    U * V = (X ^ 2 - Z ^ 2) ^ 2 ∧
    E * (V + a24 * E) = 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) := by
  intro U V E
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcurve]
    ring
  · ring
  · dsimp only [U, V]
    ring
  · dsimp only [U, V, E]
    rw [hA]
    ring

/-- Degree-4 projective scaling homogeneity of Montgomery `xDBL`. -/
theorem xdbl_homogeneity (a24 X Z t : R) :
    xdblX (t * X) (t * Z) = t ^ 4 * xdblX X Z ∧
    xdblZ a24 (t * X) (t * Z) = t ^ 4 * xdblZ a24 X Z := by
  constructor
  · dsimp only [xdblX]
    ring
  · dsimp only [xdblZ]
    ring

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Field-level exact agreement**: projective `xDBL(X, Z)` on `(X : Z)` with
`X = x * Z` (`Z ≠ 0`) equals the affine Montgomery doubling `x`-coordinate
`B * ((3*x^2 + 2*A*x + 1) / (2*B*y))^2 - A - 2*x`. -/
theorem H1_field (A B a24 x y X Z : K)
    (hA : A = 4 * a24 - 2)
    (hcurve : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x)
    (hX : X = x * Z)
    (h2 : (2 : K) ≠ 0)
    (hB : B ≠ 0)
    (hy : y ≠ 0)
    (hZ : Z ≠ 0) :
    let lam : K := (3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)
    xdblX X Z / xdblZ a24 X Z = B * lam ^ 2 - A - 2 * x := by
  intro lam
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_ne_zero 2 h2
  have hpoly_ne : x ^ 3 + A * x ^ 2 + x ≠ 0 := by
    rw [← hcurve]
    exact mul_ne_zero hB (pow_ne_zero 2 hy)
  have hZ4_ne : Z ^ 4 ≠ 0 := pow_ne_zero 4 hZ
  have h4poly : 4 * (x ^ 3 + A * x ^ 2 + x) ≠ 0 := mul_ne_zero h4 hpoly_ne
  have hB4poly : 4 * B * (x ^ 3 + A * x ^ 2 + x) ≠ 0 := mul_ne_zero (mul_ne_zero h4 hB) hpoly_ne
  have hxdblX : xdblX X Z = Z ^ 4 * (x ^ 2 - 1) ^ 2 := by
    dsimp only [xdblX]
    rw [hX]
    ring
  have hxdblZ : xdblZ a24 X Z = 4 * Z ^ 4 * (x ^ 3 + A * x ^ 2 + x) := by
    dsimp only [xdblZ]
    rw [hA, hX]
    ring
  have haff : B * lam ^ 2 - A - 2 * x =
      (x ^ 2 - 1) ^ 2 / (4 * (x ^ 3 + A * x ^ 2 + x)) := by
    dsimp only [lam]
    rw [div_pow, eq_div_iff h4poly]
    have hden_eq : (2 * B * y) ^ 2 = 4 * B * (x ^ 3 + A * x ^ 2 + x) := by
      calc
        (2 * B * y) ^ 2 = 4 * B * (B * y ^ 2) := by ring
        _ = 4 * B * (x ^ 3 + A * x ^ 2 + x) := by rw [hcurve]
    rw [hden_eq]
    have hcancel :
        B * ((3 * x ^ 2 + 2 * A * x + 1) ^ 2 / (4 * B * (x ^ 3 + A * x ^ 2 + x))) *
            (4 * (x ^ 3 + A * x ^ 2 + x)) =
          (3 * x ^ 2 + 2 * A * x + 1) ^ 2 := by
      calc
        B * ((3 * x ^ 2 + 2 * A * x + 1) ^ 2 / (4 * B * (x ^ 3 + A * x ^ 2 + x))) *
            (4 * (x ^ 3 + A * x ^ 2 + x))
          = (3 * x ^ 2 + 2 * A * x + 1) ^ 2 / (4 * B * (x ^ 3 + A * x ^ 2 + x)) *
              (4 * B * (x ^ 3 + A * x ^ 2 + x)) := by ring
        _ = (3 * x ^ 2 + 2 * A * x + 1) ^ 2 := div_mul_cancel₀ _ hB4poly
    calc
      (B * ((3 * x ^ 2 + 2 * A * x + 1) ^ 2 / (4 * B * (x ^ 3 + A * x ^ 2 + x))) - A - 2 * x) *
          (4 * (x ^ 3 + A * x ^ 2 + x))
        = B * ((3 * x ^ 2 + 2 * A * x + 1) ^ 2 / (4 * B * (x ^ 3 + A * x ^ 2 + x))) *
            (4 * (x ^ 3 + A * x ^ 2 + x)) -
            (A + 2 * x) * (4 * (x ^ 3 + A * x ^ 2 + x)) := by ring
      _ = (3 * x ^ 2 + 2 * A * x + 1) ^ 2 - (A + 2 * x) * (4 * (x ^ 3 + A * x ^ 2 + x)) := by
        rw [hcancel]
      _ = (x ^ 2 - 1) ^ 2 := by ring
  rw [hxdblX, hxdblZ, haff]
  field_simp [h4, hZ4_ne, hpoly_ne]

end Field

/-- Concrete RFC 7748 Curve25519 constant identity `4 * a24 - 2 = A`. -/
theorem curve25519_a24 : (4 : ℤ) * 121666 - 2 = 486662 := by norm_num

end ECDLP.R373

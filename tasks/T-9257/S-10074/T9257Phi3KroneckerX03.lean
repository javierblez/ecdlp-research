import Mathlib.Tactic

namespace ECDLP.R401

section Phi3KroneckerX03

variable {R : Type*} [CommRing R]

/-- The classical modular polynomial `Φ_3(X, Y)` over any commutative ring `R`. -/
def phi3 (X Y : R) : R :=
  X ^ 4 + Y ^ 4 - X ^ 3 * Y ^ 3
    + 2232 * (X ^ 3 * Y ^ 2 + X ^ 2 * Y ^ 3)
    - 1069956 * (X ^ 3 * Y + X * Y ^ 3)
    + 36864000 * (X ^ 3 + Y ^ 3)
    + 2587918086 * X ^ 2 * Y ^ 2
    + 8900222976000 * (X ^ 2 * Y + X * Y ^ 2)
    + 452984832000000 * (X ^ 2 + Y ^ 2)
    - 770845966336000000 * X * Y
    + 1855425871872000000000 * (X + Y)

/-- Exact integral quotient polynomial witnessing the Kronecker congruence
`Φ_3(X, Y) - (X^3 - Y) * (X - Y^3) = 3 * phi3KroneckerQuot X Y`. -/
def phi3KroneckerQuot (X Y : R) : R :=
  744 * (X ^ 3 * Y ^ 2 + X ^ 2 * Y ^ 3)
    - 356652 * (X ^ 3 * Y + X * Y ^ 3)
    + 12288000 * (X ^ 3 + Y ^ 3)
    + 862639362 * X ^ 2 * Y ^ 2
    + 2966740992000 * (X ^ 2 * Y + X * Y ^ 2)
    + 150994944000000 * (X ^ 2 + Y ^ 2)
    - 256948655445333333 * X * Y
    + 618475290624000000000 * (X + Y)

/-- Degree-6 homogenization `Φ_3^hom(X, Y, Z)` satisfying `Φ_3^hom(X, Y, 1) = Φ_3(X, Y)`
and `Φ_3^hom(Z*X, Z*Y, Z) = Z^6 * Φ_3(X, Y)`. -/
def phi3Hom (X Y Z : R) : R :=
  (X ^ 4 + Y ^ 4) * Z ^ 2 - X ^ 3 * Y ^ 3
    + 2232 * (X ^ 3 * Y ^ 2 + X ^ 2 * Y ^ 3) * Z
    - 1069956 * (X ^ 3 * Y + X * Y ^ 3) * Z ^ 2
    + 36864000 * (X ^ 3 + Y ^ 3) * Z ^ 3
    + 2587918086 * X ^ 2 * Y ^ 2 * Z ^ 2
    + 8900222976000 * (X ^ 2 * Y + X * Y ^ 2) * Z ^ 3
    + 452984832000000 * (X ^ 2 + Y ^ 2) * Z ^ 4
    - 770845966336000000 * X * Y * Z ^ 4
    + 1855425871872000000000 * (X + Y) * Z ^ 5

/-- Dehomogenization at `Z = 1` recovers `Φ_3(X, Y)`. -/
theorem phi3_hom_one (X Y : R) : phi3Hom X Y 1 = phi3 X Y := by
  unfold phi3Hom phi3
  ring

/-- Exact integral Kronecker congruence `Φ_3(X, Y) ≡ (X^3 - Y)(X - Y^3) (mod 3)`
over any commutative ring `R`. -/
theorem phi3_kronecker_exact (X Y : R) :
    phi3 X Y - (X ^ 3 - Y) * (X - Y ^ 3) = 3 * phi3KroneckerQuot X Y := by
  unfold phi3 phi3KroneckerQuot
  ring

/-- Homogenized Fricke `X_0(3)` parametrization vanishing identically over any `[CommRing R]`:
`Φ_3^hom((τ + 27)(τ + 3)^3 τ^2, (τ + 27)(τ + 243)^3, τ^3) = 0`. -/
theorem phi3_hom_x03 (t : R) :
    phi3Hom ((t + 27) * (t + 3) ^ 3 * t ^ 2) ((t + 27) * (t + 243) ^ 3) (t ^ 3) = 0 := by
  unfold phi3Hom
  ring

/-- Cleared-denominator CM specializations of the `X_0(3)` parametrization
at `τ = -27` `(0, 0)`, `τ = -3` `(0, -12288000)`, and `τ = 27` `(54000, 54000)`. -/
theorem x03_cm_specializations :
    ((-27 : R) + 27) * ((-27 : R) + 3) ^ 3 = 0 ∧
    ((-27 : R) + 27) * ((-27 : R) + 243) ^ 3 = 0 ∧
    ((-3 : R) + 27) * ((-3 : R) + 3) ^ 3 = 0 ∧
    ((-3 : R) + 27) * ((-3 : R) + 243) ^ 3 = (-12288000 : R) * (-3 : R) ^ 3 ∧
    ((27 : R) + 27) * ((27 : R) + 3) ^ 3 = (54000 : R) * (27 : R) ∧
    ((27 : R) + 27) * ((27 : R) + 243) ^ 3 = (54000 : R) * (27 : R) ^ 3 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Bundled `ECDLP.R401.H2` theorem over an arbitrary `[CommRing R]`. -/
theorem ecdlp_r401_h2 (X Y t : R) :
    phi3 X Y - (X ^ 3 - Y) * (X - Y ^ 3) = 3 * phi3KroneckerQuot X Y ∧
    phi3Hom ((t + 27) * (t + 3) ^ 3 * t ^ 2) ((t + 27) * (t + 243) ^ 3) (t ^ 3) = 0 :=
  ⟨phi3_kronecker_exact X Y, phi3_hom_x03 t⟩

end Phi3KroneckerX03

section FieldX03Corollary

variable {K : Type*} [Field K]

/-- Field-level scaling identity linking `Φ_3(X/Z, Y/Z)` to `Φ_3^hom(X, Y, Z)` for `Z ≠ 0`. -/
theorem phi3_div_eq_phi3Hom {X Y Z : K} (hZ : Z ≠ 0) :
    phi3 (X / Z) (Y / Z) * Z ^ 6 = phi3Hom X Y Z := by
  unfold phi3 phi3Hom
  field_simp [hZ]

/-- Field-level `X_0(3)` parametrization vanishing for all `t ≠ 0` in any field `K`:
`Φ_3((t + 27)(t + 3)^3 / t, (t + 27)(t + 243)^3 / t^3) = 0`. -/
theorem phi3_x03_field {t : K} (ht : t ≠ 0) :
    phi3 ((t + 27) * (t + 3) ^ 3 / t) ((t + 27) * (t + 243) ^ 3 / t ^ 3) = 0 := by
  have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
  have ht18 : (t ^ 3) ^ 6 ≠ 0 := pow_ne_zero 6 ht3
  have h1 : (t + 27) * (t + 3) ^ 3 / t = (t + 27) * (t + 3) ^ 3 * t ^ 2 / t ^ 3 := by
    field_simp [ht]
  rw [h1]
  have hmul :
      phi3 ((t + 27) * (t + 3) ^ 3 * t ^ 2 / t ^ 3) ((t + 27) * (t + 243) ^ 3 / t ^ 3) *
        (t ^ 3) ^ 6 = 0 := by
    rw [phi3_div_eq_phi3Hom ht3]
    exact phi3_hom_x03 t
  exact (mul_eq_zero.mp hmul).resolve_right ht18

end FieldX03Corollary

end ECDLP.R401

import Mathlib.Tactic

/-!
# T-8894 (`ECDLP.R415J0.H3`): CM beta-equivariance and invariance on j = 0

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R415J0`.

Over any commutative ring `R` and `beta : R` with `beta^2 + beta + 1 = 0`,
for `f = x^3 + b`, `phi2 = x(x^3 - 8b)`,
`f4 = x^6 + 20b x^3 - 8b^2`, `psi3 = 3x(x^3 + 4b)`,
`psi5 = 32 f^2 f4 - psi3^3`, and `phi3 = x psi3^2 - 8 f f4`:
- `phi2 b (beta*x) = beta * phi2 b x`;
- `psi3 b (beta*x) = beta * psi3 b x`;
- `f b (beta*x) = f b x`, `f4 b (beta*x) = f4 b x`,
  `psi5 b (beta*x) = psi5 b x`, `phi3 b (beta*x) = phi3 b x`;
- `psi5 b x = 5*(x^3)^4 + 380*b*(x^3)^3 - ...` (quartic in `t = x^3`);
- packaged target theorem `ECDLP.R415J0.H3`.
-/

namespace ECDLP.R415J0

/-- Division-polynomial cubic `f = x^3 + b`. -/
def j0_f {R : Type*} [CommRing R] (b x : R) : R :=
  x ^ 3 + b

/-- `phi_2 = x(x^3 - 8b)`. -/
def j0_phi2 {R : Type*} [CommRing R] (b x : R) : R :=
  x * (x ^ 3 - 8 * b)

/-- `f_4 = x^6 + 20b x^3 - 8b^2`. -/
def j0_f4 {R : Type*} [CommRing R] (b x : R) : R :=
  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2

/-- `psi_3 = 3x(x^3 + 4b)`. -/
def j0_psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

/-- `psi_5 = 32 f^2 f_4 - psi_3^3`. -/
def j0_psi5 {R : Type*} [CommRing R] (b x : R) : R :=
  32 * (j0_f b x) ^ 2 * j0_f4 b x - (j0_psi3 b x) ^ 3

/-- `phi_3 = x psi_3^2 - 8 f f_4`. -/
def j0_phi3 {R : Type*} [CommRing R] (b x : R) : R :=
  x * (j0_psi3 b x) ^ 2 - 8 * j0_f b x * j0_f4 b x

/-- Quartic in `t = x^3` representing `psi_5`. -/
def j0_psi5_t {R : Type*} [CommRing R] (b t : R) : R :=
  5 * t ^ 4 + 380 * b * t ^ 3 - 240 * b ^ 2 * t ^ 2 -
    1600 * b ^ 3 * t - 256 * b ^ 4

/-- From `beta^2 + beta + 1 = 0`, deduce `beta^3 = 1`. -/
theorem j0_beta_cube_eq_one {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  linear_combination (beta - 1) * hbeta

/-- `f` is `beta`-invariant when `beta^3 = 1`. -/
theorem j0_f_beta_invariant {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    j0_f b (beta * x) = j0_f b x := by
  have hb3 : beta ^ 3 = 1 := j0_beta_cube_eq_one beta hbeta
  unfold j0_f
  have h3 : (beta * x) ^ 3 = x ^ 3 := by
    calc (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = x ^ 3 := by rw [hb3, one_mul]
  rw [h3]

/-- `phi_2` is `beta`-equivariant. -/
theorem j0_phi2_beta_equivariant {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    j0_phi2 b (beta * x) = beta * j0_phi2 b x := by
  have hb3 : beta ^ 3 = 1 := j0_beta_cube_eq_one beta hbeta
  unfold j0_phi2
  have h3 : (beta * x) ^ 3 = x ^ 3 := by
    calc (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = x ^ 3 := by rw [hb3, one_mul]
  rw [h3]
  ring

/-- `psi_3` is `beta`-equivariant. -/
theorem j0_psi3_beta_equivariant {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    j0_psi3 b (beta * x) = beta * j0_psi3 b x := by
  have hb3 : beta ^ 3 = 1 := j0_beta_cube_eq_one beta hbeta
  unfold j0_psi3
  have h3 : (beta * x) ^ 3 = x ^ 3 := by
    calc (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = x ^ 3 := by rw [hb3, one_mul]
  rw [h3]
  ring

/-- `f_4` is strictly `beta`-invariant. -/
theorem j0_f4_beta_invariant {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    j0_f4 b (beta * x) = j0_f4 b x := by
  have hb3 : beta ^ 3 = 1 := j0_beta_cube_eq_one beta hbeta
  unfold j0_f4
  have h3 : (beta * x) ^ 3 = x ^ 3 := by
    calc (beta * x) ^ 3 = beta ^ 3 * x ^ 3 := by ring
      _ = x ^ 3 := by rw [hb3, one_mul]
  have h6 : (beta * x) ^ 6 = x ^ 6 := by
    calc (beta * x) ^ 6 = (beta ^ 3) ^ 2 * x ^ 6 := by ring
      _ = x ^ 6 := by rw [hb3]; ring
  rw [h3, h6]

/-- `psi_5` is strictly `beta`-invariant. -/
theorem j0_psi5_beta_invariant {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    j0_psi5 b (beta * x) = j0_psi5 b x := by
  have hb3 : beta ^ 3 = 1 := j0_beta_cube_eq_one beta hbeta
  unfold j0_psi5
  rw [j0_f_beta_invariant b beta x hbeta,
    j0_f4_beta_invariant b beta x hbeta,
    j0_psi3_beta_equivariant b beta x hbeta]
  have hcube : (beta * j0_psi3 b x) ^ 3 = (j0_psi3 b x) ^ 3 := by
    calc (beta * j0_psi3 b x) ^ 3 =
        beta ^ 3 * (j0_psi3 b x) ^ 3 := by ring
      _ = (j0_psi3 b x) ^ 3 := by rw [hb3, one_mul]
  rw [hcube]

/-- `phi_3` is strictly `beta`-invariant. -/
theorem j0_phi3_beta_invariant {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    j0_phi3 b (beta * x) = j0_phi3 b x := by
  have hb3 : beta ^ 3 = 1 := j0_beta_cube_eq_one beta hbeta
  unfold j0_phi3
  rw [j0_f_beta_invariant b beta x hbeta,
    j0_f4_beta_invariant b beta x hbeta,
    j0_psi3_beta_equivariant b beta x hbeta]
  have hsq : (beta * x) * (beta * j0_psi3 b x) ^ 2 =
      beta ^ 3 * (x * (j0_psi3 b x) ^ 2) := by ring
  rw [hsq, hb3, one_mul]

/-- `psi_5` factors through the quartic in `t = x^3`. -/
theorem j0_psi5_eq_quartic {R : Type*} [CommRing R] (b x : R) :
    j0_psi5 b x = j0_psi5_t b (x ^ 3) := by
  unfold j0_psi5 j0_psi5_t j0_f j0_f4 j0_psi3
  ring

/-- **T-8894 target theorem `ECDLP.R415J0.H3`**: packaged `beta`-equivariance
of `phi_2`/`psi_3`, strict `beta`-invariance of `f`, `f4`, `psi_5`, `phi_3`,
and quartic reduction of `psi_5` in `t = x^3`. -/
theorem H3 {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    j0_phi2 b (beta * x) = beta * j0_phi2 b x ∧
      j0_psi3 b (beta * x) = beta * j0_psi3 b x ∧
      j0_f b (beta * x) = j0_f b x ∧
      j0_f4 b (beta * x) = j0_f4 b x ∧
      j0_psi5 b (beta * x) = j0_psi5 b x ∧
      j0_phi3 b (beta * x) = j0_phi3 b x ∧
      j0_psi5 b x = j0_psi5_t b (x ^ 3) :=
  ⟨j0_phi2_beta_equivariant b beta x hbeta,
   j0_psi3_beta_equivariant b beta x hbeta,
   j0_f_beta_invariant b beta x hbeta,
   j0_f4_beta_invariant b beta x hbeta,
   j0_psi5_beta_invariant b beta x hbeta,
   j0_phi3_beta_invariant b beta x hbeta,
   j0_psi5_eq_quartic b x⟩

end ECDLP.R415J0

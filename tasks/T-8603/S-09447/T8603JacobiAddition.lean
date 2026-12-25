import Mathlib.Tactic

/-!
# T-8603 (`ECDLP.R377.H1`): unified Jacobi intersection addition preserves both quadrics

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R377`.  For `(s_i, c_i, d_i)` on the Jacobi intersection
`s_i^2 + c_i^2 = 1`, `k*s_i^2 + d_i^2 = 1`, the unified addition numerators
`S3 = s1*c2*d2 + c1*d1*s2`, `C3 = c1*c2 - s1*d1*s2*d2`,
`D3 = d1*d2 - k*s1*c1*s2*c2`, `Z3 = 1 - k*s1^2*s2^2` satisfy
`S3^2 + C3^2 = Z3^2` and `k*S3^2 + D3^2 = Z3^2` over any commutative ring.
-/

namespace ECDLP.R377

/-- Unified Jacobi intersection addition S-coordinate. -/
def jacobiAddS {R : Type*} [CommRing R] (s1 c1 d1 s2 c2 d2 : R) : R :=
  s1 * c2 * d2 + c1 * d1 * s2

/-- Unified Jacobi intersection addition C-coordinate. -/
def jacobiAddC {R : Type*} [CommRing R] (s1 c1 d1 s2 c2 d2 : R) : R :=
  c1 * c2 - s1 * d1 * s2 * d2

/-- Unified Jacobi intersection addition D-coordinate. -/
def jacobiAddD {R : Type*} [CommRing R] (k s1 c1 d1 s2 c2 d2 : R) : R :=
  d1 * d2 - k * s1 * c1 * s2 * c2

/-- Unified Jacobi intersection addition Z-denominator. -/
def jacobiAddZ {R : Type*} [CommRing R] (k s1 s2 : R) : R :=
  1 - k * s1 ^ 2 * s2 ^ 2

/-- Exact CommRing quadric factorizations (syzygies) for unified addition. -/
theorem jacobi_add_quadric_syzygies {R : Type*} [CommRing R]
    (k s1 c1 d1 s2 c2 d2 : R) :
    let S3 := jacobiAddS s1 c1 d1 s2 c2 d2
    let C3 := jacobiAddC s1 c1 d1 s2 c2 d2
    let D3 := jacobiAddD k s1 c1 d1 s2 c2 d2
    let Z3 := jacobiAddZ k s1 s2
    let E1 := s1 ^ 2 + c1 ^ 2 - 1
    let F1 := k * s1 ^ 2 + d1 ^ 2 - 1
    let E2 := s2 ^ 2 + c2 ^ 2 - 1
    let F2 := k * s2 ^ 2 + d2 ^ 2 - 1
    (S3 ^ 2 + C3 ^ 2 = (Z3 + E1 + s1 ^ 2 * F2) * (Z3 + E2 + s2 ^ 2 * F1)) ∧
    (k * S3 ^ 2 + D3 ^ 2 =
      (Z3 + F1 + k * s1 ^ 2 * E2) * (Z3 + F2 + k * s2 ^ 2 * E1)) := by
  unfold jacobiAddS jacobiAddC jacobiAddD jacobiAddZ
  constructor <;> ring

/-- Unified addition preserves the first quadric `S^2 + C^2 = Z^2`. -/
theorem jacobi_add_preserves_quadric1 {R : Type*} [CommRing R]
    (k s1 c1 d1 s2 c2 d2 : R)
    (h1 : s1 ^ 2 + c1 ^ 2 = 1) (h2 : k * s1 ^ 2 + d1 ^ 2 = 1)
    (h3 : s2 ^ 2 + c2 ^ 2 = 1) (h4 : k * s2 ^ 2 + d2 ^ 2 = 1) :
    (jacobiAddS s1 c1 d1 s2 c2 d2) ^ 2 +
        (jacobiAddC s1 c1 d1 s2 c2 d2) ^ 2 =
      (jacobiAddZ k s1 s2) ^ 2 := by
  have h := (jacobi_add_quadric_syzygies k s1 c1 d1 s2 c2 d2).1
  rw [h]
  rw [h1, h2, h3, h4]
  ring

/-- Unified addition preserves the second quadric `k*S^2 + D^2 = Z^2`. -/
theorem jacobi_add_preserves_quadric2 {R : Type*} [CommRing R]
    (k s1 c1 d1 s2 c2 d2 : R)
    (h1 : s1 ^ 2 + c1 ^ 2 = 1) (h2 : k * s1 ^ 2 + d1 ^ 2 = 1)
    (h3 : s2 ^ 2 + c2 ^ 2 = 1) (h4 : k * s2 ^ 2 + d2 ^ 2 = 1) :
    k * (jacobiAddS s1 c1 d1 s2 c2 d2) ^ 2 +
        (jacobiAddD k s1 c1 d1 s2 c2 d2) ^ 2 =
      (jacobiAddZ k s1 s2) ^ 2 := by
  have h := (jacobi_add_quadric_syzygies k s1 c1 d1 s2 c2 d2).2
  rw [h]
  rw [h1, h2, h3, h4]
  ring

/-- **T-8603 target theorem `ECDLP.R377.H1`**: simultaneous preservation of
both Jacobi intersection quadrics under unified addition. -/
theorem H1 {R : Type*} [CommRing R]
    (k s1 c1 d1 s2 c2 d2 : R)
    (h1 : s1 ^ 2 + c1 ^ 2 = 1) (h2 : k * s1 ^ 2 + d1 ^ 2 = 1)
    (h3 : s2 ^ 2 + c2 ^ 2 = 1) (h4 : k * s2 ^ 2 + d2 ^ 2 = 1) :
    let S3 := jacobiAddS s1 c1 d1 s2 c2 d2
    let C3 := jacobiAddC s1 c1 d1 s2 c2 d2
    let D3 := jacobiAddD k s1 c1 d1 s2 c2 d2
    let Z3 := jacobiAddZ k s1 s2
    (S3 ^ 2 + C3 ^ 2 = Z3 ^ 2) ∧ (k * S3 ^ 2 + D3 ^ 2 = Z3 ^ 2) :=
  ⟨jacobi_add_preserves_quadric1 k s1 c1 d1 s2 c2 d2 h1 h2 h3 h4,
   jacobi_add_preserves_quadric2 k s1 c1 d1 s2 c2 d2 h1 h2 h3 h4⟩

end ECDLP.R377

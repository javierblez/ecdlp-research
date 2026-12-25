import Mathlib.Tactic

/-!
# T-9230 (`ECDLP.R399.H2`): fast Jacobi intersection doubling and torsion collapse

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.

On the Jacobi intersection curve
`J_a : s^2 + c^2 = 1`, `a s^2 + d^2 = 1`,
the unified doubling law has homogeneous components
`S = 2 s c d`, `C = c^2 - s^2 d^2`, `E = d^2 - a s^2 c^2`,
`D = 1 - a s^4`.  We prove the fast doubling identities
`C = 2 c^2 - D` and `E = 2 d^2 - D`, the 2-torsion collapse of
`(0,-1,1)` and `(0,1,-1)` to the identity `(0,1,1)`, and the
4-torsion collapse of `(1,0,d)` (with `d^2 = 1 - a`) to
`(0, -d^2, d^2)` with denominator `d^2` (normalized to `(0,-1,1)`).
-/

namespace ECDLP.R399

/-- Fast doubling `S`-component `2 s c d`. -/
def jacDblS {R : Type*} [CommRing R] (s c d : R) : R :=
  2 * s * c * d

/-- Fast doubling `U`-component `2 c^2 - D` with `D = 1 - a s^4`. -/
def jacDblU {R : Type*} [CommRing R] (a s c : R) : R :=
  2 * c ^ 2 - (1 - a * s ^ 4)

/-- Fast doubling `V`-component `2 d^2 - D` with `D = 1 - a s^4`. -/
def jacDblV {R : Type*} [CommRing R] (a s d : R) : R :=
  2 * d ^ 2 - (1 - a * s ^ 4)

/-- Doubling denominator `D = 1 - a s^4`. -/
def jacDblD {R : Type*} [CommRing R] (a s : R) : R :=
  1 - a * s ^ 4

/-- Unified doubling `C` numerator `c^2 - s^2 d^2`. -/
def jacUnifC {R : Type*} [CommRing R] (s c d : R) : R :=
  c ^ 2 - s ^ 2 * d ^ 2

/-- Unified doubling `E` numerator `d^2 - a s^2 c^2`. -/
def jacUnifE {R : Type*} [CommRing R] (a s c d : R) : R :=
  d ^ 2 - a * s ^ 2 * c ^ 2

/-- **`ECDLP.R399.H2`**: over any commutative ring:
1. fast doubling identities `C = 2 c^2 - D` and `E = 2 d^2 - D` on `J_a`;
2. both `2`-torsion points `(0,-1,1)` and `(0,1,-1)` double to `(0,1,1)`;
3. every `4`-torsion point `(1,0,d)` (with `d^2 = 1 - a`) has doubling
   triple `(0, -d^2, d^2)` with denominator `d^2`. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ a s c d : R, s ^ 2 + c ^ 2 = 1 → a * s ^ 2 + d ^ 2 = 1 →
      jacUnifC s c d = jacDblU a s c ∧
      jacUnifE a s c d = jacDblV a s d) ∧
    (∀ a : R,
      jacDblS (0 : R) (-1) 1 = 0 ∧
      jacDblU a 0 (-1) = 1 ∧
      jacDblV a 0 1 = 1 ∧
      jacDblS (0 : R) 1 (-1) = 0 ∧
      jacDblU a 0 1 = 1 ∧
      jacDblV a 0 (-1) = 1) ∧
    (∀ a d : R, d ^ 2 = 1 - a →
      1 ^ 2 + (0 : R) ^ 2 = 1 ∧
      a * (1 : R) ^ 2 + d ^ 2 = 1 ∧
      jacDblS (1 : R) 0 d = 0 ∧
      jacUnifC (1 : R) 0 d = -d ^ 2 ∧
      jacUnifE a (1 : R) 0 d = d ^ 2 ∧
      jacDblD a 1 = d ^ 2 ∧
      jacDblU a 1 0 = -d ^ 2 ∧
      jacDblV a 1 d = d ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a s c d hsc hds
    constructor
    · simp only [jacUnifC, jacDblU]
      linear_combination -hsc - s ^ 2 * hds
    · simp only [jacUnifE, jacDblV]
      linear_combination -hds - a * s ^ 2 * hsc
  · intro a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [jacDblS, jacDblU, jacDblV] <;> ring
  · intro a d hd
    refine ⟨by ring, by linear_combination hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [jacDblS]
      ring
    · simp only [jacUnifC]
      ring
    · simp only [jacUnifE]
      ring
    · simp only [jacDblD]
      linear_combination -hd
    · simp only [jacDblU]
      linear_combination hd
    · simp only [jacDblV]
      linear_combination hd

/-- Field-level normalization: when `d^2 = 1 - a` and `d != 0`, the
4-torsion point `(1,0,d)` doubles to the normalized 2-torsion point
`(0,-1,1)` (and hence `[4](1,0,d) = (0,1,1)`). -/
theorem H2_normalized_4torsion {K : Type*} [Field K] (a d : K)
    (hd : d ^ 2 = 1 - a) (hne : d ≠ 0) :
    jacDblS (1 : K) 0 d / jacDblD a 1 = 0 ∧
    jacUnifC (1 : K) 0 d / jacDblD a 1 = -1 ∧
    jacUnifE a (1 : K) 0 d / jacDblD a 1 = 1 := by
  have hD : jacDblD a 1 = d ^ 2 := by
    simp only [jacDblD]
    linear_combination -hd
  have hDne : jacDblD a 1 ≠ 0 := by
    rw [hD]
    exact pow_ne_zero 2 hne
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hne
  refine ⟨?_, ?_, ?_⟩
  · simp [jacDblS]
  · simp only [jacUnifC]
    rw [hD]
    field_simp [hd2]
    ring
  · simp only [jacUnifE]
    rw [hD]
    field_simp [hd2]
    ring

end ECDLP.R399

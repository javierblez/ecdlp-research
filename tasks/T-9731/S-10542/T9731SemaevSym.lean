import Mathlib.Tactic

/-!
# T-9731 (Wave R984 Step 1): Full `S_3`-Symmetry of the `a = 0` Semaev Summation Polynomial

In `namespace R984`, we define `semaevS3` and `H1` matching the R984 reduction on `T-0104`,
and prove `theorem h1_proof {K : Type*} [Field K] : R984.H1 K` over an arbitrary `[Field K]`
(all characteristics, purely constructive `[propext, Quot.sound]` with no `Classical.choice`),
together with all 6 permutations of `S_3`, the elementary-symmetric normal form
`e2^2 - 4 * e1 * (e3 + b)`, weight-8 sextic-scaling homogeneity, and diagonal collapse
to the negative 3-division polynomial `-ψ_3(x) = -(3 * x^4 + 12 * b * x)`.
-/

namespace R984

/-- `a = 0` specialization of the 3rd Semaev summation polynomial on `E_b : y^2 = x^3 + b`. -/
def semaevS3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 +
    (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

/-- Target contract `R984.H1`: invariance under the adjacent transpositions `(1 2)` and `(2 3)`. -/
def H1 (K : Type*) [Field K] : Prop :=
  ∀ (b x1 x2 x3 : K),
    semaevS3 b x2 x1 x3 = semaevS3 b x1 x2 x3 ∧
    semaevS3 b x1 x3 x2 = semaevS3 b x1 x2 x3

/-- Invariance under swapping `(x1, x2)` over any `[CommRing R]`. -/
theorem semaevS3_swap12 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    semaevS3 b x2 x1 x3 = semaevS3 b x1 x2 x3 := by
  unfold semaevS3
  ring

/-- Invariance under swapping `(x2, x3)` over any `[CommRing R]`. -/
theorem semaevS3_swap23 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    semaevS3 b x1 x3 x2 = semaevS3 b x1 x2 x3 := by
  unfold semaevS3
  ring

/-- Combined `[CommRing R]` generator symmetry. -/
theorem h1_ring {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    semaevS3 b x2 x1 x3 = semaevS3 b x1 x2 x3 ∧
    semaevS3 b x1 x3 x2 = semaevS3 b x1 x2 x3 :=
  ⟨semaevS3_swap12 b x1 x2 x3, semaevS3_swap23 b x1 x2 x3⟩

/-- Exact R984 Step 1 target theorem over any `[Field K]` (all characteristics, constructive). -/
theorem h1_proof {K : Type*} [Field K] : R984.H1 K := by
  intro b x1 x2 x3
  exact h1_ring b x1 x2 x3

/-- Invariance under swapping `(x1, x3)` over any `[CommRing R]`. -/
theorem semaevS3_swap13 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    semaevS3 b x3 x2 x1 = semaevS3 b x1 x2 x3 := by
  unfold semaevS3
  ring

/-- Invariance under the 3-cycle `(x1, x2, x3) ↦ (x2, x3, x1)`. -/
theorem semaevS3_cyc_left {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    semaevS3 b x2 x3 x1 = semaevS3 b x1 x2 x3 := by
  unfold semaevS3
  ring

/-- Invariance under the inverse 3-cycle `(x1, x2, x3) ↦ (x3, x1, x2)`. -/
theorem semaevS3_cyc_right {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    semaevS3 b x3 x1 x2 = semaevS3 b x1 x2 x3 := by
  unfold semaevS3
  ring

/-- Complete `S_3`-invariance across all five non-identity permutations of `(x1, x2, x3)`. -/
theorem semaevS3_full_S3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    semaevS3 b x2 x1 x3 = semaevS3 b x1 x2 x3 ∧
    semaevS3 b x1 x3 x2 = semaevS3 b x1 x2 x3 ∧
    semaevS3 b x3 x2 x1 = semaevS3 b x1 x2 x3 ∧
    semaevS3 b x2 x3 x1 = semaevS3 b x1 x2 x3 ∧
    semaevS3 b x3 x1 x2 = semaevS3 b x1 x2 x3 :=
  ⟨semaevS3_swap12 b x1 x2 x3,
   semaevS3_swap23 b x1 x2 x3,
   semaevS3_swap13 b x1 x2 x3,
   semaevS3_cyc_left b x1 x2 x3,
   semaevS3_cyc_right b x1 x2 x3⟩

/-- Elementary-symmetric normal form `e2^2 - 4 * e1 * (e3 + b)`. -/
theorem semaevS3_elem_symm {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    semaevS3 b x1 x2 x3 =
      (x1 * x2 + x2 * x3 + x3 * x1) ^ 2 -
        4 * (x1 + x2 + x3) * (x1 * x2 * x3 + b) := by
  unfold semaevS3
  ring

/-- Weight-8 homogeneity under sextic scaling `(b, x_i) ↦ (u^6 * b, u^2 * x_i)`. -/
theorem semaevS3_scale_weight8 {R : Type*} [CommRing R] (b u x1 x2 x3 : R) :
    semaevS3 (u ^ 6 * b) (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3) =
      u ^ 8 * semaevS3 b x1 x2 x3 := by
  unfold semaevS3
  ring

/-- Diagonal specialization to the negative 3-division polynomial `-ψ_3(x)`. -/
theorem semaevS3_diag_psi3 {R : Type*} [CommRing R] (b x : R) :
    semaevS3 b x x x = -(3 * x ^ 4 + 12 * b * x) := by
  unfold semaevS3
  ring

end R984

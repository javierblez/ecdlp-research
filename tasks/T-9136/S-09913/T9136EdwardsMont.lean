import Mathlib.Tactic

/-!
# T-9136 (`ECDLP.R391.H1`): bidirectional birational map between complete
Edwards and Montgomery forms

Standalone Lean 4 + Mathlib formalization over commutative rings and fields.
-/

namespace ECDLP.R391

/-- Complete Edwards equation `x^2 + y^2 = 1 + d*x^2*y^2`. -/
def EdwardsEq {R : Type*} [CommRing R] (d x y : R) : Prop :=
  x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Montgomery equation `4*v^2 = (1-d)*u^3 + 2*(1+d)*u^2 + (1-d)*u`. -/
def MontgomeryEq {R : Type*} [CommRing R] (d u v : R) : Prop :=
  4 * v ^ 2 = (1 - d) * u ^ 3 + 2 * (1 + d) * u ^ 2 + (1 - d) * u

/-- Field-level forward map `u = (1+y)/(1-y)`, `v = (1+y)/(x*(1-y))`. -/
def edwardsToMontU {K : Type*} [Field K] (y : K) : K := (1 + y) / (1 - y)
def edwardsToMontV {K : Type*} [Field K] (x y : K) : K :=
  (1 + y) / (x * (1 - y))

/-- Field-level inverse map `x = u/v`, `y = (u-1)/(u+1)`. -/
def montToEdwardsX {K : Type*} [Field K] (u v : K) : K := u / v
def montToEdwardsY {K : Type*} [Field K] (u : K) : K := (u - 1) / (u + 1)

/-- **`ECDLP.R391.H1`**: both cleared-denominator directions of the
birational equivalence hold over any commutative ring. -/
theorem H1 {R : Type*} [CommRing R] :
    (∀ d x y : R, EdwardsEq d x y →
      4 * (1 + y) ^ 2 * (1 - y) =
        (1 - d) * (1 + y) ^ 3 * x ^ 2 +
        2 * (1 + d) * (1 + y) ^ 2 * x ^ 2 * (1 - y) +
        (1 - d) * (1 + y) * x ^ 2 * (1 - y) ^ 2) ∧
    (∀ d u v : R, MontgomeryEq d u v →
      u ^ 2 * (u + 1) ^ 2 + (u - 1) ^ 2 * v ^ 2 =
        v ^ 2 * (u + 1) ^ 2 + d * u ^ 2 * (u - 1) ^ 2) := by
  constructor
  · intro d x y h
    unfold EdwardsEq at h
    have hfac :
        4 * (1 + y) ^ 2 * (1 - y) -
          ((1 - d) * (1 + y) ^ 3 * x ^ 2 +
            2 * (1 + d) * (1 + y) ^ 2 * x ^ 2 * (1 - y) +
            (1 - d) * (1 + y) * x ^ 2 * (1 - y) ^ 2) =
        -4 * (y + 1) * (x ^ 2 + y ^ 2 - 1 - d * x ^ 2 * y ^ 2) := by ring
    have hh : x ^ 2 + y ^ 2 - 1 - d * x ^ 2 * y ^ 2 = 0 := by
      linear_combination h
    rw [hh, mul_zero] at hfac
    exact sub_eq_zero.mp hfac
  · intro d u v h
    unfold MontgomeryEq at h
    have hfac :
        u ^ 2 * (u + 1) ^ 2 + (u - 1) ^ 2 * v ^ 2 -
          (v ^ 2 * (u + 1) ^ 2 + d * u ^ 2 * (u - 1) ^ 2) =
        -u * (4 * v ^ 2 - ((1 - d) * u ^ 3 + 2 * (1 + d) * u ^ 2 +
          (1 - d) * u)) := by ring
    have hzero : 4 * v ^ 2 - ((1 - d) * u ^ 3 + 2 * (1 + d) * u ^ 2 +
        (1 - d) * u) = 0 := by linear_combination h
    rw [hzero, mul_zero] at hfac
    exact sub_eq_zero.mp hfac

/-- Field-level forward curve preservation whenever `x != 0` and
`1 - y != 0`. -/
theorem H1_forward {K : Type*} [Field K] (d x y : K)
    (h : EdwardsEq d x y) (hx : x ≠ 0) (hy : 1 - y ≠ 0) :
    MontgomeryEq d (edwardsToMontU y) (edwardsToMontV x y) := by
  have hbase := H1.1 d x y h
  unfold MontgomeryEq edwardsToMontU edwardsToMontV
  field_simp [hx, hy]
  linear_combination hbase

/-- Field-level reverse curve preservation whenever `v != 0` and
`u + 1 != 0`. -/
theorem H1_reverse {K : Type*} [Field K] (d u v : K)
    (h : MontgomeryEq d u v) (hv : v ≠ 0) (hu : u + 1 ≠ 0) :
    EdwardsEq d (montToEdwardsX u v) (montToEdwardsY u) := by
  have hbase := H1.2 d u v h
  unfold EdwardsEq montToEdwardsX montToEdwardsY
  field_simp [hv, hu]
  linear_combination hbase

/-- Forward-then-reverse identity on the generic locus. -/
theorem H1_forward_reverse {K : Type*} [Field K] (_d x y : K)
    (hx : x ≠ 0) (hy1 : 1 - y ≠ 0) (hyp1 : 1 + y ≠ 0) (h2 : (2 : K) ≠ 0) :
    montToEdwardsX (edwardsToMontU y) (edwardsToMontV x y) = x ∧
    montToEdwardsY (edwardsToMontU y) = y := by
  unfold montToEdwardsX montToEdwardsY edwardsToMontU edwardsToMontV
  constructor
  · field_simp [hx, hy1, hyp1, h2]
  · field_simp [hy1, h2]
    have hnum : 1 + y - (1 - y) = 2 * y := by ring
    have hden : 1 + y + (1 - y) = (2 : K) := by ring
    rw [hnum, hden]
    field_simp [h2]

/-- Reverse-then-forward identity on the generic locus. -/
theorem H1_reverse_forward {K : Type*} [Field K] (_d u v : K)
    (hu0 : u ≠ 0) (hv : v ≠ 0) (hu1 : u + 1 ≠ 0) (h2 : (2 : K) ≠ 0) :
    edwardsToMontU (montToEdwardsY u) = u ∧
    edwardsToMontV (montToEdwardsX u v) (montToEdwardsY u) = v := by
  unfold edwardsToMontU edwardsToMontV montToEdwardsX montToEdwardsY
  constructor
  · field_simp [hu1, h2]
    have hnum : u + 1 + (u - 1) = 2 * u := by ring
    have hden : u + 1 - (u - 1) = (2 : K) := by ring
    rw [hnum, hden]
    field_simp [h2]
  · have h1py : 1 + (u - 1) / (u + 1) = 2 * u / (u + 1) := by
      field_simp [hu1]; ring
    have h1my : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by
      field_simp [hu1]; ring
    rw [h1py, h1my]
    field_simp [hu0, hv, hu1, h2]

end ECDLP.R391

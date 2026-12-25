import Mathlib.Tactic

/-!
# T-9137 (`ECDLP.R391.H2`): complete Edwards j-invariant and `d -> 1/d` symmetry

Standalone Lean 4 + Mathlib formalization over commutative rings and fields.
-/

namespace ECDLP.R391

/-- Cleared Edwards `j` numerator `16*(d^2 + 14*d + 1)^3`. -/
def edwardsJNum {R : Type*} [CommRing R] (d : R) : R :=
  16 * (d ^ 2 + 14 * d + 1) ^ 3

/-- Cleared Edwards `j` denominator `d*(1-d)^4`. -/
def edwardsJDen {R : Type*} [CommRing R] (d : R) : R :=
  d * (1 - d) ^ 4

/-- Montgomery `j` numerator `256*(A^2 - 3)^3` at `A = 2(1+d)/(1-d)`. -/
def montJNum {R : Type*} [CommRing R] (A : R) : R :=
  256 * (A ^ 2 - 3) ^ 3

/-- Montgomery `j` denominator `A^2 - 4`. -/
def montJDen {R : Type*} [CommRing R] (A : R) : R := A ^ 2 - 4

/-- **`ECDLP.R391.H2`**:
1. over any commutative ring, if `(1-d)*A = 2*(1+d)` then the two
   discriminant factorizations and cross-multiplied derivation identity
   `montJNum(A)*edwardsJDen(d) = edwardsJNum(d)*montJDen(A)` hold;
2. `d -> 1/d` symmetry: over any commutative ring, for an inverse `e`
   with `d*e = 1`, the cross-multiplied `j` fractions agree. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ d A : R, (1 - d) * A = 2 * (1 + d) →
      (1 - d) ^ 2 * (A ^ 2 - 3) = d ^ 2 + 14 * d + 1 ∧
      (1 - d) ^ 2 * (A ^ 2 - 4) = 16 * d ∧
      montJNum A * edwardsJDen d = edwardsJNum d * montJDen A) ∧
    (∀ d e : R, d * e = 1 →
      edwardsJNum e * edwardsJDen d = edwardsJNum d * edwardsJDen e) := by
  constructor
  · intro d A hA
    have h3 : (1 - d) ^ 2 * (A ^ 2 - 3) = d ^ 2 + 14 * d + 1 := by
      calc (1 - d) ^ 2 * (A ^ 2 - 3) =
          ((1 - d) * A) ^ 2 - 3 * (1 - d) ^ 2 := by ring
        _ = (2 * (1 + d)) ^ 2 - 3 * (1 - d) ^ 2 := by rw [hA]
        _ = d ^ 2 + 14 * d + 1 := by ring
    have h4 : (1 - d) ^ 2 * (A ^ 2 - 4) = 16 * d := by
      calc (1 - d) ^ 2 * (A ^ 2 - 4) =
          ((1 - d) * A) ^ 2 - 4 * (1 - d) ^ 2 := by ring
        _ = (2 * (1 + d)) ^ 2 - 4 * (1 - d) ^ 2 := by rw [hA]
        _ = 16 * d := by ring
    have hcross :
        montJNum A * edwardsJDen d = edwardsJNum d * montJDen A := by
      unfold montJNum edwardsJDen edwardsJNum montJDen
      have hcube : (d ^ 2 + 14 * d + 1) ^ 3 =
          (1 - d) ^ 6 * (A ^ 2 - 3) ^ 3 := by
        rw [← h3]
        ring
      calc 256 * (A ^ 2 - 3) ^ 3 * (d * (1 - d) ^ 4)
          = 16 * (A ^ 2 - 3) ^ 3 * (16 * d) * (1 - d) ^ 4 := by ring
        _ = 16 * (A ^ 2 - 3) ^ 3 * ((1 - d) ^ 2 * (A ^ 2 - 4)) *
              (1 - d) ^ 4 := by rw [h4]
        _ = 16 * (A ^ 2 - 4) * ((1 - d) ^ 6 * (A ^ 2 - 3) ^ 3) := by ring
        _ = 16 * (A ^ 2 - 4) * (d ^ 2 + 14 * d + 1) ^ 3 := by rw [hcube]
        _ = 16 * (d ^ 2 + 14 * d + 1) ^ 3 * (A ^ 2 - 4) := by ring
    exact ⟨h3, h4, hcross⟩
  · intro d e hde
    unfold edwardsJNum edwardsJDen
    have hnum : d ^ 6 * (e ^ 2 + 14 * e + 1) ^ 3 =
        (d ^ 2 + 14 * d + 1) ^ 3 := by
      have hbase : d ^ 2 * (e ^ 2 + 14 * e + 1) = d ^ 2 + 14 * d + 1 := by
        calc d ^ 2 * (e ^ 2 + 14 * e + 1) =
            (d * e) ^ 2 + 14 * (d * e) * d + d ^ 2 := by ring
          _ = d ^ 2 + 14 * d + 1 := by rw [hde]; ring
      calc d ^ 6 * (e ^ 2 + 14 * e + 1) ^ 3 =
          (d ^ 2 * (e ^ 2 + 14 * e + 1)) ^ 3 := by ring
        _ = (d ^ 2 + 14 * d + 1) ^ 3 := by rw [hbase]
    have hnum_e : (e ^ 2 + 14 * e + 1) ^ 3 =
        (d ^ 2 + 14 * d + 1) ^ 3 * e ^ 6 := by
      calc (e ^ 2 + 14 * e + 1) ^ 3 =
          1 * (e ^ 2 + 14 * e + 1) ^ 3 := by ring
        _ = (d ^ 6 * e ^ 6) * (e ^ 2 + 14 * e + 1) ^ 3 := by
            rw [show d ^ 6 * e ^ 6 = 1 by
              rw [← mul_pow, hde]; norm_num]
        _ = (d ^ 6 * (e ^ 2 + 14 * e + 1) ^ 3) * e ^ 6 := by ring
        _ = (d ^ 2 + 14 * d + 1) ^ 3 * e ^ 6 := by rw [hnum]
    have hden : d ^ 5 * (e * (1 - e) ^ 4) = (1 - d) ^ 4 := by
      have h1 : d * (1 - e) = d - 1 := by
        calc d * (1 - e) = d - d * e := by ring
          _ = d - 1 := by rw [hde]
      calc d ^ 5 * (e * (1 - e) ^ 4) =
          d ^ 4 * (d * e) * (1 - e) ^ 4 := by ring
        _ = d ^ 4 * (1 - e) ^ 4 := by rw [hde]; ring
        _ = (d * (1 - e)) ^ 4 := by ring
        _ = (d - 1) ^ 4 := by rw [h1]
        _ = (1 - d) ^ 4 := by ring
    have hden_e : e * (1 - e) ^ 4 = (1 - d) ^ 4 * e ^ 5 := by
      calc e * (1 - e) ^ 4 =
          1 * (e * (1 - e) ^ 4) := by ring
        _ = (d ^ 5 * e ^ 5) * (e * (1 - e) ^ 4) := by
            rw [show d ^ 5 * e ^ 5 = 1 by
              rw [← mul_pow, hde]; norm_num]
        _ = (d ^ 5 * (e * (1 - e) ^ 4)) * e ^ 5 := by ring
        _ = (1 - d) ^ 4 * e ^ 5 := by rw [hden]
    calc 16 * (e ^ 2 + 14 * e + 1) ^ 3 * (d * (1 - d) ^ 4)
        = 16 * ((d ^ 2 + 14 * d + 1) ^ 3 * e ^ 6) *
            (d * (1 - d) ^ 4) := by rw [hnum_e]
      _ = 16 * (d ^ 2 + 14 * d + 1) ^ 3 * (1 - d) ^ 4 *
            (d * e ^ 6) := by ring
      _ = 16 * (d ^ 2 + 14 * d + 1) ^ 3 * (1 - d) ^ 4 * e ^ 5 := by
          have hde6 : d * e ^ 6 = e ^ 5 := by
            calc d * e ^ 6 = (d * e) * e ^ 5 := by ring
              _ = e ^ 5 := by rw [hde]; ring
          rw [hde6]
      _ = 16 * (d ^ 2 + 14 * d + 1) ^ 3 *
            ((1 - d) ^ 4 * e ^ 5) := by ring
      _ = 16 * (d ^ 2 + 14 * d + 1) ^ 3 * (e * (1 - e) ^ 4) := by
          rw [hden_e]
      _ = 16 * (d ^ 2 + 14 * d + 1) ^ 3 * (e * (1 - e) ^ 4) := rfl

/-- Field-level derivation equality `j(M_A) = j(E_d)` from the
cross-multiplied ring identity and nonzero denominators. -/
theorem edwardsJ_eq_montJ {K : Type*} [Field K] (d A : K)
    (hA : (1 - d) * A = 2 * (1 + d))
    (hAm : montJDen A ≠ 0) (hEd : edwardsJDen d ≠ 0) :
    montJNum A / montJDen A = edwardsJNum d / edwardsJDen d := by
  have hcross := (H2.1 d A hA).2.2
  rw [div_eq_div_iff hAm hEd]
  exact hcross

/-- Field-level `d -> 1/d` symmetry of the Edwards j-invariant for an
inverse `e` with `d*e = 1`. -/
theorem edwardsJ_inv_sym {K : Type*} [Field K] (d e : K)
    (hde : d * e = 1) (hd : edwardsJDen d ≠ 0) (he : edwardsJDen e ≠ 0) :
    edwardsJNum d / edwardsJDen d = edwardsJNum e / edwardsJDen e := by
  have hcross := (H2.2 d e hde)
  rw [div_eq_div_iff hd he]
  exact hcross.symm

end ECDLP.R391

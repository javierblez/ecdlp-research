import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Classical Modular Polynomials `Phi_2(X, Y)` and `Phi_3(X, Y)`

Standalone Lean 4 + Mathlib formalization for `T-2663` (`D-02`):
1. Explicit bivariate integer definitions of the classical modular polynomials
   `Phi_2(X, Y)` and `Phi_3(X, Y)` over any commutative ring `R`, together with
   exact symmetry `Phi_l(X, Y) = Phi_l(Y, X)` and explicit univariate `Polynomial R`
   slices `phi2Poly j` and `phi3Poly j`.
2. Monicity and exact degrees `natDegree (phi2Poly j) = 3` and
   `natDegree (phi3Poly j) = 4` over any nontrivial commutative ring `R`.
3. Universal Kronecker congruences:
   - over `ℤ`: `2 ∣ (Phi_2(X, Y) - (X^2 - Y)(X - Y^2))` and
     `3 ∣ (Phi_3(X, Y) - (X^3 - Y)(X - Y^3))`;
   - over any commutative ring `R` with `CharP R 2` (resp. `CharP R 3`), and
     specifically over `ZMod 2` and `ZMod 3`:
     `Phi_2(X, Y) = (X^2 - Y)(X - Y^2)` and `Phi_3(X, Y) = (X^3 - Y)(X - Y^3)`.
4. All four exact CM specialization factorizations over any commutative ring `R`
   (both as evaluations and as `Polynomial R` identities) and over `ℤ`:
   - `Phi_2(0, Y) = (Y - 54000)^3` (`D = -12` neighbor `j = 54000`),
   - `Phi_2(1728, Y) = (Y - 1728) * (Y - 287496)^2` (`j = 1728` self-loop and `D = -16` neighbor `287496`),
   - `Phi_3(0, Y) = Y * (Y + 12288000)^3` (`j = 0` self-loop matching Velu `E_b -> E_{-27b}` and `D = -27` neighbor `-12288000`),
   - `Phi_3(1728, Y) = (Y^2 - 153542016 * Y - 1790957481984)^2` (class-field quadratic for `D = -36`).
5. Exact `D = -36` splitting criterion: over any field `F` where `(44330496 : F) ≠ 0`,
   `Phi_3(1728, Y)` has a root in `F` iff `3` is a square in `F`.
6. Short-Weierstrass `j`-invariant invariance under the `j = 0` Velu 3-isogeny
   `E_b -> E_{-27b}` and the `j = 1728` Velu 2-isogeny `E_a -> E_{-4a}`, matching
   the self-loop roots `Phi_3(0, 0) = 0` and `Phi_2(1728, 1728) = 0`.
7. Integral-domain root-count upper bounds `(phi2Poly j).roots.card ≤ 3` and
   `(phi3Poly j).roots.card ≤ 4` plus exact Elkies root-existence characterizations.
-/

namespace ModularPolynomialsPhi23

open Polynomial

section RingIdentities

variable {R : Type*} [CommRing R]

/-- Explicit classical modular polynomial `Phi_2(X, Y)` over any commutative ring `R`. -/
def phi2 (X Y : R) : R :=
  X ^ 3 + Y ^ 3 - X ^ 2 * Y ^ 2
  + 1488 * (X ^ 2 * Y + X * Y ^ 2)
  - 162000 * (X ^ 2 + Y ^ 2)
  + 40773375 * X * Y
  + 8748000000 * (X + Y)
  - 157464000000000

/-- Explicit classical modular polynomial `Phi_3(X, Y)` over any commutative ring `R`. -/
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

/-- Exact symmetry `Phi_2(X, Y) = Phi_2(Y, X)` in every commutative ring `R`. -/
theorem phi2_symm (X Y : R) : phi2 X Y = phi2 Y X := by
  unfold phi2
  ring

/-- Exact symmetry `Phi_3(X, Y) = Phi_3(Y, X)` in every commutative ring `R`. -/
theorem phi3_symm (X Y : R) : phi3 X Y = phi3 Y X := by
  unfold phi3
  ring

/-- Explicit Kronecker quotient polynomial for `Phi_2(X, Y) - (X^2 - Y)(X - Y^2) = 2 * Q_2(X, Y)`. -/
def phi2KroneckerQuot (X Y : R) : R :=
  744 * (X ^ 2 * Y + X * Y ^ 2)
  - 81000 * (X ^ 2 + Y ^ 2)
  + 20386688 * X * Y
  + 4374000000 * (X + Y)
  - 78732000000000

/-- Explicit Kronecker quotient polynomial for `Phi_3(X, Y) - (X^3 - Y)(X - Y^3) = 3 * Q_3(X, Y)`. -/
def phi3KroneckerQuot (X Y : R) : R :=
  744 * (X ^ 3 * Y ^ 2 + X ^ 2 * Y ^ 3)
  - 356652 * (X ^ 3 * Y + X * Y ^ 3)
  + 12288000 * (X ^ 3 + Y ^ 3)
  + 862639362 * X ^ 2 * Y ^ 2
  + 2966740992000 * (X ^ 2 * Y + X * Y ^ 2)
  + 150994944000000 * (X ^ 2 + Y ^ 2)
  - 256948655445333333 * X * Y
  + 618475290624000000000 * (X + Y)

/-- Exact universal Kronecker difference identity for `Phi_2` in every commutative ring `R`. -/
theorem phi2_sub_kronecker (X Y : R) :
    phi2 X Y - (X ^ 2 - Y) * (X - Y ^ 2) = 2 * phi2KroneckerQuot X Y := by
  unfold phi2 phi2KroneckerQuot
  ring

/-- Exact universal Kronecker difference identity for `Phi_3` in every commutative ring `R`. -/
theorem phi3_sub_kronecker (X Y : R) :
    phi3 X Y - (X ^ 3 - Y) * (X - Y ^ 3) = 3 * phi3KroneckerQuot X Y := by
  unfold phi3 phi3KroneckerQuot
  ring

/-- Universal Kronecker congruence `Phi_2(X, Y) = (X^2 - Y)(X - Y^2)` in any characteristic-2 ring. -/
theorem phi2_kronecker_char2 [CharP R 2] (X Y : R) :
    phi2 X Y = (X ^ 2 - Y) * (X - Y ^ 2) := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  have hsub := phi2_sub_kronecker X Y
  rw [h2, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- Universal Kronecker congruence `Phi_3(X, Y) = (X^3 - Y)(X - Y^3)` in any characteristic-3 ring. -/
theorem phi3_kronecker_char3 [CharP R 3] (X Y : R) :
    phi3 X Y = (X ^ 3 - Y) * (X - Y ^ 3) := by
  have h3 : (3 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 3
  have hsub := phi3_sub_kronecker X Y
  rw [h3, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- Exact CM factorization `Phi_2(0, Y) = (Y - 54000)^3` over any commutative ring `R`. -/
theorem phi2_zero_factor (Y : R) :
    phi2 0 Y = (Y - 54000) ^ 3 := by
  unfold phi2
  ring

/-- Exact CM factorization `Phi_2(1728, Y) = (Y - 1728)(Y - 287496)^2` over any commutative ring `R`. -/
theorem phi2_1728_factor (Y : R) :
    phi2 1728 Y = (Y - 1728) * (Y - 287496) ^ 2 := by
  unfold phi2
  ring

/-- Exact CM factorization `Phi_3(0, Y) = Y * (Y + 12288000)^3` over any commutative ring `R`. -/
theorem phi3_zero_factor (Y : R) :
    phi3 0 Y = Y * (Y + 12288000) ^ 3 := by
  unfold phi3
  ring

/-- Exact CM factorization `Phi_3(1728, Y) = (Y^2 - 153542016*Y - 1790957481984)^2` over `R`. -/
theorem phi3_1728_factor (Y : R) :
    phi3 1728 Y = (Y ^ 2 - 153542016 * Y - 1790957481984) ^ 2 := by
  unfold phi3
  ring

/-- Exact completing-the-square identity for the `D = -36` quadratic factor of `Phi_3(1728, Y)`. -/
theorem phi3_1728_quad_complete_square (Y : R) :
    Y ^ 2 - 153542016 * Y - 1790957481984 =
      (Y - 76771008) ^ 2 - 3 * 44330496 ^ 2 := by
  ring

/-- `j = 1728` has a rational 2-isogeny self-loop (`Phi_2(1728, 1728) = 0`). -/
theorem phi2_1728_self_loop : phi2 (1728 : R) 1728 = 0 := by
  rw [phi2_1728_factor]
  ring

/-- `j = 0` has a rational 3-isogeny self-loop (`Phi_3(0, 0) = 0`). -/
theorem phi3_zero_self_loop : phi3 (0 : R) 0 = 0 := by
  rw [phi3_zero_factor]
  ring

/-- `j = 54000` (`D = -12`) is a root of `Phi_2(0, Y)`. -/
theorem phi2_zero_54000 : phi2 (0 : R) 54000 = 0 := by
  rw [phi2_zero_factor]
  ring

/-- `j = -12288000` (`D = -27`) is a root of `Phi_3(0, Y)`. -/
theorem phi3_zero_neg12288000 : phi3 (0 : R) (-12288000) = 0 := by
  rw [phi3_zero_factor]
  ring

end RingIdentities

section IntAndZMod

/-- Over `ℤ`, `2` divides `Phi_2(X, Y) - (X^2 - Y)(X - Y^2)` identically. -/
theorem phi2_kronecker_int (X Y : ℤ) :
    (2 : ℤ) ∣ (phi2 X Y - (X ^ 2 - Y) * (X - Y ^ 2)) :=
  ⟨phi2KroneckerQuot X Y, phi2_sub_kronecker X Y⟩

/-- Over `ℤ`, `3` divides `Phi_3(X, Y) - (X^3 - Y)(X - Y^3)` identically. -/
theorem phi3_kronecker_int (X Y : ℤ) :
    (3 : ℤ) ∣ (phi3 X Y - (X ^ 3 - Y) * (X - Y ^ 3)) :=
  ⟨phi3KroneckerQuot X Y, phi3_sub_kronecker X Y⟩

/-- Universal Kronecker congruence `Phi_2(X, Y) = (X^2 - Y)(X - Y^2)` over `ZMod 2`. -/
theorem phi2_kronecker_zmod2 (X Y : ZMod 2) :
    phi2 X Y = (X ^ 2 - Y) * (X - Y ^ 2) :=
  phi2_kronecker_char2 X Y

/-- Universal Kronecker congruence `Phi_3(X, Y) = (X^3 - Y)(X - Y^3)` over `ZMod 3`. -/
theorem phi3_kronecker_zmod3 (X Y : ZMod 3) :
    phi3 X Y = (X ^ 3 - Y) * (X - Y ^ 3) :=
  phi3_kronecker_char3 X Y

/-- Integer specialization `Phi_2(0, Y) = (Y - 54000)^3` over `ℤ`. -/
theorem phi2_zero_factor_int (Y : ℤ) : phi2 0 Y = (Y - 54000) ^ 3 :=
  phi2_zero_factor Y

/-- Integer specialization `Phi_2(1728, Y) = (Y - 1728)(Y - 287496)^2` over `ℤ`. -/
theorem phi2_1728_factor_int (Y : ℤ) : phi2 1728 Y = (Y - 1728) * (Y - 287496) ^ 2 :=
  phi2_1728_factor Y

/-- Integer specialization `Phi_3(0, Y) = Y * (Y + 12288000)^3` over `ℤ`. -/
theorem phi3_zero_factor_int (Y : ℤ) : phi3 0 Y = Y * (Y + 12288000) ^ 3 :=
  phi3_zero_factor Y

/-- Integer specialization `Phi_3(1728, Y) = (Y^2 - 153542016*Y - 1790957481984)^2` over `ℤ`. -/
theorem phi3_1728_factor_int (Y : ℤ) :
    phi3 1728 Y = (Y ^ 2 - 153542016 * Y - 1790957481984) ^ 2 :=
  phi3_1728_factor Y

end IntAndZMod

section PolynomialSlices

variable {R : Type*} [CommRing R]

/-- Univariate slice `Phi_2(j, X) ∈ R[X]` for fixed `j ∈ R`. -/
noncomputable def phi2Poly (j : R) : Polynomial R :=
  X ^ 3
  + C (-j ^ 2 + 1488 * j - 162000) * X ^ 2
  + C (1488 * j ^ 2 + 40773375 * j + 8748000000) * X
  + C (j ^ 3 - 162000 * j ^ 2 + 8748000000 * j - 157464000000000)

/-- Univariate slice `Phi_3(j, X) ∈ R[X]` for fixed `j ∈ R`. -/
noncomputable def phi3Poly (j : R) : Polynomial R :=
  X ^ 4
  + C (-j ^ 3 + 2232 * j ^ 2 - 1069956 * j + 36864000) * X ^ 3
  + C (2232 * j ^ 3 + 2587918086 * j ^ 2 + 8900222976000 * j + 452984832000000) * X ^ 2
  + C (-1069956 * j ^ 3 + 8900222976000 * j ^ 2 - 770845966336000000 * j
      + 1855425871872000000000) * X
  + C (j ^ 4 + 36864000 * j ^ 3 + 452984832000000 * j ^ 2 + 1855425871872000000000 * j)

/-- Evaluating `phi2Poly j` at `y` equals `phi2 j y`. -/
theorem phi2Poly_eval (j y : R) : (phi2Poly j).eval y = phi2 j y := by
  unfold phi2Poly phi2
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- Evaluating `phi3Poly j` at `y` equals `phi3 j y`. -/
theorem phi3Poly_eval (j y : R) : (phi3Poly j).eval y = phi3 j y := by
  unfold phi3Poly phi3
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- `phi2Poly j` has exact degree 3 and is monic for every `j` in any nontrivial ring `R`. -/
theorem phi2Poly_natDegree_and_monic [Nontrivial R] (j : R) :
    (phi2Poly j).natDegree = 3 ∧ (phi2Poly j).Monic := by
  unfold phi2Poly
  set q : Polynomial R :=
    C (-j ^ 2 + 1488 * j - 162000) * X ^ 2
    + C (1488 * j ^ 2 + 40773375 * j + 8748000000) * X
    + C (j ^ 3 - 162000 * j ^ 2 + 8748000000 * j - 157464000000000)
  have hdeg_q : q.degree < ((X : Polynomial R) ^ 3).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · calc
          (C (-j ^ 2 + 1488 * j - 162000) * X ^ 2).degree
              ≤ (C (-j ^ 2 + 1488 * j - 162000)).degree + ((X : Polynomial R) ^ 2).degree :=
                degree_mul_le _ _
          _ ≤ (0 : WithBot ℕ) + ((2 : ℕ) : WithBot ℕ) :=
                add_le_add degree_C_le (degree_X_pow_le 2)
          _ < ((3 : ℕ) : WithBot ℕ) := by decide
      · calc
          (C (1488 * j ^ 2 + 40773375 * j + 8748000000) * X).degree
              ≤ (C (1488 * j ^ 2 + 40773375 * j + 8748000000)).degree + (X : Polynomial R).degree :=
                degree_mul_le _ _
          _ ≤ (0 : WithBot ℕ) + ((1 : ℕ) : WithBot ℕ) :=
                add_le_add degree_C_le degree_X_le
          _ < ((3 : ℕ) : WithBot ℕ) := by decide
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have hmon : ((X : Polynomial R) ^ 3 + q).Monic := (monic_X_pow 3).add_of_left hdeg_q
  have hdeg : ((X : Polynomial R) ^ 3 + q).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_degree_lt hdeg_q, natDegree_X_pow]
  have heq :
      X ^ 3
      + C (-j ^ 2 + 1488 * j - 162000) * X ^ 2
      + C (1488 * j ^ 2 + 40773375 * j + 8748000000) * X
      + C (j ^ 3 - 162000 * j ^ 2 + 8748000000 * j - 157464000000000) = X ^ 3 + q := by
    simp only [q]
    ring
  rw [heq]
  exact ⟨hdeg, hmon⟩

/-- `phi3Poly j` has exact degree 4 and is monic for every `j` in any nontrivial ring `R`. -/
theorem phi3Poly_natDegree_and_monic [Nontrivial R] (j : R) :
    (phi3Poly j).natDegree = 4 ∧ (phi3Poly j).Monic := by
  unfold phi3Poly
  set q : Polynomial R :=
    C (-j ^ 3 + 2232 * j ^ 2 - 1069956 * j + 36864000) * X ^ 3
    + C (2232 * j ^ 3 + 2587918086 * j ^ 2 + 8900222976000 * j + 452984832000000) * X ^ 2
    + C (-1069956 * j ^ 3 + 8900222976000 * j ^ 2 - 770845966336000000 * j
        + 1855425871872000000000) * X
    + C (j ^ 4 + 36864000 * j ^ 3 + 452984832000000 * j ^ 2 + 1855425871872000000000 * j)
  have hdeg_q : q.degree < ((X : Polynomial R) ^ 4).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · calc
            (C (-j ^ 3 + 2232 * j ^ 2 - 1069956 * j + 36864000) * X ^ 3).degree
                ≤ (C (-j ^ 3 + 2232 * j ^ 2 - 1069956 * j + 36864000)).degree
                  + ((X : Polynomial R) ^ 3).degree := degree_mul_le _ _
            _ ≤ (0 : WithBot ℕ) + ((3 : ℕ) : WithBot ℕ) :=
                  add_le_add degree_C_le (degree_X_pow_le 3)
            _ < ((4 : ℕ) : WithBot ℕ) := by decide
        · calc
            (C (2232 * j ^ 3 + 2587918086 * j ^ 2 + 8900222976000 * j + 452984832000000) * X ^ 2).degree
                ≤ (C (2232 * j ^ 3 + 2587918086 * j ^ 2 + 8900222976000 * j + 452984832000000)).degree
                  + ((X : Polynomial R) ^ 2).degree := degree_mul_le _ _
            _ ≤ (0 : WithBot ℕ) + ((2 : ℕ) : WithBot ℕ) :=
                  add_le_add degree_C_le (degree_X_pow_le 2)
            _ < ((4 : ℕ) : WithBot ℕ) := by decide
      · calc
          (C (-1069956 * j ^ 3 + 8900222976000 * j ^ 2 - 770845966336000000 * j
              + 1855425871872000000000) * X).degree
              ≤ (C (-1069956 * j ^ 3 + 8900222976000 * j ^ 2 - 770845966336000000 * j
                  + 1855425871872000000000)).degree + (X : Polynomial R).degree := degree_mul_le _ _
          _ ≤ (0 : WithBot ℕ) + ((1 : ℕ) : WithBot ℕ) :=
                add_le_add degree_C_le degree_X_le
          _ < ((4 : ℕ) : WithBot ℕ) := by decide
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have hmon : ((X : Polynomial R) ^ 4 + q).Monic := (monic_X_pow 4).add_of_left hdeg_q
  have hdeg : ((X : Polynomial R) ^ 4 + q).natDegree = 4 := by
    rw [natDegree_add_eq_left_of_degree_lt hdeg_q, natDegree_X_pow]
  have heq :
      X ^ 4
      + C (-j ^ 3 + 2232 * j ^ 2 - 1069956 * j + 36864000) * X ^ 3
      + C (2232 * j ^ 3 + 2587918086 * j ^ 2 + 8900222976000 * j + 452984832000000) * X ^ 2
      + C (-1069956 * j ^ 3 + 8900222976000 * j ^ 2 - 770845966336000000 * j
          + 1855425871872000000000) * X
      + C (j ^ 4 + 36864000 * j ^ 3 + 452984832000000 * j ^ 2 + 1855425871872000000000 * j)
      = X ^ 4 + q := by
    simp only [q]
    ring
  rw [heq]
  exact ⟨hdeg, hmon⟩

/-- Polynomial identity `phi2Poly 0 = (X - 54000)^3` in `R[X]`. -/
theorem phi2Poly_zero_eq :
    phi2Poly (0 : R) = (X - C 54000) ^ 3 := by
  unfold phi2Poly
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_ofNat]
  ring

/-- Polynomial identity `phi2Poly 1728 = (X - 1728) * (X - 287496)^2` in `R[X]`. -/
theorem phi2Poly_1728_eq :
    phi2Poly (1728 : R) = (X - C 1728) * (X - C 287496) ^ 2 := by
  unfold phi2Poly
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_ofNat]
  ring

/-- Polynomial identity `phi3Poly 0 = X * (X + 12288000)^3` in `R[X]`. -/
theorem phi3Poly_zero_eq :
    phi3Poly (0 : R) = X * (X + C 12288000) ^ 3 := by
  unfold phi3Poly
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_ofNat]
  ring

/-- Polynomial identity `phi3Poly 1728 = (X^2 - 153542016*X - 1790957481984)^2` in `R[X]`. -/
theorem phi3Poly_1728_eq :
    phi3Poly (1728 : R) = (X ^ 2 - C 153542016 * X - C 1790957481984) ^ 2 := by
  unfold phi3Poly
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_ofNat]
  ring

end PolynomialSlices

section FieldRootBoundsAndElkies

variable {F : Type*} [Field F]

/-- Over any field `F`, `phi2Poly j` is nonzero. -/
theorem phi2Poly_ne_zero (j : F) : phi2Poly j ≠ 0 :=
  (phi2Poly_natDegree_and_monic j).2.ne_zero

/-- Over any field `F`, `phi3Poly j` is nonzero. -/
theorem phi3Poly_ne_zero (j : F) : phi3Poly j ≠ 0 :=
  (phi3Poly_natDegree_and_monic j).2.ne_zero

/-- Over any field `F`, `Phi_2(j, Y)` has at most `l + 1 = 3` roots (counted with multiplicity). -/
theorem phi2Poly_roots_card_le (j : F) : (phi2Poly j).roots.card ≤ 3 := by
  calc
    (phi2Poly j).roots.card ≤ (phi2Poly j).natDegree := card_roots' _
    _ = 3 := (phi2Poly_natDegree_and_monic j).1

/-- Over any field `F`, `Phi_3(j, Y)` has at most `l + 1 = 4` roots (counted with multiplicity). -/
theorem phi3Poly_roots_card_le (j : F) : (phi3Poly j).roots.card ≤ 4 := by
  calc
    (phi3Poly j).roots.card ≤ (phi3Poly j).natDegree := card_roots' _
    _ = 4 := (phi3Poly_natDegree_and_monic j).1

/-- Root membership equivalence for `Phi_2(j, Y)` over any field `F`. -/
theorem phi2Poly_mem_roots_iff (j y : F) :
    y ∈ (phi2Poly j).roots ↔ phi2 j y = 0 := by
  rw [mem_roots (phi2Poly_ne_zero j), IsRoot.def, phi2Poly_eval]

/-- Root membership equivalence for `Phi_3(j, Y)` over any field `F`. -/
theorem phi3Poly_mem_roots_iff (j y : F) :
    y ∈ (phi3Poly j).roots ↔ phi3 j y = 0 := by
  rw [mem_roots (phi3Poly_ne_zero j), IsRoot.def, phi3Poly_eval]

/-- Exact root characterization of `Phi_2(0, Y)` over any field `F`: unique root `54000`. -/
theorem phi2_zero_root_iff (y : F) :
    phi2 0 y = 0 ↔ y = 54000 := by
  rw [phi2_zero_factor, pow_eq_zero_iff (by norm_num : 3 ≠ 0), sub_eq_zero]

/-- Exact root characterization of `Phi_2(1728, Y)` over any field `F`. -/
theorem phi2_1728_root_iff (y : F) :
    phi2 1728 y = 0 ↔ y = 1728 ∨ y = 287496 := by
  rw [phi2_1728_factor, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
    sub_eq_zero, sub_eq_zero]

/-- Exact root characterization of `Phi_3(0, Y)` over any field `F`. -/
theorem phi3_zero_root_iff (y : F) :
    phi3 0 y = 0 ↔ y = 0 ∨ y = -12288000 := by
  rw [phi3_zero_factor, mul_eq_zero, pow_eq_zero_iff (by norm_num : 3 ≠ 0),
    add_eq_zero_iff_eq_neg]

/-- Exact root characterization of `Phi_3(1728, Y)` via the `D = -36` square equation. -/
theorem phi3_1728_root_iff (y : F) :
    phi3 1728 y = 0 ↔ (y - 76771008) ^ 2 = 3 * 44330496 ^ 2 := by
  rw [phi3_1728_factor, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
    phi3_1728_quad_complete_square, sub_eq_zero]

/-- Exact Elkies/class-field splitting criterion for `Phi_3(1728, Y)`:
whenever `44330496 ≠ 0` in `F`, `Phi_3(1728, Y)` has an `F`-rational root if and only if
`3` is a square in `F` (corresponding to splitting of `p` in `ℚ(√3)`, the Hilbert class field
of discriminant `D = -36`). -/
theorem phi3_1728_has_root_iff_isSquare_three (hc : (44330496 : F) ≠ 0) :
    (∃ y : F, phi3 1728 y = 0) ↔ ∃ s : F, s ^ 2 = 3 := by
  constructor
  · rintro ⟨y, hy⟩
    rw [phi3_1728_root_iff] at hy
    refine ⟨(y - 76771008) / 44330496, ?_⟩
    rw [div_pow, hy, mul_div_cancel_right₀ _ (pow_ne_zero 2 hc)]
  · rintro ⟨s, hs⟩
    refine ⟨76771008 + 44330496 * s, ?_⟩
    rw [phi3_1728_root_iff]
    have hcalc : (76771008 + 44330496 * s - 76771008) ^ 2 = s ^ 2 * 44330496 ^ 2 := by ring
    rw [hcalc, hs]

/-- Short-Weierstrass `j`-invariant `j(a, b) = 1728 * (4 a^3) / (4 a^3 + 27 b^2)` over a field `F`. -/
def shortWeierstrassJ (a b : F) : F :=
  1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)

/-- Every `j = 0` curve `E_b : y^2 = x^3 + b` has `j`-invariant `0`. -/
theorem shortWeierstrassJ_zero_a (b : F) : shortWeierstrassJ 0 b = 0 := by
  unfold shortWeierstrassJ
  simp

/-- The Velu 3-isogeny `E_b -> E_{-27b}` preserves `j = 0` and satisfies `Phi_3(j(E_b), j(E_{-27b})) = 0`. -/
theorem velu3_j0_satisfies_phi3 (b : F) :
    phi3 (shortWeierstrassJ 0 b) (shortWeierstrassJ 0 (-27 * b)) = 0 := by
  rw [shortWeierstrassJ_zero_a, shortWeierstrassJ_zero_a]
  exact phi3_zero_self_loop

/-- Every smooth `j = 1728` curve `E_a : y^2 = x^3 + a x` (`4 a^3 ≠ 0`) has `j`-invariant `1728`. -/
theorem shortWeierstrassJ_zero_b {a : F} (h4a : 4 * a ^ 3 ≠ 0) :
    shortWeierstrassJ a 0 = 1728 := by
  unfold shortWeierstrassJ
  have hden : 4 * a ^ 3 + 27 * (0 : F) ^ 2 = 4 * a ^ 3 := by ring
  rw [hden, mul_div_cancel_right₀ _ h4a]

/-- The Velu 2-isogeny `E_a -> E_{-4a}` preserves `j = 1728` and satisfies `Phi_2(j(E_a), j(E_{-4a})) = 0`. -/
theorem velu2_j1728_satisfies_phi2 {a : F} (h4a : 4 * a ^ 3 ≠ 0) (h2 : (2 : F) ≠ 0) :
    phi2 (shortWeierstrassJ a 0) (shortWeierstrassJ (-4 * a) 0) = 0 := by
  have h4a' : 4 * (-4 * a) ^ 3 ≠ 0 := by
    have hpow : 4 * (-4 * a) ^ 3 = -(2 ^ 6) * (4 * a ^ 3) := by ring
    rw [hpow]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 6 h2)) h4a
  rw [shortWeierstrassJ_zero_b h4a, shortWeierstrassJ_zero_b h4a']
  exact phi2_1728_self_loop

end FieldRootBoundsAndElkies

end ModularPolynomialsPhi23

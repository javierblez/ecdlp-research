import Mathlib.Tactic

namespace ECDLP
namespace R1137

/-!
# R1137 Step 2: AGM representation-extraction and SLP overhead conservation
(`ECDLP.R1137.H2`)

## Scope / model

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a x + b` (`p > 3`,
`4 a^3 + 27 b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order `r`.
An algebraic adversary or straight-line program (SLP) performs `T` group
operations of unit cost `C_grp >= 1` and outputs `m >= 1` group elements
accompanied by AGM linear representations `(alpha_j, beta_j)` of scalar cost
`C_rep >= 2`.  Total work satisfies
`W_alg >= T * C_grp + m * C_rep`, while Step 1 yields `r <= 2 c T^2`
for `c >= 1`.

## Claim and separation

We prove `2 c W_alg^2 >= C_grp^2 r + 2 c (m C_rep)^2` and
`2 c W_alg^2 >= r`.  The inequality separates the algebraic group-operation
cost term `C_grp^2 r` from the representation-extraction overhead
`2 c (m C_rep)^2`; both are absorbed by `2 c W_alg^2` via
`A = T C_grp`, `B = m C_rep`, `W_alg >= A + B`, and `(A + B)^2 >= A^2 + B^2`.

Evidence label: **proved** (zero `sorry`, standard axioms only), conditional
on the SLP work lower bound and the Step-1 bound `r <= 2 c T^2`.
-/

/-- `ECDLP.R1137.H2`: AGM representation-extraction and SLP overhead
conservation. -/
theorem H2 (r T m c C_grp C_rep W_alg : Nat)
    (hc : 1 <= c)
    (_hm : 1 <= m)
    (hCg : 1 <= C_grp)
    (_hCr : 2 <= C_rep)
    (hW : W_alg >= T * C_grp + m * C_rep)
    (hr : r <= 2 * c * T ^ 2) :
    2 * c * W_alg ^ 2 >= C_grp ^ 2 * r + 2 * c * (m * C_rep) ^ 2 ∧
      2 * c * W_alg ^ 2 >= r := by
  have _ := hc
  let A := T * C_grp
  let B := m * C_rep
  have hWsq : W_alg ^ 2 >= (A + B) ^ 2 := by
    have h := Nat.pow_le_pow_left hW 2
    simpa [A, B, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  have hgroup : C_grp ^ 2 * r <= 2 * c * A ^ 2 := by
    have hmul : C_grp ^ 2 * r <= C_grp ^ 2 * (2 * c * T ^ 2) :=
      Nat.mul_le_mul_left (C_grp ^ 2) hr
    have heq : C_grp ^ 2 * (2 * c * T ^ 2) = 2 * c * A ^ 2 := by
      dsimp [A]
      ring
    rw [heq] at hmul
    exact hmul
  have hsq_mono : A ^ 2 + B ^ 2 <= (A + B) ^ 2 := by
    have hEq : (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B := by ring
    rw [hEq]
    exact Nat.le_add_right _ _
  have hmono : 2 * c * (A ^ 2 + B ^ 2) <= 2 * c * (A + B) ^ 2 :=
    Nat.mul_le_mul_left (2 * c) hsq_mono
  have hsum : C_grp ^ 2 * r + 2 * c * B ^ 2 <=
      2 * c * (A ^ 2 + B ^ 2) := by
    have h : 2 * c * (A ^ 2 + B ^ 2) =
        2 * c * A ^ 2 + 2 * c * B ^ 2 := by ring
    rw [h]
    exact Nat.add_le_add_right hgroup (2 * c * B ^ 2)
  have hfirst : 2 * c * W_alg ^ 2 >=
      C_grp ^ 2 * r + 2 * c * (m * C_rep) ^ 2 := by
    have hW2 : 2 * c * (A + B) ^ 2 <= 2 * c * W_alg ^ 2 :=
      Nat.mul_le_mul_left (2 * c) hWsq
    have hB : (m * C_rep) = B := rfl
    rw [hB]
    exact le_trans (le_trans hsum hmono) hW2
  have hCg2 : 1 <= C_grp ^ 2 := by
    have h := Nat.pow_le_pow_left hCg 2
    simpa using h
  have hr_le : r <= C_grp ^ 2 * r := by
    have h := Nat.mul_le_mul_right r hCg2
    simpa using h
  have hsecond : 2 * c * W_alg ^ 2 >= r :=
    le_trans (le_trans hr_le (Nat.le_add_right (C_grp ^ 2 * r)
      (2 * c * (m * C_rep) ^ 2))) hfirst
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1137.H2`. -/
theorem main (r T m c C_grp C_rep W_alg : Nat)
    (hc : 1 <= c)
    (hm : 1 <= m)
    (hCg : 1 <= C_grp)
    (hCr : 2 <= C_rep)
    (hW : W_alg >= T * C_grp + m * C_rep)
    (hr : r <= 2 * c * T ^ 2) :
    2 * c * W_alg ^ 2 >= C_grp ^ 2 * r + 2 * c * (m * C_rep) ^ 2 ∧
      2 * c * W_alg ^ 2 >= r :=
  H2 r T m c C_grp C_rep W_alg hc hm hCg hCr hW hr

end R1137
end ECDLP

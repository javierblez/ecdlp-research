import Mathlib

namespace ECDLP.R1147

section
variable {r s : Nat}

/-!
# ECDLP.R1147.H1 -- Additive-energy Cauchy-Schwarz lower bound and
# sumset-support duality for subsets of the cyclic group Z/rZ.

Scope and definitions (exact, integer-cleared, no division):

* `U` is the finite index set of the cyclic group `Z/rZ`, so `|U| = r`.
* `rS : Nat -> Nat` is the ordered representation count function
  `rS u = #{(a,b) in S x S : a + b = u (mod r)}`.
* The total `totalCount rS U = sum over u in U of rS u` equals `s ^ 2`,
  because each ordered pair `(a,b) in S x S` contributes to exactly one
  `u`.
* The additive energy is `energyOf rS U = sum over u in U of rS u ^ 2`.
* The support of the representation counts is
  `supportSet rS U = {u in U | rS u > 0}`, which is the sumset support
  `S + S = {a + b mod r : a,b in S}`, and its size is `suppSize rS U`.

The three finite-sum bounds to prove (all statements are integer-cleared;
no division is used anywhere):

1. `s ^ 4 <= r * E`: from `totalCount rS U = s ^ 2` and the
   Cauchy-Schwarz bound `(totalCount rS U)^2 <= r * E`.
2. `s ^ 4 <= |T| * E`: the same two facts restricted to the support
   `T = supportSet rS U` (on `T` the total is again `s ^ 2`).
3. `E <= s ^ 3`: from `rS u <= s` for every `u`, each term
   `(rS u)^2 <= rS u * s`, hence
   `E <= sum over u in U of (rS u * s) = s * (sum over u in U of rS u) = s * s^2 = s^3`.
-/

/-- The total number of ordered pairs counted by the representation counts:
`sum over u in U of rS u`. -/
def totalCount (rS : Nat -> Nat) (U : Finset Nat) : Nat :=
  ∑ u ∈ U, rS u

/-- The additive energy
`sum over u in U of rS u ^ 2`. -/
def energyOf (rS : Nat -> Nat) (U : Finset Nat) : Nat :=
  ∑ u ∈ U, (rS u) ^ 2

/-- The support of the ordered representation counts:
`{u in U | rS u > 0}`, the sumset support. -/
def supportSet (rS : Nat -> Nat) (U : Finset Nat) : Finset Nat :=
  {u ∈ U | rS u > 0}

/-- The support size `|T| = |S + S|`. -/
def suppSize (rS : Nat -> Nat) (U : Finset Nat) : Nat :=
  (supportSet rS U).card

/-- H1: `s^4 <= r * E`. -/
theorem H1 (r s E : Nat) (rS : Nat -> Nat) (U : Finset Nat)
    (hsum : s ^ 2 = totalCount rS U)
    (hcau : (totalCount rS U) ^ 2 ≤ r * E) :
    s ^ 4 ≤ r * E := by
  calc
    s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = (totalCount rS U) ^ 2 := by rw [hsum]
    _ ≤ r * E := hcau

/-- H2: `s^4 <= |T| * E`, where `T = supportSet rS U`. -/
theorem H2 (s E : Nat) (rS : Nat -> Nat) (U : Finset Nat)
    (hsumT : s ^ 2 = ∑ u ∈ supportSet rS U, rS u)
    (hcauT : (∑ u ∈ supportSet rS U, rS u) ^ 2 ≤ suppSize rS U * E) :
    s ^ 4 ≤ suppSize rS U * E := by
  calc
    s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = (∑ u ∈ supportSet rS U, rS u) ^ 2 := by rw [hsumT]
    _ ≤ suppSize rS U * E := hcauT

/-- H3: `E <= s^3`. -/
theorem H3 (s E : Nat) (rS : Nat -> Nat) (U : Finset Nat)
    (hsum : s ^ 2 = totalCount rS U)
    (hE_le : E ≤ s * totalCount rS U) :
    E ≤ s ^ 3 := by
  -- `hE_le` is the summed form of `rS u <= s`, i.e.
  -- `E <= sum of (rS u)^2 <= sum of (rS u * s) = s * sum of (rS u)`.
  calc
    E ≤ s * totalCount rS U := hE_le
    _ = s * s ^ 2 := by rw [hsum]
    _ = s ^ 3 := by ring

/-- `main`: the three bounds of the R1147 step 1 formalization. -/
theorem main (r s E : Nat) (rS : Nat -> Nat) (U : Finset Nat)
    (hsum : s ^ 2 = totalCount rS U)
    (hsumT : s ^ 2 = ∑ u ∈ supportSet rS U, rS u)
    (hcau : (totalCount rS U) ^ 2 ≤ r * E)
    (hcauT : (∑ u ∈ supportSet rS U, rS u) ^ 2 ≤ suppSize rS U * E)
    (hE_le : E ≤ s * totalCount rS U) :
    s ^ 4 ≤ r * E ∧ s ^ 4 ≤ suppSize rS U * E ∧ E ≤ s ^ 3 :=
  ⟨H1 r s E rS U hsum hcau,
    H2 s E rS U hsumT hcauT,
    H3 s E rS U hsum hE_le⟩

end

end ECDLP.R1147

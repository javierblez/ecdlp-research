import Mathlib.Tactic

namespace ECDLP
namespace R1135

/-! # R1135 Step 3: Average-case collapse (`ECDLP.R1135.H3`)

Model assumptions (evidence status: proved algebraic collapse implication):
* General prime-field curve $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$,
  discriminant nonzero) with prime-order subgroup of order $r$.
* Bounded amplification factor $K\le c$ and average-case work conservation
  `4 * K^2 * C_avg^2 >= r`.

`H3` proves `4 * c^2 * C_avg^2 >= r`, and at `K = 1` (exact average-case
solver) `4 * C_avg^2 >= r`.
-/

/-- `ECDLP.R1135.H3`: average-case collapse under bounded amplification. -/
theorem H3 (r K c C_avg : Nat)
    (hKc : K <= c)
    (hbase : 4 * K ^ 2 * C_avg ^ 2 >= r) :
    4 * c ^ 2 * C_avg ^ 2 >= r ∧
      (K = 1 -> 4 * C_avg ^ 2 >= r) := by
  have hsq : K ^ 2 <= c ^ 2 := Nat.pow_le_pow_left hKc 2
  have hmul : 4 * K ^ 2 * C_avg ^ 2 <= 4 * c ^ 2 * C_avg ^ 2 := by
    have h := Nat.mul_le_mul_right (C_avg ^ 2) hsq
    have h4 := Nat.mul_le_mul_left 4 h
    simpa [Nat.mul_assoc] using h4
  have hfirst : 4 * c ^ 2 * C_avg ^ 2 >= r := le_trans hbase hmul
  refine ⟨hfirst, ?_⟩
  intro hK1
  subst K
  simpa using hbase

/-- `main` alias for `H3`. -/
theorem main (r K c C_avg : Nat)
    (hKc : K <= c)
    (hbase : 4 * K ^ 2 * C_avg ^ 2 >= r) :
    4 * c ^ 2 * C_avg ^ 2 >= r ∧
      (K = 1 -> 4 * C_avg ^ 2 >= r) :=
  H3 r K c C_avg hKc hbase

end R1135
end ECDLP

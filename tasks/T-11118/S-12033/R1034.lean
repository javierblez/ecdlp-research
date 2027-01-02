import Mathlib.Tactic

namespace ECDLP
namespace R1034

/-!
# R1034 Step 3: `G_6`-quotient average-case `Omega(sqrt(r/6))` collapse
(`ECDLP.R1034.H3`)

Context: prime-order `j = 0` CM curve family
`E_b / F_p : y^2 = x^3 + b`, `p = 2^k - c ≡ 1 (mod 3)`, `b ≠ 0`,
prime order `r = #E_b(F_p) > 3`, cofactor `h = 1`, `phi(x,y) = (beta x, y)`
with `beta^2 + beta + 1 = 0 mod p`, `G_6 = <-1, phi>`.

From the Step-2 average-case bound
`24 * c * K^2 * C_avg^2 >= r - 1` and bounded amplification factor `K <= k0`,
bounded-amplification average-case work cannot drop below the same
`Omega(sqrt(r/6))` floor:
`24 * c * k0^2 * C_avg^2 >= r - 1`.  At `K = 1` (exact average-case solver),
this specializes to `24 * c * C_avg^2 >= r - 1`.

Evidence status: proved algebraic collapse implication conditional on the
Step-2 bound and `K <= k0`.
-/

/-- `ECDLP.R1034.H3`: `G_6`-quotient average-case `Omega(sqrt(r/6))` collapse
under bounded amplification `K <= k0`, with exact `K = 1` specialization. -/
theorem H3 (r K k0 c C_avg : Nat)
    (hK : K <= k0)
    (hbase : 24 * c * K ^ 2 * C_avg ^ 2 >= r - 1) :
    24 * c * k0 ^ 2 * C_avg ^ 2 >= r - 1 ∧
      (K = 1 -> 24 * c * C_avg ^ 2 >= r - 1) := by
  have hsq : K ^ 2 <= k0 ^ 2 := Nat.pow_le_pow_left hK 2
  have hmul : 24 * c * K ^ 2 * C_avg ^ 2 <=
      24 * c * k0 ^ 2 * C_avg ^ 2 := by
    have h := Nat.mul_le_mul_right (C_avg ^ 2) hsq
    have h24 := Nat.mul_le_mul_left (24 * c) h
    simpa [Nat.mul_assoc] using h24
  have hfirst : 24 * c * k0 ^ 2 * C_avg ^ 2 >= r - 1 :=
    le_trans hbase hmul
  refine ⟨hfirst, ?_⟩
  intro hK1
  subst K
  simpa using hbase

/-- `main` alias for `ECDLP.R1034.H3`. -/
theorem main (r K k0 c C_avg : Nat)
    (hK : K <= k0)
    (hbase : 24 * c * K ^ 2 * C_avg ^ 2 >= r - 1) :
    24 * c * k0 ^ 2 * C_avg ^ 2 >= r - 1 ∧
      (K = 1 -> 24 * c * C_avg ^ 2 >= r - 1) :=
  H3 r K k0 c C_avg hK hbase

end R1034
end ECDLP

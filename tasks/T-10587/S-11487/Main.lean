/-
T-10587: R1111 Step 2 — Randomized Bit-Splitting Amplification Conservation
(`ECDLP.R1111.H2`)

General prime-field elliptic curves E/F_p : y^2 = x^3 + a*x + b (p > 3,
4*a^3 + 27*b^2 != 0 mod p) with prime-order subgroup <P> of order r.
For randomized bit-partition splitting (Coppersmith / Stinson random halving,
etc.) with k >= 1 independent trials, per-trial success probability at least
1/k, and per-trial group-operation work T satisfying the per-trial floor
T^2 >= S1 * S2 (where S1, S2 are the two half-space sizes), the total
worst-case work is W_split = k * T.  We prove:
  (1) W_split >= T (per-trial work is distinguished from total work), and
  (2) W_split^2 >= k^2 * (S1 * S2) and W_split^2 >= k * (S1 * S2).
The second inequality follows from the first together with k >= 1, so the
probabilistic k-trial overhead scales total work linearly in k.
-/

import Mathlib.Tactic

namespace ECDLP.R1111

/-- Per-trial work T is at most the total k-trial work W_split = k*T. -/
theorem H2_total_ge_trial (k T W_split : Nat)
    (hk : k >= 1)
    (hW : W_split = k * T) :
    W_split >= T := by
  rw [hW]
  calc T = 1 * T := (Nat.one_mul T).symm
    _ <= k * T := Nat.mul_le_mul_right T hk

/-- Squared amplification: W_split^2 >= k^2 * (S1 * S2). -/
theorem H2_quadratic (k T S1 S2 W_split : Nat)
    (hW : W_split = k * T)
    (hfloor : T ^ 2 >= S1 * S2) :
    W_split ^ 2 >= k ^ 2 * (S1 * S2) := by
  rw [hW]
  have hsq : (k * T) ^ 2 = k ^ 2 * T ^ 2 := by
    ring
  rw [hsq]
  exact Nat.mul_le_mul_left (k ^ 2) hfloor

/-- Linear-in-k amplification: W_split^2 >= k * (S1 * S2). -/
theorem H2_linear (k T S1 S2 W_split : Nat)
    (hk : k >= 1)
    (hW : W_split = k * T)
    (hfloor : T ^ 2 >= S1 * S2) :
    W_split ^ 2 >= k * (S1 * S2) := by
  have hquad : W_split ^ 2 >= k ^ 2 * (S1 * S2) :=
    H2_quadratic k T S1 S2 W_split hW hfloor
  have hk2 : k <= k ^ 2 := by
    have hmul : k * 1 <= k * k := Nat.mul_le_mul_left k hk
    simpa [pow_two, Nat.mul_one] using hmul
  have hmono : k * (S1 * S2) <= k ^ 2 * (S1 * S2) :=
    Nat.mul_le_mul_right (S1 * S2) hk2
  exact Nat.le_trans hmono hquad

/-- Main theorem `ECDLP.R1111.H2`: randomized k-trial bit-splitting
amplification conservation. -/
theorem H2 (k T S1 S2 W_split : Nat)
    (hk : k >= 1)
    (hW : W_split = k * T)
    (hfloor : T ^ 2 >= S1 * S2) :
    W_split >= T ∧
    W_split ^ 2 >= k ^ 2 * (S1 * S2) ∧
    W_split ^ 2 >= k * (S1 * S2) :=
  ⟨H2_total_ge_trial k T W_split hk hW,
   H2_quadratic k T S1 S2 W_split hW hfloor,
   H2_linear k T S1 S2 W_split hk hW hfloor⟩

end ECDLP.R1111

/-- Top-level alias `ECDLP_R1111_H2`. -/
theorem ECDLP_R1111_H2 (k T S1 S2 W_split : Nat)
    (hk : k >= 1)
    (hW : W_split = k * T)
    (hfloor : T ^ 2 >= S1 * S2) :
    W_split >= T ∧
    W_split ^ 2 >= k ^ 2 * (S1 * S2) ∧
    W_split ^ 2 >= k * (S1 * S2) :=
  ECDLP.R1111.H2 k T S1 S2 W_split hk hW hfloor

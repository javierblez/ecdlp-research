import Mathlib.Tactic

/-!
# R1145: Pedersen opening-collision extraction and single-call work collapse
(`ECDLP.R1145.H1`, `H2`, `H3`, composed `main`)

## Target setting

General prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`,
`4 a^3 + 27 b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r` and target `Q = [n] P`.  A Pedersen commitment to scalar `m` with
blinding `rho` is

  `C(m, rho) = [m] P + [rho] Q = [m + rho * n] P`.

## Proved chain

* `H1`: two colliding openings `(m1, rho1)`, `(m2, rho2)` with invertible
  blinding difference `rho1 - rho2` modulo prime `r` extract `n`:
  `r | ((m2 - m1) - (rho1 - rho2) * n)` and
  `r | ((m2 - m1) * dinv - n)`.
* `H2`: a binding adversary with per-run work `W_bind`, repetition
  multiplier `K`, extraction overhead `C_ext`, total work
  `W_tot <= K * W_bind + C_ext`, and supplied group floor
  `r <= c * W_tot^2` satisfies `r <= c * (K * W_bind + C_ext)^2` and,
  when `C_ext <= K * W_bind`, `r <= 4 * c * K^2 * W_bind^2`.
* `H3`: constant-repetition `K <= k0` gives
  `r <= 4 * c * k0^2 * W_bind^2` and collapses at `k0 = 1` (single call)
  to `r <= 4 * c * W_bind^2`.
* `main`: composes `H1`, `H2`, and `H3`.

The arithmetic is purely algebraic/monotone; the generic-group work floor
is an explicit hypothesis.

Evidence label: **proved** algebraic reduction and collapse statements
(Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1145

/-- Parameters of an admissible prime-order subgroup `<P>` of order `r`
on `E/F_p : y^2 = x^3 + a x + b`. -/
structure CurveParams where
  p : Nat
  a : Nat
  b : Nat
  r : Nat
  p_prime : Nat.Prime p
  p_gt_three : 3 < p
  disc_nonzero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0
  r_prime : Nat.Prime r

/-- Scalar form of the Pedersen commitment
`C(m, rho) = [m]P + [rho]Q = [m + rho*n]P` when `Q = [n]P`. -/
def commitmentScalar (m rho n : Int) : Int :=
  m + rho * n

/-- `ECDLP.R1145.H1`: Pedersen opening-collision extraction modulo `r`. -/
theorem H1 (r n m1 rho1 m2 rho2 dinv : Int)
    (h1 : r ∣ (m1 + rho1 * n) - (m2 + rho2 * n))
    (h2 : r ∣ (rho1 - rho2) * dinv - 1) :
    r ∣ (m2 - m1) - (rho1 - rho2) * n ∧
      r ∣ (m2 - m1) * dinv - n := by
  have hdiff : r ∣ (m2 - m1) - (rho1 - rho2) * n := by
    have heq :
        (m2 - m1) - (rho1 - rho2) * n =
          -((m1 + rho1 * n) - (m2 + rho2 * n)) := by
      ring
    rw [heq]
    exact dvd_neg.mpr h1
  refine ⟨hdiff, ?_⟩
  have hid :
      (m2 - m1) * dinv - n =
        ((m2 - m1) - (rho1 - rho2) * n) * dinv +
          n * ((rho1 - rho2) * dinv - 1) := by
    ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_left hdiff dinv)
    (dvd_mul_of_dvd_right h2 n)

/-- `ECDLP.R1145.H2`: Pedersen representation-collision work conservation. -/
theorem H2 (r c K W_bind C_ext W_tot : Nat)
    (hFloor : r <= c * W_tot ^ 2)
    (hTot : W_tot <= K * W_bind + C_ext) :
    r <= c * (K * W_bind + C_ext) ^ 2 ∧
      (C_ext <= K * W_bind → r <= 4 * c * K ^ 2 * W_bind ^ 2) := by
  have hSq : W_tot ^ 2 <= (K * W_bind + C_ext) ^ 2 :=
    Nat.pow_le_pow_left hTot 2
  have hMul : c * W_tot ^ 2 <= c * (K * W_bind + C_ext) ^ 2 :=
    Nat.mul_le_mul_left c hSq
  have hGeneral : r <= c * (K * W_bind + C_ext) ^ 2 :=
    le_trans hFloor hMul
  have hCollapse : C_ext <= K * W_bind →
      r <= 4 * c * K ^ 2 * W_bind ^ 2 := by
    intro hCext
    have hSum : K * W_bind + C_ext <= K * W_bind + K * W_bind :=
      Nat.add_le_add_left hCext (K * W_bind)
    have hSumEq : K * W_bind + K * W_bind = 2 * K * W_bind := by ring
    have hSumLe : K * W_bind + C_ext <= 2 * K * W_bind := by
      rwa [hSumEq] at hSum
    have hWork : W_tot <= 2 * K * W_bind := le_trans hTot hSumLe
    have hSq2 : W_tot ^ 2 <= (2 * K * W_bind) ^ 2 :=
      Nat.pow_le_pow_left hWork 2
    have hMul2 : c * W_tot ^ 2 <= c * (2 * K * W_bind) ^ 2 :=
      Nat.mul_le_mul_left c hSq2
    have hEq : c * (2 * K * W_bind) ^ 2 = 4 * c * K ^ 2 * W_bind ^ 2 := by
      ring
    have hFinal : r <= c * (2 * K * W_bind) ^ 2 := le_trans hFloor hMul2
    rwa [hEq] at hFinal
  exact ⟨hGeneral, hCollapse⟩

/-- `ECDLP.R1145.H3`: tight single-call (`k0 = 1`) collapse. -/
theorem H3 (r c k0 K W_bind : Nat)
    (hK : K <= k0)
    (hBound : r <= 4 * c * K ^ 2 * W_bind ^ 2) :
    r <= 4 * c * k0 ^ 2 * W_bind ^ 2 ∧
      (k0 = 1 → r <= 4 * c * W_bind ^ 2) := by
  have hKsq : K ^ 2 <= k0 ^ 2 := Nat.pow_le_pow_left hK 2
  have hMul : 4 * c * K ^ 2 * W_bind ^ 2 <=
      4 * c * k0 ^ 2 * W_bind ^ 2 := by
    have h1 : 4 * c * K ^ 2 <= 4 * c * k0 ^ 2 :=
      Nat.mul_le_mul_left (4 * c) hKsq
    exact Nat.mul_le_mul_right (W_bind ^ 2) h1
  have hFirst : r <= 4 * c * k0 ^ 2 * W_bind ^ 2 :=
    le_trans hBound hMul
  have hCollapse : k0 = 1 → r <= 4 * c * W_bind ^ 2 := by
    intro hk0
    subst hk0
    simpa using hFirst
  exact ⟨hFirst, hCollapse⟩

/-- Composed `ECDLP.R1145.main`: `H1` Pedersen opening-collision
extraction together with the `H2`/`H3` tight single-call collapse. -/
theorem main
    (r c k0 K W_bind C_ext W_tot : Nat)
    (hFloor : r <= c * W_tot ^ 2)
    (hTot : W_tot <= K * W_bind + C_ext)
    (hCext : C_ext <= K * W_bind)
    (hK : K <= k0)
    (rm n m1 rho1 m2 rho2 dinv : Int)
    (h1 : rm ∣ (m1 + rho1 * n) - (m2 + rho2 * n))
    (h2 : rm ∣ (rho1 - rho2) * dinv - 1) :
    (rm ∣ (m2 - m1) - (rho1 - rho2) * n ∧
      rm ∣ (m2 - m1) * dinv - n) ∧
    (r <= 4 * c * k0 ^ 2 * W_bind ^ 2 ∧
      (k0 = 1 → r <= 4 * c * W_bind ^ 2)) := by
  have hext := H1 rm n m1 rho1 m2 rho2 dinv h1 h2
  have hH2 := (H2 r c K W_bind C_ext W_tot hFloor hTot).2 hCext
  have hH3 := H3 r c k0 K W_bind hK hH2
  exact ⟨hext, hH3⟩

end R1145
end ECDLP

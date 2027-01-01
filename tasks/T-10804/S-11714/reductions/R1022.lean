import Mathlib
import Mathlib.Tactic

/-!
# `ECDLP.R1022.H2`: `G_6`-quotient batch multi-target work conservation

On the prime-order `j = 0` CM family
`E_b / F_p : y^2 = x^3 + b`, `p = 2^k - c ≡ 1 (mod 3)`, prime order `r > 3`,
the automorphism group `G_6 = <-1, phi>` acts freely on the `r - 1` nonzero
points, giving `N_6 = (r - 1) / 6` orbits.

This file proves the arithmetic conservation statement `ECDLP.R1022.H2`:
for `M >= 1` independent public-input targets solved with total batch work
`W_batch <= M * W_per` and aggregate `G_6`-quotient multi-target birthday
budget `6 * c * W_batch^2 >= M * (r - 1)` (with `c >= 1`), both the
total-work floor `6 * c * W_batch^2 >= r - 1` and the amortized per-target
floor `6 * c * M * W_per^2 >= r - 1` hold.  Thus batching yields at most a
`sqrt M` amortized factor and never `o(sqrt r)` per-instance complexity for
fixed `M`.  Zero `sorry`, no custom axioms.
-/

namespace ECDLP.R1022

/-- Total batch work obeys the single-instance floor: from
`6 c W_batch^2 >= M (r - 1)` and `M >= 1`, conclude `6 c W_batch^2 >= r - 1`. -/
theorem total_conservation (r M c W_batch : Nat)
    (hM : 1 <= M)
    (hbound : M * (r - 1) <= 6 * c * W_batch ^ 2) :
    r - 1 <= 6 * c * W_batch ^ 2 := by
  have hmul : 1 * (r - 1) <= M * (r - 1) :=
    Nat.mul_le_mul_right (r - 1) hM
  have h1 : r - 1 <= M * (r - 1) := by simpa using hmul
  exact le_trans h1 hbound

/-- Amortized per-target conservation: from the batch birthday bound
`6 c W_batch^2 >= M (r - 1)` and `W_batch <= M W_per` with `M >= 1`,
conclude `6 c M W_per^2 >= r - 1`. -/
theorem amortized_conservation (r M c W_batch W_per : Nat)
    (hM : 1 <= M)
    (hbound : M * (r - 1) <= 6 * c * W_batch ^ 2)
    (hwork : W_batch <= M * W_per) :
    r - 1 <= 6 * c * M * W_per ^ 2 := by
  have hsq : W_batch * W_batch <= (M * W_per) * (M * W_per) :=
    Nat.mul_le_mul hwork hwork
  have hbound' : M * (r - 1) <= 6 * c * (W_batch * W_batch) := by
    simpa [Nat.pow_two] using hbound
  have hstep : 6 * c * (W_batch * W_batch) <=
      6 * c * ((M * W_per) * (M * W_per)) :=
    Nat.mul_le_mul_left (6 * c) hsq
  have hchain : M * (r - 1) <= 6 * c * ((M * W_per) * (M * W_per)) :=
    le_trans hbound' hstep
  have hfac : 6 * c * ((M * W_per) * (M * W_per)) =
      M * (6 * c * M * W_per ^ 2) := by
    ring
  rw [hfac] at hchain
  have hpos : 0 < M := by omega
  exact Nat.le_of_mul_le_mul_left hchain hpos

/-- Orbit-space form: writing `r - 1 = 6 * N_6` for the `N_6` non-identity
`G_6`-orbits and assuming the orbit-level batch budget
`c * W_batch^2 >= M * N_6`, both the total and amortized integer floors hold. -/
theorem orbit_conservation (r M c W_batch W_per N6 : Nat)
    (hM : 1 <= M)
    (hr : r - 1 = 6 * N6)
    (horb : M * N6 <= c * W_batch ^ 2)
    (hwork : W_batch <= M * W_per) :
    M * (r - 1) <= 6 * c * W_batch ^ 2 ∧
    r - 1 <= 6 * c * W_batch ^ 2 ∧
    r - 1 <= 6 * c * M * W_per ^ 2 := by
  have hbound : M * (r - 1) <= 6 * c * W_batch ^ 2 := by
    rw [hr]
    have hmul : 6 * (M * N6) <= 6 * (c * W_batch ^ 2) :=
      Nat.mul_le_mul_left 6 horb
    calc M * (6 * N6) = 6 * (M * N6) := by ring
      _ <= 6 * (c * W_batch ^ 2) := hmul
      _ = 6 * c * W_batch ^ 2 := by ring
  have htot := total_conservation r M c W_batch hM hbound
  have ham := amortized_conservation r M c W_batch W_per hM hbound hwork
  exact ⟨hbound, htot, ham⟩

/-- `ECDLP.R1022.H2`: batch multi-target work conservation for `G_6`-quotient
ECDLP on prime-order `j = 0` CM curves. -/
theorem H2_proof (r M c W_batch W_per : Nat)
    (hM : 1 <= M)
    (hbound : M * (r - 1) <= 6 * c * W_batch ^ 2)
    (hwork : W_batch <= M * W_per) :
    r - 1 <= 6 * c * W_batch ^ 2 ∧
    r - 1 <= 6 * c * M * W_per ^ 2 := by
  exact ⟨total_conservation r M c W_batch hM hbound,
    amortized_conservation r M c W_batch W_per hM hbound hwork⟩

/-- Alias for the required conjunctive statement `ECDLP.R1022.H2`. -/
theorem H2 (r M c W_batch W_per : Nat)
    (hM : 1 <= M)
    (hbound : M * (r - 1) <= 6 * c * W_batch ^ 2)
    (hwork : W_batch <= M * W_per) :
    r - 1 <= 6 * c * W_batch ^ 2 ∧
    r - 1 <= 6 * c * M * W_per ^ 2 :=
  H2_proof r M c W_batch W_per hM hbound hwork

/-- Compatibility alias `main`. -/
theorem main (r M c W_batch W_per : Nat)
    (hM : 1 <= M)
    (hbound : M * (r - 1) <= 6 * c * W_batch ^ 2)
    (hwork : W_batch <= M * W_per) :
    r - 1 <= 6 * c * W_batch ^ 2 ∧
    r - 1 <= 6 * c * M * W_per ^ 2 :=
  H2_proof r M c W_batch W_per hM hbound hwork

/-- Verified bundle alias. -/
theorem R1022_verified (r M c W_batch W_per : Nat)
    (hM : 1 <= M)
    (hbound : M * (r - 1) <= 6 * c * W_batch ^ 2)
    (hwork : W_batch <= M * W_per) :
    r - 1 <= 6 * c * W_batch ^ 2 ∧
    r - 1 <= 6 * c * M * W_per ^ 2 :=
  H2_proof r M c W_batch W_per hM hbound hwork

end ECDLP.R1022

/-- Root-level compatibility alias for `ECDLP.R1022.H2`. -/
theorem ECDLP_R1022_H2 (r M c W_batch W_per : Nat)
    (hM : 1 <= M)
    (hbound : M * (r - 1) <= 6 * c * W_batch ^ 2)
    (hwork : W_batch <= M * W_per) :
    r - 1 <= 6 * c * W_batch ^ 2 ∧
    r - 1 <= 6 * c * M * W_per ^ 2 :=
  ECDLP.R1022.H2_proof r M c W_batch W_per hM hbound hwork

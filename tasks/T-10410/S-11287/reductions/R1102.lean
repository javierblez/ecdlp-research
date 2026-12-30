import Mathlib

/-!
# R1102 Step 2: Multi-Interval Splitting Total-Work Conservation (`ECDLP.R1102.H2`)

Scope: a purely arithmetic work-conservation lemma for partitioned interval
search.  If the scalar range `[0, r)` is split into `M` disjoint subintervals
of width `L` with `M * L ≥ r`, and a short-interval solver needs work `w` on
each subinterval with `w^2 ≥ 4 * L`, then the total work `M * w` satisfies
`((M * w)^2 ≥ 4 * M * r)` and, since `M ≥ 1`, `((M * w)^2 ≥ 4 * r)`.

The file exposes the theorem as a root `H2`, as the compatibility alias
`ECDLP_R1102_H2`, and as `ECDLP.R1102.H2` so that it can be composed directly
into a reduction `main` that expects either convention.
-/

/-- Multi-interval total-work conservation: under `M ≥ 1`, `M * L ≥ r`, and
`w^2 ≥ 4 * L`, the total work `M * w` satisfies both
`(M * w)^2 ≥ 4 * M * r` and `(M * w)^2 ≥ 4 * r`. -/
theorem H2 (M L r w : ℕ) (hM : 1 ≤ M) (hML : M * L ≥ r)
    (hw : w ^ 2 ≥ 4 * L) :
    (M * w) ^ 2 ≥ 4 * M * r ∧ (M * w) ^ 2 ≥ 4 * r := by
  have hA : M * w ^ 2 ≥ M * (4 * L) := Nat.mul_le_mul_left M hw
  have hB : M * (M * w ^ 2) ≥ M * (M * (4 * L)) := Nat.mul_le_mul_left M hA
  have hC : M * (M * (4 * L)) = 4 * M * (M * L) := by ring
  have hD : 4 * M * (M * L) ≥ 4 * M * r := Nat.mul_le_mul_left (4 * M) hML
  have h1 : (M * w) ^ 2 ≥ 4 * M * r := by
    calc
      (M * w) ^ 2 = M * (M * w ^ 2) := by ring
      _ ≥ M * (M * (4 * L)) := hB
      _ = 4 * M * (M * L) := hC
      _ ≥ 4 * M * r := hD
  have hE : 4 * r ≤ 4 * M * r := by
    have htmp : (4 * r) * 1 ≤ (4 * r) * M := Nat.mul_le_mul_left (4 * r) hM
    calc
      4 * r = (4 * r) * 1 := by ring
      _ ≤ (4 * r) * M := htmp
      _ = 4 * M * r := by ring
  have h2 : (M * w) ^ 2 ≥ 4 * r := le_trans hE h1
  exact ⟨h1, h2⟩

/-- Compatibility alias with the reduction-file naming convention. -/
theorem ECDLP_R1102_H2 (M L r w : ℕ) (hM : 1 ≤ M) (hML : M * L ≥ r)
    (hw : w ^ 2 ≥ 4 * L) :
    (M * w) ^ 2 ≥ 4 * M * r ∧ (M * w) ^ 2 ≥ 4 * r :=
  H2 M L r w hM hML hw

namespace ECDLP
namespace R1102

/-- Namespaced theorem `ECDLP.R1102.H2`, the exact target of R1102 Step 2. -/
theorem H2 (M L r w : ℕ) (hM : 1 ≤ M) (hML : M * L ≥ r)
    (hw : w ^ 2 ≥ 4 * L) :
    (M * w) ^ 2 ≥ 4 * M * r ∧ (M * w) ^ 2 ≥ 4 * r :=
  _root_.H2 M L r w hM hML hw

end R1102
end ECDLP

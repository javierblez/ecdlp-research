import Mathlib

/-!
# T-7953 companion: Cheon's two-phase BSGS algebraic identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the scalar-field
identities behind Cheon's q-SDH / auxiliary-input attack:

Given a prime field `ZMod r`, a nonzero generator `ξ` of `ZMod r`'s
multiplicative group structure (only nonzeroness is needed algebraically),
`m = (r - 1)/d`, and `omega = ξ^m`:

1. `cheon_phase1_identity`: writing `k0 = m1*u + v`, we have
   `ζ^k0 * (ζ^v)⁻¹ = ζ^(m1*u)`, matching the phase-1 BSGS collision
   `[τ^d]^{ζ^{-v}} = [1]^{ζ^{m1*u}}`.
2. `cheon_phase2_identity`: writing `j = u + d2*v`, we have
   `α * (omega^u)⁻¹ = ξ^k0 * omega^(d2*v)` when `α = ξ^(k0 + j*m)`,
   matching the phase-2 BSGS collision for the order-`d` subgroup.
3. `cheon_recover_tau`: combining the two phases gives
   `ξ^(k0 + (u + d2*v)*m) = (ξ^k0) * omega^(u + d2*v)`.
4. `sqrt_bsgs_cover`: if `m ≤ m1^2`, every `k < m` has representation
   `k = m1*u + v` with `u, v < m1`.
-/

namespace CheonAttack

section PrimeField

variable {r : ℕ} [Fact r.Prime]

private lemma pow_ne_zero' {x : ZMod r} (hx : x ≠ 0) (n : ℕ) : x ^ n ≠ 0 :=
  pow_ne_zero n hx

/-- Phase-1 BSGS collision algebra: for nonzero `ζ`, if `k0 = m1*u + v`
then `ζ^k0 * (ζ^v)⁻¹ = ζ^(m1*u)`. -/
theorem cheon_phase1_identity (zeta : ZMod r) (hzeta : zeta ≠ 0)
    (k0 u v m1 : ℕ) (hk : k0 = m1 * u + v) :
    zeta ^ k0 * (zeta ^ v)⁻¹ = zeta ^ (m1 * u) := by
  rw [hk, pow_add]
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero' hzeta v), mul_one]

/-- Phase-2 BSGS collision algebra: for nonzero `ξ`, `omega = ξ^m`, and
`α = ξ^(k0 + j*m)`, if `j = u + d2*v`, then
`α * (omega^u)⁻¹ = ξ^k0 * omega^(d2*v)`. -/
theorem cheon_phase2_identity (xi : ZMod r) (hxi : xi ≠ 0)
    (k0 j u d2 v m : ℕ) (hj : j = u + d2 * v) :
    let omega : ZMod r := xi ^ m
    xi ^ (k0 + j * m) * (omega ^ u)⁻¹ = xi ^ k0 * omega ^ (d2 * v) := by
  dsimp only
  have homega_ne : (xi ^ m) ≠ 0 := pow_ne_zero' hxi m
  have hrewrite : xi ^ (k0 + j * m) = xi ^ k0 * (xi ^ m) ^ j := by
    calc xi ^ (k0 + j * m) = xi ^ k0 * xi ^ (j * m) := by rw [pow_add]
      _ = xi ^ k0 * (xi ^ m) ^ j := by
        congr 1
        rw [Nat.mul_comm j m, pow_mul]
  rw [hrewrite, hj, pow_add]
  field_simp [pow_ne_zero' homega_ne u]

/-- Combining phase-1 residue `k0` and phase-2 lift `j` gives the exact
scalar power decomposition `ξ^(k0 + (u + d2*v)*m) = ξ^k0 * omega^(u + d2*v)`. -/
theorem cheon_recover_tau (xi : ZMod r)
    (k0 u d2 v m : ℕ) :
    let omega : ZMod r := xi ^ m
    xi ^ (k0 + (u + d2 * v) * m) = xi ^ k0 * omega ^ (u + d2 * v) := by
  dsimp only
  calc xi ^ (k0 + (u + d2 * v) * m)
      = xi ^ k0 * xi ^ ((u + d2 * v) * m) := by rw [pow_add]
    _ = xi ^ k0 * (xi ^ m) ^ (u + d2 * v) := by
      congr 1
      rw [Nat.mul_comm (u + d2 * v) m, pow_mul]

/-- The two BSGS parameter equations are consistent with the recovered scalar:
if `α = ξ^k`, `k = k0 + j*m`, and `j = u + d2*v`, then the candidate
`ξ^k0 * omega^(u + d2*v)` equals `α`. -/
theorem cheon_recovered_scalar_eq (xi : ZMod r)
    (k k0 u d2 v m : ℕ) (hk : k = k0 + (u + d2 * v) * m) :
    let omega : ZMod r := xi ^ m
    xi ^ k = xi ^ k0 * omega ^ (u + d2 * v) := by
  rw [hk]
  exact cheon_recover_tau xi k0 u d2 v m

end PrimeField

section Cover

/-- Ceiling-square BSGS cover: if `m ≤ m1^2` and `k < m` with `m1 > 0`,
then `k = m1 * u + v` for some `u, v < m1`. -/
theorem sqrt_bsgs_cover (m m1 k : ℕ) (hm1 : 0 < m1)
    (hm : m ≤ m1 ^ 2) (hk : k < m) :
    ∃ u v : ℕ, u < m1 ∧ v < m1 ∧ k = m1 * u + v := by
  have hklt : k < m1 * m1 := by
    have hsq : m1 ^ 2 = m1 * m1 := sq m1
    omega
  refine ⟨k / m1, k % m1, ?_, ?_, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hklt)
  · exact Nat.mod_lt k hm1
  · exact (Nat.div_add_mod k m1).symm

end Cover

end CheonAttack

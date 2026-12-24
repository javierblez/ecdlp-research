import Mathlib.Tactic

/-!
# T-8125: ECVRF secret-key extraction under nonce reuse across two inputs

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R352` proving:
1. `ECDLP.R352.H3`: if an ECVRF signer reuses nonce `k` across two inputs producing
   `s1 ≡ k + c1 * x (mod r)` and `s2 ≡ k + c2 * x (mod r)` with `(c1 - c2) * inv ≡ 1 (mod r)`,
   then `r ∣ (x - (s1 - s2) * inv)`.
2. `ECDLP.R352.ecvrf_nonce_extraction`: under the same hypotheses, the reused nonce `k`
   is also extracted via `r ∣ (k - (s1 - c1 * ((s1 - s2) * inv)))`.
3. `ECDLP.R352.ecvrf_nonce_reuse_zmod`: over `ZMod r` (`r` prime) with `c1 ≠ c2`,
   `x = (s1 - s2) * (c1 - c2)⁻¹` and `k = s1 - c1 * x`.
4. `ECDLP.R352.ecvrf_affine_nonce_relation_extraction`: generalization to any known
   affine nonce relation `k2 ≡ a * k1 + b (mod r)`.
5. `ECDLP.R352.ecvrf_passive_U_collision`: in any `AddCommGroup E` with `r • B = 0`,
   nonce reuse forces the verifier's reconstructed commitments `U1 = s1 • B - c1 • Y`
   and `U2 = s2 • B - c2 • Y` to be publicly identical (`U1 = U2`).
-/

namespace ECDLP.R352

/-- **T-8125 target theorem `ECDLP.R352.H3`**:
If an ECVRF signer reuses nonce `k` across two inputs producing
`r ∣ (s1 - (k + c1 * x))` and `r ∣ (s2 - (k + c2 * x))` with `r ∣ ((c1 - c2) * inv - 1)`,
then `r ∣ (x - (s1 - s2) * inv)`. -/
theorem H3 (r k x c1 s1 c2 s2 inv : ℤ)
    (hs1 : r ∣ (s1 - (k + c1 * x)))
    (hs2 : r ∣ (s2 - (k + c2 * x)))
    (hinv : r ∣ ((c1 - c2) * inv - 1)) :
    r ∣ (x - (s1 - s2) * inv) := by
  rcases hs1 with ⟨q1, hq1⟩
  rcases hs2 with ⟨q2, hq2⟩
  rcases hinv with ⟨qi, hqi⟩
  refine ⟨-inv * (q1 - q2) - x * qi, ?_⟩
  linear_combination -inv * (hq1 - hq2) - x * hqi

/-- Companion extraction of the reused nonce `k` alongside the secret key `x`. -/
theorem ecvrf_nonce_extraction (r k x c1 s1 c2 s2 inv : ℤ)
    (hs1 : r ∣ (s1 - (k + c1 * x)))
    (hs2 : r ∣ (s2 - (k + c2 * x)))
    (hinv : r ∣ ((c1 - c2) * inv - 1)) :
    let xRec : ℤ := (s1 - s2) * inv
    r ∣ (x - xRec) ∧ r ∣ (k - (s1 - c1 * xRec)) := by
  intro xRec
  have hx : r ∣ (x - xRec) := H3 r k x c1 s1 c2 s2 inv hs1 hs2 hinv
  refine ⟨hx, ?_⟩
  rcases hs1 with ⟨q1, hq1⟩
  rcases hx with ⟨qx, hqx⟩
  refine ⟨-q1 - c1 * qx, ?_⟩
  linear_combination -hq1 - c1 * hqx

/-- Prime-order field form in `ZMod r`: exact recovery of `(x, k)` when `c1 ≠ c2`. -/
theorem ecvrf_nonce_reuse_zmod (r : ℕ) [Fact (Nat.Prime r)]
    (k x c1 s1 c2 s2 : ZMod r)
    (hs1 : s1 = k + c1 * x)
    (hs2 : s2 = k + c2 * x)
    (hne : c1 ≠ c2) :
    x = (s1 - s2) * (c1 - c2)⁻¹ ∧ k = s1 - c1 * ((s1 - s2) * (c1 - c2)⁻¹) := by
  have hdiff : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
  have hsub : s1 - s2 = (c1 - c2) * x := by
    rw [hs1, hs2]
    ring
  have hx : x = (s1 - s2) * (c1 - c2)⁻¹ := by
    rw [hsub]
    calc
      x = ((c1 - c2) * (c1 - c2)⁻¹) * x := by rw [mul_inv_cancel₀ hdiff, one_mul]
      _ = (c1 - c2) * x * (c1 - c2)⁻¹ := by ring
  refine ⟨hx, ?_⟩
  rw [← hx, hs1]
  ring

/-- Generalized affine nonce-leak extraction: if `k2 ≡ a * k1 + b (mod r)` and
`c2 - a * c1` is invertible modulo `r` with inverse `inv`, then `x` is recovered via
`r ∣ (x - (s2 - a * s1 - b) * inv)`. -/
theorem ecvrf_affine_nonce_relation_extraction
    (r k1 k2 a b x c1 s1 c2 s2 inv : ℤ)
    (hs1 : r ∣ (s1 - (k1 + c1 * x)))
    (hs2 : r ∣ (s2 - (k2 + c2 * x)))
    (hrel : r ∣ (k2 - (a * k1 + b)))
    (hinv : r ∣ ((c2 - a * c1) * inv - 1)) :
    r ∣ (x - (s2 - a * s1 - b) * inv) := by
  rcases hs1 with ⟨q1, hq1⟩
  rcases hs2 with ⟨q2, hq2⟩
  rcases hrel with ⟨qr, hqr⟩
  rcases hinv with ⟨qi, hqi⟩
  refine ⟨-inv * (q2 - a * q1 + qr) - x * qi, ?_⟩
  linear_combination -inv * (hq2 - a * hq1 + hqr) - x * hqi

/-- Passive public detectability of ECVRF nonce reuse in any `AddCommGroup E`:
if `r • B = 0`, `Y = x • B`, and both proofs reuse the same nonce `k`, then the
public verifier commitments `U1 = s1 • B - c1 • Y` and `U2 = s2 • B - c2 • Y`
both equal `k • B`, hence `U1 = U2`. -/
theorem ecvrf_passive_U_collision {E : Type*} [AddCommGroup E]
    (B : E) (r k x c1 s1 c2 s2 : ℤ)
    (hord : r • B = 0)
    (hs1 : r ∣ (s1 - (k + c1 * x)))
    (hs2 : r ∣ (s2 - (k + c2 * x))) :
    let Y : E := x • B
    s1 • B - c1 • Y = k • B ∧
    s2 • B - c2 • Y = k • B ∧
    s1 • B - c1 • Y = s2 • B - c2 • Y := by
  dsimp only
  rcases hs1 with ⟨q1, hq1⟩
  rcases hs2 with ⟨q2, hq2⟩
  have hU1 : s1 • B - c1 • (x • B) = k • B := by
    apply sub_eq_zero.mp
    calc
      (s1 • B - c1 • (x • B)) - k • B = (s1 - (k + c1 * x)) • B := by module
      _ = (r * q1) • B := by rw [hq1]
      _ = q1 • (r • B) := by rw [mul_comm, mul_smul]
      _ = 0 := by rw [hord, smul_zero]
  have hU2 : s2 • B - c2 • (x • B) = k • B := by
    apply sub_eq_zero.mp
    calc
      (s2 • B - c2 • (x • B)) - k • B = (s2 - (k + c2 * x)) • B := by module
      _ = (r * q2) • B := by rw [hq2]
      _ = q2 • (r • B) := by rw [mul_comm, mul_smul]
      _ = 0 := by rw [hord, smul_zero]
  exact ⟨hU1, hU2, hU1.trans hU2.symm⟩

end ECDLP.R352

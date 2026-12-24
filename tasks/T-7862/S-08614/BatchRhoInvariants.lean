import Mathlib

/-!
# T-7862 (Mont-BatchInv.2 / R987): Parallel Pollard-Rho Collision Extraction & Batched-Affine Amortization

Companion Lean 4 + Mathlib module (zero `sorry`, standard axioms only, no `native_decide`
or `#` commands) formalizing the exact algebraic invariants of batched-affine parallel
Teske `r`-adding Pollard-rho walks:

1. **Linear-collision scalar recovery (`pollard_rho_collision_extract`)**:
   in any `AddCommGroup G` with prime-order generator `P` (`addOrderOf P = r`, `r` prime)
   and target `Q = k • P`, any collision `a₁ • P + b₁ • Q = a₂ • P + b₂ • Q` with
   `(b₂ - b₁ : ZMod r) ≠ 0` uniquely recovers `(k : ZMod r) = (a₁ - a₂) * (b₂ - b₁)⁻¹`.
2. **Exact `1/B` inversion amortization (`batch_inv_amortization`)**:
   for `s` batched steps across `B` parallel walks (total `s * B` group steps), Montgomery
   batch inversion performs exactly `s` field inversions (`(s : ℚ) / (s * B) = 1 / B`) and
   `s * (3 * (B - 1) + 3 * B)` field multiplications (`< 6` muls per group step).
3. **Affine-vs-Jacobian batch cost bound (`batched_affine_lt_jacobian_batch`)**:
   when `I < (6 * B + 3) * M` (full `3 M` per affine add including squaring), batched affine
   strictly beats `12 * B * M` Jacobian projective per `B`-walk step.
-/

namespace MontBatchRho

/-- Every element of `AddCommGroup G` annihilated by `r` satisfies `(a : ZMod r) = 0` when
`a • P = 0` and `addOrderOf P = r`. -/
theorem zmod_eq_zero_of_zsmul_eq_zero {G : Type*} [AddCommGroup G] {P : G} {r : ℕ}
    (hr : addOrderOf P = r) {m : ℤ} (hm : m • P = 0) :
    (m : ZMod r) = 0 := by
  have hdvd : (r : ℤ) ∣ m := by
    rw [← hr]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr hdvd

/-- **Parallel Pollard-rho linear-collision scalar recovery (`pollard_rho_collision_extract`)**:
for a prime-order generator `P` (`addOrderOf P = r`, `r` prime) and target `Q = k • P`,
if two walk states `(a₁, b₁)` and `(a₂, b₂)` collide (`a₁ • P + b₁ • Q = a₂ • P + b₂ • Q`)
with `(b₂ - b₁ : ZMod r) ≠ 0`, then `(k : ZMod r) = (a₁ - a₂) * (b₂ - b₁)⁻¹`. -/
theorem pollard_rho_collision_extract {G : Type*} [AddCommGroup G] {P Q : G} {r : ℕ}
    [Fact r.Prime] (hr : addOrderOf P = r) {k a₁ b₁ a₂ b₂ : ℤ}
    (hQ : Q = k • P)
    (hcoll : a₁ • P + b₁ • Q = a₂ • P + b₂ • Q)
    (hdiff : ((b₂ - b₁ : ℤ) : ZMod r) ≠ 0) :
    (k : ZMod r) = ((a₁ - a₂ : ℤ) : ZMod r) * ((b₂ - b₁ : ℤ) : ZMod r)⁻¹ := by
  have hzero : ((a₁ - a₂) - k * (b₂ - b₁)) • P = 0 := by
    have h1 : a₁ • P + (b₁ * k) • P = a₂ • P + (b₂ * k) • P := by
      simpa [hQ, mul_zsmul] using hcoll
    have h2 : (a₁ + b₁ * k) • P = (a₂ + b₂ * k) • P := by
      simpa [add_zsmul] using h1
    have h3 : ((a₁ + b₁ * k) - (a₂ + b₂ * k)) • P = 0 := by
      rw [sub_zsmul, h2, add_neg_cancel]
    have halg : (a₁ + b₁ * k) - (a₂ + b₂ * k) = (a₁ - a₂) - k * (b₂ - b₁) := by ring
    rwa [halg] at h3
  have hzmod : (((a₁ - a₂) - k * (b₂ - b₁) : ℤ) : ZMod r) = 0 :=
    zmod_eq_zero_of_zsmul_eq_zero hr hzero
  push_cast at hzmod ⊢
  have hmul : (k : ZMod r) * ((b₂ : ZMod r) - (b₁ : ZMod r)) = (a₁ : ZMod r) - (a₂ : ZMod r) := by
    linear_combination -hzmod
  have hdiff' : (b₂ : ZMod r) - (b₁ : ZMod r) ≠ 0 := by simpa using hdiff
  calc
    (k : ZMod r) = (k : ZMod r) * ((b₂ : ZMod r) - (b₁ : ZMod r)) *
        ((b₂ : ZMod r) - (b₁ : ZMod r))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hdiff', mul_one]
    _ = ((a₁ : ZMod r) - (a₂ : ZMod r)) * ((b₂ : ZMod r) - (b₁ : ZMod r))⁻¹ := by
      rw [hmul]

/-- **Exact `1/B` inversion amortization (`batch_inv_amortization`)**:
over `s > 0` synchronous batches of `B > 0` parallel walks (`s * B` total group steps),
Montgomery batch inversion uses `s` field inversions, giving exactly `1 / B` inversions per step. -/
theorem batch_inv_amortization {s B : ℕ} (hs : 0 < s) (hB : 0 < B) :
    (s : ℚ) / ((s * B : ℕ) : ℚ) = 1 / (B : ℚ) := by
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hs)
  have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB)
  push_cast
  field_simp

/-- **Strict multiplication-per-step bound (`batch_muls_lt_six_per_step`)**:
each `B`-walk affine step using Montgomery batch inversion performs `3(B - 1) + 3B = 6B - 3`
multiplications/squarings, strictly less than `6B`. -/
theorem batch_muls_lt_six_per_step {B : ℕ} (hB : 1 ≤ B) :
    3 * (B - 1) + 3 * B < 6 * B := by
  omega

/-- **Batched affine vs Jacobian projective cost crossover (`batched_affine_lt_jacobian_batch`)**:
with `3 M` per affine addition (including squaring) and `3(B - 1) M + I` for Montgomery batch
inversion, batched affine beats `12 * B * M` Jacobian projective iff `I < (6 * B + 3) * M`. -/
theorem batched_affine_lt_jacobian_batch {B I M : ℕ} (hB : 1 ≤ B) :
    I + 3 * (B - 1) * M + 3 * B * M < 12 * B * M ↔ I < (6 * B + 3) * M := by
  have hsub : 3 * (B - 1) * M + 3 * M = 3 * B * M := by
    have h1 : (B - 1) + 1 = B := by omega
    calc
      3 * (B - 1) * M + 3 * M = 3 * ((B - 1) + 1) * M := by ring
      _ = 3 * B * M := by rw [h1]
  have hsum : 3 * (B - 1) * M + 3 * B * M + (6 * B + 3) * M = 12 * B * M := by
    linarith [hsub]
  omega

end MontBatchRho

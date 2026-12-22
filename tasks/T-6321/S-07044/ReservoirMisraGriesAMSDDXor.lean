import Mathlib.Tactic

/-!
# Reservoir Sampling, Misra-Gries, AMS Sketch, DDSketch, and XOR Filter

Five streaming-algorithm and sketching theorems:
1. Reservoir sampling survival transition (k/n) * (1 - 1/(n+1)) = k/(n+1).
2. Misra-Gries heavy-hitter frequency error bound.
3. AMS F2 sketch unbiasedness over uniform Rademacher signs.
4. DDSketch relative-accuracy bound.
5. XOR filter fingerprint peeling cancellation over ZMod 2.
-/

namespace ReservoirMisraGriesAMSDDXor

/-- Reservoir sampling survival probability induction step. -/
theorem reservoir_survival {K : Type*} [Field K] (k n : K) (hn : n ≠ 0) (hn1 : n + 1 ≠ 0) :
    (k / n) * (1 - 1 / (n + 1)) = k / (n + 1) := by
  field_simp [hn, hn1]
  ring

/-- Misra-Gries decrement error bound k*f <= k*fhat + n. -/
theorem misra_gries_bound (n k d f fhat : ℕ) (hd : d * k ≤ n) (hlb : f ≤ fhat + d) :
    k * f ≤ k * fhat + n := by
  nlinarith

/-- AMS F2 sketch unbiasedness for two items over uniform signs. -/
theorem ams_f2_exact {K : Type*} [Field K] [CharZero K] (a b : K) :
    ((a + b) ^ 2 + (a - b) ^ 2 + (-a + b) ^ 2 + (-a - b) ^ 2) / 4 = a ^ 2 + b ^ 2 := by
  ring

/-- DDSketch bucket relative error bound. -/
theorem ddsketch_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x alpha : K) (hx : 0 ≤ x) (ha0 : 0 ≤ alpha) :
    |x * (1 + alpha) - x| ≤ alpha * x ∧ x ≤ x * (1 + alpha) := by
  rw [show x * (1 + alpha) - x = alpha * x by ring, abs_of_nonneg (mul_nonneg ha0 hx)]
  exact ⟨le_rfl, by nlinarith⟩

/-- XOR filter peeling cancellation over ZMod 2. -/
theorem xor_filter_cancel (k1 k2 k3 : ZMod 2) :
    (k1 + k2 + k3) + (k1 + k2) = k3 := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  calc (k1 + k2 + k3) + (k1 + k2) = (k1 + k1) + (k2 + k2) + k3 := by ring
    _ = 0 + 0 + k3 := by rw [h2, h2]
    _ = k3 := by ring

end ReservoirMisraGriesAMSDDXor

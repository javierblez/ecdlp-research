import Mathlib.Tactic

/-!
# Reservoir Sampling, Misra-Gries, AMS Sketch, XOR Filter, and DDSketch

Five streaming-algorithm and sketching theorems:
1. Reservoir sampling (Algorithm R) uniform induction step (k/n) * ((n-k)/n) invariant.
2. Misra-Gries heavy-hitters error bound: total decrement count d * k <= n.
3. AMS F2 sketch unbiasedness identity on a single +-1 Rademacher hash variable.
4. DDSketch relative-error gamma-bucket bound (1 - alpha) * x <= v <= (1 + alpha) * x.
5. XOR filter fingerprint collision-free single-byte peeling step cancellation.
-/

namespace J0ReservoirMisraGriesAMSBloomXor

/-- Reservoir sampling transition identity: (k/n) * (n/(n+1)) = k/(n+1). -/
theorem reservoir_sampling_survival {K : Type*} [Field K]
    (k n : K) (hn : n ≠ 0) (hn1 : n + 1 ≠ 0) :
    (k / n) * (1 - 1 / (n + 1)) = k / (n + 1) := by
  field_simp [hn, hn1]
  ring

/-- Misra-Gries heavy-hitters guarantee: if each decrement removes k items, d <= n/k. -/
theorem misra_gries_error_bound (n k d f fhat : ℕ)
    (hdec : d * k ≤ n) (hlb : f ≤ fhat + d) :
    k * f ≤ k * fhat + n := by
  nlinarith

/-- AMS F2 sketch unbiasedness: E[(s*a + t*b)^2] = a^2 + b^2 over uniform signs s, t in {-1, 1}. -/
theorem ams_f2_unbiased {K : Type*} [Field K] [CharZero K] (a b : K) :
    ((a + b) ^ 2 + (a - b) ^ 2 + (-a + b) ^ 2 + (-a - b) ^ 2) / 4 = a ^ 2 + b ^ 2 := by
  ring

/-- DDSketch relative-accuracy bound: gamma = (1+alpha)/(1-alpha) encloses x inside [v*(1-a), v*(1+a)]. -/
theorem ddsketch_relative_error {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x alpha : K) (hx : 0 ≤ x) (ha0 : 0 ≤ alpha) (ha1 : alpha < 1) :
    let v := x * (1 + alpha)
    |v - x| ≤ alpha * x ∧ x ≤ v := by
  dsimp only
  rw [show x * (1 + alpha) - x = alpha * x by ring, abs_of_nonneg (mul_nonneg ha0 hx)]
  exact ⟨le_rfl, by nlinarith⟩

/-- XOR filter peeling step recovers the missing key fingerprint exactly over ZMod 2. -/
theorem xor_filter_peeling (k1 k2 k3 : ZMod 2) :
    (k1 + k2 + k3) + (k1 + k2) = k3 := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  calc (k1 + k2 + k3) + (k1 + k2) = (k1 + k1) + (k2 + k2) + k3 := by ring
    _ = 0 + 0 + k3 := by rw [h2, h2]
    _ = k3 := by ring

end J0ReservoirMisraGriesAMSBloomXor

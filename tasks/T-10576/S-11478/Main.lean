/-
T-10576: R1110 Step 1 — Random-Self-Reducibility Conservation (`ECDLP.R1110.H1`)

General prime-field elliptic curves E/F_p : y^2 = x^3 + a*x + b (p > 3,
4*a^3 + 27*b^2 != 0 mod p) with prime-order subgroup <P> of order r.
Given worst-case-to-average-case blinding Q' = Q + [u]P with per-trial additive
overhead W_rand >= 1 and k >= 1 independent trials of an average-case solver
costing T group operations per trial, total work W_wc = k * (T + W_rand)
satisfies:
  (1) W_wc >= k * T + k, and
  (2) under the per-trial success-probability floor k * T^2 >= r,
      W_wc^2 >= k * r and W_wc^2 >= r.
-/

namespace ECDLP.R1110

/-- Part (1): Per-trial additive overhead W_rand >= 1 implies W_wc >= k*T + k. -/
theorem H1_overhead (k T W_rand W_wc : Nat)
    (hWrand : W_rand ≥ 1)
    (hWwc : W_wc = k * (T + W_rand)) :
    W_wc ≥ k * T + k := by
  rw [hWwc, Nat.mul_add]
  have h : k * 1 ≤ k * W_rand := Nat.mul_le_mul_left k hWrand
  rw [Nat.mul_one] at h
  exact Nat.add_le_add_left h (k * T)

/-- Part (2a): Under k * T^2 >= r, W_wc^2 >= k * r. -/
theorem H1_work_sq_ge_kr (k T W_rand W_wc r : Nat)
    (hWwc : W_wc = k * (T + W_rand))
    (hfloor : k * T ^ 2 ≥ r) :
    W_wc ^ 2 ≥ k * r := by
  rw [hWwc]
  have hT : T ≤ T + W_rand := Nat.le_add_right T W_rand
  have hkT : k * T ≤ k * (T + W_rand) := Nat.mul_le_mul_left k hT
  have hsq : (k * T) ^ 2 ≤ (k * (T + W_rand)) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul hkT hkT
  have hkr : k * r ≤ (k * T) ^ 2 := by
    have : (k * T) ^ 2 = k * (k * T ^ 2) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      calc (k * T) * (k * T)
          = k * (T * (k * T)) := Nat.mul_assoc k T (k * T)
        _ = k * (k * (T * T)) := by rw [Nat.mul_left_comm T k T]
    rw [this]
    exact Nat.mul_le_mul_left k hfloor
  exact Nat.le_trans hkr hsq

/-- Part (2b): Under k >= 1 and W_wc^2 >= k * r, W_wc^2 >= r. -/
theorem H1_work_sq_ge_r (k T W_rand W_wc r : Nat)
    (hk : k ≥ 1)
    (hWwc : W_wc = k * (T + W_rand))
    (hfloor : k * T ^ 2 ≥ r) :
    W_wc ^ 2 ≥ r := by
  have hkr : W_wc ^ 2 ≥ k * r := H1_work_sq_ge_kr k T W_rand W_wc r hWwc hfloor
  have hr : r ≤ k * r := by
    calc r = 1 * r := (Nat.one_mul r).symm
         _ ≤ k * r := Nat.mul_le_mul_right r hk
  exact Nat.le_trans hr hkr

/-- Main theorem `ECDLP.R1110.H1`: Random-self-reducibility total-work conservation. -/
theorem H1 (k T W_rand W_wc r : Nat)
    (hk : k ≥ 1)
    (hWrand : W_rand ≥ 1)
    (hWwc : W_wc = k * (T + W_rand))
    (hfloor : k * T ^ 2 ≥ r) :
    W_wc ≥ k * T + k ∧ W_wc ^ 2 ≥ k * r ∧ W_wc ^ 2 ≥ r :=
  ⟨H1_overhead k T W_rand W_wc hWrand hWwc,
   H1_work_sq_ge_kr k T W_rand W_wc r hWwc hfloor,
   H1_work_sq_ge_r k T W_rand W_wc r hk hWwc hfloor⟩

end ECDLP.R1110

/-- Top-level alias `ECDLP_R1110_H1`. -/
theorem ECDLP_R1110_H1 (k T W_rand W_wc r : Nat)
    (hk : k ≥ 1)
    (hWrand : W_rand ≥ 1)
    (hWwc : W_wc = k * (T + W_rand))
    (hfloor : k * T ^ 2 ≥ r) :
    W_wc ≥ k * T + k ∧ W_wc ^ 2 ≥ k * r ∧ W_wc ^ 2 ≥ r :=
  ECDLP.R1110.H1 k T W_rand W_wc r hk hWrand hWwc hfloor

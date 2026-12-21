import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# R134.2: Smart's Anomalous ECDLP Linear-Time Recovery Formula
If the divided p-adic elliptic logarithms satisfy `q_log = m * p_log + k * p` and
`inv * p_log = 1 + t * p`, then `q_log * inv ≡ m (mod p)`.
-/

theorem smart_anomalous_dlog_formula
    (p m q_log p_log inv k t : ℤ)
    (hq : q_log = m * p_log + k * p)
    (hinv : inv * p_log = 1 + t * p) :
    p ∣ (q_log * inv - m) := by
  refine ⟨m * t + k * inv, ?_⟩
  calc q_log * inv - m
      = (m * p_log + k * p) * inv - m := by rw [hq]
    _ = m * (inv * p_log) + k * p * inv - m := by ring
    _ = m * (1 + t * p) + k * p * inv - m := by rw [hinv]
    _ = p * (m * t + k * inv) := by ring

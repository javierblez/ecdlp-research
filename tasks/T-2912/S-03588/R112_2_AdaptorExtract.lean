import Mathlib

namespace T0104_R112_2

/-- Adaptor Signature atomic-swap witness extraction over any `CommRing R`:
once the completed signature `s = s_hat + t` is published on-chain, the counterparty
deterministically extracts the secret witness `t = s - s_hat`. -/
theorem adaptor_witness_extract {R : Type*} [CommRing R] (s s_hat t : R)
    (h : s = s_hat + t) :
    t = s - s_hat := by
  linear_combination -h

/-- Two-chain atomic-swap witness transfer: extracting `t` from chain A completes
the second pre-signature `s_B = s_hat_B + (s_A - s_hat_A) = s_hat_B + t`. -/
theorem adaptor_atomic_swap_transfer {R : Type*} [CommRing R] (sA shA shB t : R)
    (hA : sA = shA + t) :
    shB + (sA - shA) = shB + t := by
  linear_combination hA

end T0104_R112_2

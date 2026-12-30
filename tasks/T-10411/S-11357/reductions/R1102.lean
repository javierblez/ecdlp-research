import Mathlib

namespace ECDLP
namespace R1102

/-- Full-range collapse for the short-interval kangaroo reduction.

For all `L r C : Nat`, if `C^2 >= 4*L`, then:
* if `C^2 < r`, necessarily `4*L < r` (the promised short-interval
  condition `L < r/4` is unavoidable for sub-square-root work);
* if `4*L >= r`, then `C^2 >= r` (the full-range collapse to
  `Omega(sqrt(r))` work).
-/
theorem H3 (L r C : Nat) (h : C^2 >= 4*L) :
    (C^2 < r -> 4*L < r) ∧ (4*L >= r -> C^2 >= r) := by
  constructor
  · intro hcr
    have hle : 4*L <= C^2 := by omega
    omega
  · intro hlr
    omega

end R1102
end ECDLP

/-- Compatibility alias for the task statement's H3 name. -/
theorem R1102_H3 (L r C : Nat) (h : C^2 >= 4*L) :
    (C^2 < r -> 4*L < r) ∧ (4*L >= r -> C^2 >= r) :=
  ECDLP.R1102.H3 L r C h

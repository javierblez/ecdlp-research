import Mathlib.Tactic

namespace PohligSubgroupProj

theorem pohlig_subgroup_proj {G : Type*} [AddCommGroup G] (p x : ℤ) (G0 : G) :
    p • (x • G0) = x • (p • G0) := by
  rw [← mul_zsmul, ← mul_zsmul, mul_comm]

end PohligSubgroupProj

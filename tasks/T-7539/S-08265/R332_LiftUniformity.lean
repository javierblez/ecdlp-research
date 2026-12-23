import Mathlib.Tactic

namespace ECDLP.R332Lift

/-- Non-anomalous lift extraction map `w ↦ k*uP + r*w` in `ZMod p`. -/
def liftMap (p : ℕ) (k r uP w : ZMod p) : ZMod p :=
  k * uP + r * w

/-- When `r ≠ 0` in `ZMod p`, the non-anomalous lift map is a bijection of
`F_p`: fixing `E~,P~` and sweeping all `p` lifts `w` hits every residue in
`F_p` exactly once. -/
theorem nonanomalous_lift_map_bijective (p : ℕ) [Fact (Nat.Prime p)]
    (k r uP : ZMod p) (hr : r ≠ 0) :
    Function.Bijective (fun w : ZMod p => liftMap p k r uP w) := by
  constructor
  · intro w1 w2 h
    unfold liftMap at h
    have hdiff : r * (w1 - w2) = 0 := by linear_combination h
    have hsub : w1 - w2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hr
    exact sub_eq_zero.mp hsub
  · intro y
    refine ⟨(y - k * uP) / r, ?_⟩
    unfold liftMap
    field_simp [hr]
    ring

/-- Affine ratio identity: for `uP ≠ 0`,
`ψ_Q / ψ_P = k + r * (w / uP)` in `ZMod p`, so as the lift parameter `w` is
uniform over `F_p`, the recovered ratio is uniformly shifted by a random
`F_p` element and matches `k` only at chance rate `1/p`. -/
theorem lift_ratio_affine_uniformity (p : ℕ) [Fact (Nat.Prime p)]
    (k r uP w : ZMod p) (hu : uP ≠ 0) :
    liftMap p k r uP w / uP = k + r * (w / uP) := by
  unfold liftMap
  field_simp [hu]

/-- Kernel-checked bit-length bounds for the inline 20-bit and 32-bit
non-anomalous test primes. -/
theorem lift_uniformity_curve_bits :
    (2 ^ 19 < 524983 ∧ 524983 < 2 ^ 20) ∧
    (2 ^ 31 < 2147484007 ∧ 2147484007 < 2 ^ 32) := by
  norm_num

/-- Packaged lift-uniformity support facts. -/
theorem main (p : ℕ) [Fact (Nat.Prime p)] (k r uP w : ZMod p)
    (hr : r ≠ 0) (hu : uP ≠ 0) :
    Function.Bijective (fun x : ZMod p => liftMap p k r uP x) ∧
    (liftMap p k r uP w / uP = k + r * (w / uP)) ∧
    (2 ^ 31 < 2147484007 ∧ 2147484007 < 2 ^ 32) := by
  exact ⟨nonanomalous_lift_map_bijective p k r uP hr,
    lift_ratio_affine_uniformity p k r uP w hu,
    lift_uniformity_curve_bits.2⟩

end ECDLP.R332Lift

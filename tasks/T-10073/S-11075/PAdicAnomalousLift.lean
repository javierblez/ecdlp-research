import Mathlib.Tactic

namespace ECDLP.T10073

/-- Any truncated formal-log expression with linear term `t` and all higher
terms containing `t^2` is congruent to `t` modulo `p^2` once `p ∣ t`. -/
theorem formal_log_mod_p2_eq_linear (p t q : ℤ) (hp : p ∣ t) :
    t + t * t * q ≡ t [ZMOD p * p] := by
  rcases hp with ⟨s, rfl⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-s * s * q, ?_⟩
  ring

/-- A formal group law whose non-linear terms all carry a factor `t1 * t2`
is additive modulo `p^2` on formal parameters divisible by `p`. -/
theorem formal_group_law_linear_mod_p2 (p t1 t2 h : ℤ)
    (h1 : p ∣ t1) (h2 : p ∣ t2) :
    t1 + t2 + t1 * t2 * h ≡ t1 + t2 [ZMOD p * p] := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-(a * b * h), ?_⟩
  ring

/-- The Hensel step for lifting a point `(x,y)` of `y^2 = x^3 + a x + b` over
`F_p` to `Z/p^2Z`: if `y^2 - (x^3 + a x + b) = p d` and `2 y s + d ≡ 0 (mod p)`,
then `y' = y + p s` satisfies the curve equation modulo `p^2`. -/
theorem lift_y_mod_p2 (p a b x y s d : ℤ)
    (hcur : y * y - (x * x * x + a * x + b) = p * d)
    (hslope : 2 * y * s + d ≡ 0 [ZMOD p]) :
    (y + p * s) * (y + p * s) ≡ x * x * x + a * x + b [ZMOD p * p] := by
  have hdvd : p ∣ (2 * y * s + d) := by
    rw [Int.modEq_zero_iff_dvd] at hslope
    exact hslope
  rcases hdvd with ⟨e, he⟩
  have hR : x * x * x + a * x + b = y * y - p * d := by
    linarith
  rw [Int.modEq_iff_dvd]
  refine ⟨-e - s * s, ?_⟩
  calc
    x * x * x + a * x + b - (y + p * s) * (y + p * s)
        = -p * (2 * y * s + d) - p * p * s * s := by
          rw [hR]
          ring
    _ = -p * (p * e) - p * p * s * s := by rw [he]
    _ = p * p * (-e - s * s) := by ring

/-- If a prime `r` does not divide `p`, then multiplication by `p` on a
nonzero element of the order-`r` cyclic group `ZMod r` is nonzero.  This is
the algebraic core of the non-anomalous obstruction `p P ≠ O`. -/
theorem non_anomalous_mul_ne_zero (r p : ℕ) [Fact r.Prime]
    (hpr : ¬ r ∣ p) (x : ZMod r) (hx : x ≠ 0) :
    (p : ZMod r) * x ≠ 0 := by
  have hp : (p : ZMod r) ≠ 0 := by
    intro h
    exact hpr ((ZMod.natCast_eq_zero_iff p r).mp h)
  exact mul_ne_zero hp hx

/-- In the residue field `ZMod p` (`p` prime), the relation `v = k u` with
invertible `u` recovers `k` by `v u^{-1}`.  This is the final recovery step
for the formal-logarithm ratio. -/
theorem anomalous_recovery_relation (p : ℕ) [Fact p.Prime]
    (u v k : ZMod p) (hu : u ≠ 0) (hrel : v = k * u) :
    v * u⁻¹ = k := by
  rw [hrel, mul_assoc, mul_inv_cancel₀ hu, mul_one]

end ECDLP.T10073

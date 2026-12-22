import Mathlib.Tactic

/-!
# AdamW, RMSProp, AdaGrad, AdaDelta, and Momentum Optimizers

Five first-order stochastic optimization theorems:
1. AdamW weight decay preserves sign and contracts magnitude when 0 < lr * wd < 1.
2. RMSProp exponential moving average remains in [min v g^2, max v g^2].
3. AdaGrad effective step eta / (G + eps) is nonincreasing in accumulated G.
4. AdaDelta ratio step is invariant under nonzero rescaling of gradient and RMS norm.
5. Damped momentum convex combination preserves |.| <= M.
-/

namespace AdamWRMSPropAdaGradMomentum

/-- AdamW decoupled weight decay shrinks |w| strictly when w != 0 and 0 < lr * wd < 1. -/
theorem adamw_decay_contraction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w lr wd : K) (hlr : 0 < lr) (hwd : 0 < wd) (hsmall : lr * wd < 1) :
    |(1 - lr * wd) * w| ≤ |w| ∧ (w ≠ 0 → |(1 - lr * wd) * w| < |w|) := by
  have hpos : 0 < 1 - lr * wd := by linarith
  have hlt1 : 1 - lr * wd < 1 := by nlinarith
  rw [abs_mul, abs_of_pos hpos]
  exact ⟨by nlinarith [abs_nonneg w], fun hw => by nlinarith [abs_pos.mpr hw]⟩

/-- RMSProp second-moment EMA lies in [0, inf) and [min v g^2, max v g^2]. -/
theorem rmsprop_ema_convex_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (beta v g : K) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (hv : 0 ≤ v) :
    let v' := beta * v + (1 - beta) * g ^ 2
    0 ≤ v' ∧ min v (g ^ 2) ≤ v' ∧ v' ≤ max v (g ^ 2) := by
  dsimp only
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  refine ⟨by nlinarith, ?_, ?_⟩
  · nlinarith [min_le_left v (g ^ 2), min_le_right v (g ^ 2)]
  · nlinarith [le_max_left v (g ^ 2), le_max_right v (g ^ 2)]

/-- AdaGrad step eta / (G + eps) is nonnegative and nonincreasing in G. -/
theorem adagrad_step_nonincreasing {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (eta g1 g2 eps : K) (heta : 0 ≤ eta) (h12 : g1 ≤ g2) (hd1 : 0 < g1 + eps) :
    0 ≤ eta / (g2 + eps) ∧ eta / (g2 + eps) ≤ eta / (g1 + eps) := by
  have hd2 : 0 < g2 + eps := by linarith
  exact ⟨div_nonneg heta hd2.le, div_le_div_of_nonneg_left heta hd1 (by linarith)⟩

/-- AdaDelta step (rp / rg) * g is invariant under scaling (g, rg) by nonzero c. -/
theorem adadelta_rescale_invariant {K : Type*} [Field K]
    (rp rg g c : K) (hr : rg ≠ 0) (hc : c ≠ 0) :
    (rp / (c * rg)) * (c * g) = (rp / rg) * g := by
  field_simp [hr, hc]

/-- Damped momentum convex combination preserves |.| <= M. -/
theorem momentum_norm_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (beta v g M : K) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) (hv : |v| ≤ M) (hg : |g| ≤ M) :
    |beta * v + (1 - beta) * g| ≤ M := by
  calc |beta * v + (1 - beta) * g|
      ≤ |beta * v| + |(1 - beta) * g| := abs_add_le _ _
    _ = beta * |v| + (1 - beta) * |g| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg (sub_nonneg.mpr hb1)]
    _ ≤ beta * M + (1 - beta) * M := by nlinarith
    _ = M := by ring

end AdamWRMSPropAdaGradMomentum

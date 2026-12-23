import Mathlib

namespace ECDLP.R328

/-- Helper: integer divisibility `r ∣ d` inside `(-r, r)` forces `d = 0`. -/
theorem eq_zero_of_dvd_window (r d : Int)
    (hdiv : r ∣ d) (hlow : -r < d) (hhigh : d < r) :
    d = 0 := by
  rcases hdiv with ⟨q, hq⟩
  have hr_pos : 0 < r := by linarith
  by_contra hne
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hne
    rw [hq, hq0, mul_zero]
  rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
  · have hq_le : q ≤ -1 := by omega
    have hrq : r * q ≤ -r := by nlinarith
    linarith
  · have hq_ge : 1 ≤ q := by omega
    have hrq : r ≤ r * q := by nlinarith
    linarith

/-- Exact power-of-two jump-table sum identity: `∑_{i=0}^{L-1} 2^i = 2^L - 1`. -/
theorem power_two_jump_sum (L : Nat) :
    (∑ i ∈ Finset.range L, (2 : Int) ^ i) = (2 : Int) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- `ECDLP.R328.H2`: Group-level distinguished-point tame-wild Pollard Kangaroo correctness
on `[a, a + W]` (`b = a + W`, `0 ≤ W < r`): when a tame kangaroo starting at `b • G` collides
at a shared distinguished point `(b + dT) • G = Q + dW • G` with a wild kangaroo starting at
`Q = k • G` (`a ≤ k ≤ b`, `0 ≤ dT < r - (b - a)`, `0 ≤ dW < r`, `addOrderOf G = r`),
the formula `k_rec = b + dT - dW` recovers `k` identically in `ℤ` and satisfies `k_rec • G = Q`. -/
theorem H2 {A : Type*} [AddCommGroup A]
    (G Q : A) (r : Nat) (a b k dT dW : Int)
    (hord : addOrderOf G = r)
    (hQ : Q = k • G)
    (ha : a ≤ k) (hb : k ≤ b) (hW : b - a < (r : Int))
    (hdT_nn : 0 ≤ dT) (hdT_ub : dT < (r : Int) - (b - a))
    (hdW_nn : 0 ≤ dW) (hdW_ub : dW < (r : Int))
    (hdp_coll : (b + dT) • G = Q + dW • G) :
    k = b + dT - dW ∧ (b + dT - dW) • G = Q := by
  have hr_pos : (0 : Int) < (r : Int) := by linarith [ha, hb, hW]
  have hsub_zero : ((b + dT) - (k + dW)) • G = 0 := by
    rw [sub_zsmul, hdp_coll, hQ, add_zsmul]
    abel
  have hdvd_ord : (addOrderOf G : Int) ∣ ((b + dT) - (k + dW)) :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub_zero
  rw [hord] at hdvd_ord
  have hdvd_diff : (r : Int) ∣ ((b + dT - dW) - k) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hdvd_ord
  have hlow : -(r : Int) < (b + dT - dW) - k := by
    linarith [hb, hdT_nn, hdW_ub, hr_pos]
  have hhigh : (b + dT - dW) - k < (r : Int) := by
    linarith [ha, hdT_ub, hdW_nn, hW]
  have hzero : (b + dT - dW) - k = 0 :=
    eq_zero_of_dvd_window (r : Int) ((b + dT - dW) - k) hdvd_diff hlow hhigh
  have hk_eq : k = b + dT - dW := by linarith
  refine ⟨hk_eq, ?_⟩
  rw [← hk_eq, hQ]

end ECDLP.R328

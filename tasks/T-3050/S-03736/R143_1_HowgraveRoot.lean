import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Linarith

/-!
# R143.1: Howgrave-Graham Modular-to-Integer Root Vanishing Lemma
If `M ∣ hx` and `-M < hx < M` over `ℤ`, then `hx = 0`. This is the core bridge in
Coppersmith's method converting a small modular root into an exact integer polynomial root.
-/

theorem howgrave_graham_root_vanish
    (M hx : ℤ) (hdiv : M ∣ hx) (hlo : -M < hx) (hhi : hx < M) :
    hx = 0 := by
  rcases hdiv with ⟨k, hk⟩
  have hM : 0 < M := by linarith
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  rw [hk, hk0, mul_zero]

import Mathlib

/-!
# ECDLP.R1097.H2 — Multi-target Kuhn--Struik total-work bound

Scope: generic collision model over `ZMod r` (additive abstract group of prime
order `r`).  The argument is purely arithmetic and does not depend on any
specific curve representation.

For `N ≥ 1` independent targets and stage works `w_1, ..., w_N : Nat` with
`k * w_k^2 ≥ r` for every `1 ≤ k ≤ N`, let `W = ∑_{k=1}^N w_k`.  Then

* every pair satisfies `N * w_i * w_j ≥ r` (`pair_bound`);
* summing over all `N^2` pairs gives `W^2 ≥ N * r` (`H2`).
-/

namespace ECDLP.R1097

/-- If `a^2 ≤ b^2` in `Nat`, then `a ≤ b`. -/
theorem nat_le_of_sq_le_sq {a b : Nat} (h : a * a ≤ b * b) : a ≤ b := by
  by_contra hle
  have hba : b < a := Nat.lt_of_not_le hle
  nlinarith

/-- Exact discrete pairwise inequality: under `i * w_i^2 ≥ r`, `j * w_j^2 ≥ r`
with `1 ≤ i,j ≤ N`, we have `N * w_i * w_j ≥ r`. -/
theorem pair_bound (N i j r wi wj : Nat)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hiN : i ≤ N) (hjN : j ≤ N)
    (hwi : r ≤ i * wi * wi) (hwj : r ≤ j * wj * wj) :
    r ≤ N * wi * wj := by
  have hrr : r * r ≤ (i * wi * wi) * (j * wj * wj) := Nat.mul_le_mul hwi hwj
  have hn : i * j ≤ N * N := Nat.mul_le_mul hiN hjN
  have hsq : r * r ≤ (N * wi * wj) * (N * wi * wj) := by
    calc r * r
        ≤ (i * wi * wi) * (j * wj * wj) := hrr
      _ = (i * j) * ((wi * wj) * (wi * wj)) := by ring
      _ ≤ (N * N) * ((wi * wj) * (wi * wj)) :=
            Nat.mul_le_mul_right ((wi * wj) * (wi * wj)) hn
      _ = (N * wi * wj) * (N * wi * wj) := by ring
  exact nat_le_of_sq_le_sq hsq

/-- Multi-target Kuhn--Struik total-work lower bound: if each stage `k`
(with `k` remaining targets) costs `w_k` work satisfying `k * w_k^2 ≥ r`,
then the cumulative work `W = ∑_{k=1}^N w_k` satisfies `W^2 ≥ N * r`. -/
theorem H2 (N r : Nat) (hN : 1 ≤ N) (w : Fin N → Nat)
    (hw : ∀ k : Fin N, r ≤ (k.val + 1) * w k * w k) :
    N * r ≤ (∑ k : Fin N, w k) * (∑ k : Fin N, w k) := by
  let W : Nat := ∑ k : Fin N, w k
  have hpair : ∀ i j : Fin N, r ≤ N * w i * w j := by
    intro i j
    exact pair_bound N (i.val + 1) (j.val + 1) r (w i) (w j)
      (Nat.succ_pos i.val) (Nat.succ_pos j.val)
      (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt j.isLt)
      (hw i) (hw j)
  have hsum : (∑ i : Fin N, ∑ j : Fin N, r)
      ≤ (∑ i : Fin N, ∑ j : Fin N, N * w i * w j) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact hpair i j
  have hleft : (∑ i : Fin N, ∑ j : Fin N, r) = N * (N * r) := by
    simp [Finset.sum_const, Finset.card_univ]
  have hright : (∑ i : Fin N, ∑ j : Fin N, N * w i * w j) = N * (W * W) := by
    calc (∑ i : Fin N, ∑ j : Fin N, N * w i * w j)
        = N * (∑ i : Fin N, ∑ j : Fin N, w i * w j) := by
            simp [Finset.mul_sum, Nat.mul_assoc]
      _ = N * (W * W) := by
            have hmul : (∑ i : Fin N, w i) * (∑ j : Fin N, w j)
                = ∑ i : Fin N, ∑ j : Fin N, w i * w j := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i hi
              simp [Finset.mul_sum]
            rw [← hmul]
  have hmain : N * (N * r) ≤ N * (W * W) := by
    rw [← hleft, ← hright]
    exact hsum
  have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  exact Nat.le_of_mul_le_mul_left hmain hNpos

end ECDLP.R1097

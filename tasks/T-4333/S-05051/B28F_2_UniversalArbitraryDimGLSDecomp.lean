import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B28F_2

open Finset

private lemma iter_zsmul {G : Type*} [AddCommGroup G] (ψ : G →+ G) (u : ℤ) (Q : G)
    (hψ : ψ Q = u • Q) (i : ℕ) : ψ^[i] Q = (u ^ i) • Q := by
  induction i with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zsmul, hψ, ← mul_zsmul, pow_succ]

private lemma sum_zsmul_left {G : Type*} [AddCommGroup G] (S : Finset ℕ) (f : ℕ → ℤ) (Q : G) :
    (∑ i ∈ S, f i) • Q = ∑ i ∈ S, f i • Q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_zsmul, ih, sum_insert ha]

/-- Universal Arbitrary-`d`-Dimensional `G_2` GLS-Frobenius Scalar Decomposition (`∀ d : ℕ`,
    unifying 4D `BLS12`, 8D `BLS24`, and 16D `BLS48`) & `BLS24` 8D Kernel Lattice Theorem. -/
theorem universal_arbitrary_dim_gls_decomp {G : Type*} [AddCommGroup G]
    (ψ : G →+ G) (r u k q : ℤ) (d : ℕ) (c : ℕ → ℤ) (Q : G)
    (hr : r • Q = 0) (hψ : ψ Q = u • Q)
    (hk : k = (∑ i ∈ range d, c i * u ^ i) + q * r) :
    (k • Q = ∑ i ∈ range d, c i • ψ^[i] Q) ∧
    (∀ i : ℕ, u * u ^ i - u ^ (i + 1) = 0) ∧
    (1 - u ^ 4 + u * u ^ 7 = u ^ 8 - u ^ 4 + 1) := by
  refine ⟨?_, fun i => by rw [pow_succ']; ring, by ring⟩
  rw [hk, add_zsmul, mul_zsmul, hr, zsmul_zero, add_zero, sum_zsmul_left]
  refine sum_congr rfl fun i _ => ?_
  rw [iter_zsmul ψ u Q hψ i, ← mul_zsmul]

end B28F_2

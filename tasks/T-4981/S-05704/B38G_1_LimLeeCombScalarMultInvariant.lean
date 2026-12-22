import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace B38G_1

open Finset

def bitVal (b : Bool) : ℤ := if b then 1 else 0

def evalBits (f : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | k + 1 => 2 * evalBits f k + bitVal (f k)

def combTable {G : Type*} [AddCommGroup G] {h : ℕ} (P : G) (d : ℕ) (mask : Fin h → Bool) : G :=
  ∑ i : Fin h, if mask i then ((2 ^ (d * i.val) : ℕ) : ℤ) • P else 0

def combLoop {G : Type*} [AddCommGroup G] {h : ℕ} (P : G) (d : ℕ) (bits : Fin h → ℕ → Bool) : ℕ → G
  | 0 => 0
  | k + 1 => (2 : ℤ) • combLoop P d bits k + combTable P d (fun i => bits i k)

private lemma sum_zsmul_eq {ι G : Type*} [AddCommGroup G] (s : Finset ι) (c : ι → ℤ) (P : G) :
    (∑ i ∈ s, c i • P) = (∑ i ∈ s, c i) • P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ih, add_zsmul]

/-- Lim-Lee (CRYPTO 1994) Precomputed `h`-Row Stride-`d` Comb Scalar Multiplication Exact Loop
    Invariant Theorem over ANY `AddCommGroup G` and ALL `h, d, k : ℕ`. -/
theorem lim_lee_comb_scalar_mult_invariant {G : Type*} [AddCommGroup G] {h : ℕ}
    (P : G) (d : ℕ) (bits : Fin h → ℕ → Bool) :
    (∀ mask : Fin h → Bool,
      combTable P d mask = (∑ i : Fin h, bitVal (mask i) * ((2 ^ (d * i.val) : ℕ) : ℤ)) • P) ∧
    (∀ k : ℕ,
      combLoop P d bits k = (∑ i : Fin h, evalBits (bits i) k * ((2 ^ (d * i.val) : ℕ) : ℤ)) • P) := by
  have htab : ∀ mask : Fin h → Bool,
      combTable P d mask = (∑ i : Fin h, bitVal (mask i) * ((2 ^ (d * i.val) : ℕ) : ℤ)) • P := by
    intro mask
    unfold combTable
    rw [← sum_zsmul_eq]
    apply sum_congr rfl
    intro i _
    cases mask i <;> simp [bitVal]
  refine ⟨htab, ?_⟩
  intro k
  induction k with
  | zero => simp [combLoop, evalBits]
  | succ m ih =>
    unfold combLoop
    rw [ih, htab, ← mul_zsmul, ← add_zsmul]
    congr 1
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have he : evalBits (bits i) (m + 1) = 2 * evalBits (bits i) m + bitVal (bits i m) := rfl
    rw [he]; ring

end B38G_1

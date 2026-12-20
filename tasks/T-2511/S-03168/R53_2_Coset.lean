import Mathlib

namespace T2511_R53_2

open Finset

/-!
# T-2511 (R53.2): Exact `G_6` OMDL Linear-Elimination Affine Coset Preservation

Over a prime `r` (`[Fact (Nat.Prime r)]`):
1. If `n0 : Fin m → ZMod r` satisfies a `q`-row linear oracle system `∑ j, A i j * n0 j = a i`
   and `d : Fin m → ZMod r` lies in the kernel (`∑ j, A i j * d j = 0`), then EVERY point
   `n0 + s • d` (`s : ZMod r`) satisfies the same oracle system.
2. When `d` is nonzero (`d j0 ≠ 0`), this coset has exact cardinality `r`.
-/

/-- **Affine-coset preservation under linear oracle constraints**:
if `n0` satisfies `A * n0 = a` and `d` satisfies `A * d = 0`, then `n0 + s • d`
satisfies `A * (n0 + s • d) = a` for every `s : ZMod r`. -/
theorem oracle_coset_preserved {r q m : ℕ}
    (A : Fin q → Fin m → ZMod r) (a : Fin q → ZMod r)
    (n0 d : Fin m → ZMod r)
    (hn0 : ∀ i, ∑ j, A i j * n0 j = a i)
    (hd : ∀ i, ∑ j, A i j * d j = 0)
    (s : ZMod r) (i : Fin q) :
    ∑ j, A i j * (n0 j + s * d j) = a i := by
  have hsplit : ∑ j, A i j * (n0 j + s * d j) =
      (∑ j, A i j * n0 j) + s * (∑ j, A i j * d j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, hn0 i, hd i, mul_zero, add_zero]

/-- **Exact cardinality `r` of the kernel-generated solution coset** when `d j0 ≠ 0`. -/
theorem oracle_coset_card {r m : ℕ} [Fact (Nat.Prime r)]
    (n0 d : Fin m → ZMod r) (j0 : Fin m) (hd : d j0 ≠ 0) :
    (Finset.univ.image (fun s : ZMod r => fun j => n0 j + s * d j)).card = r := by
  have hinj : Function.Injective (fun s : ZMod r => fun j => n0 j + s * d j) := by
    intro s1 s2 h
    have hj := congrFun h j0
    have hmul : (s1 - s2) * d j0 = 0 := by linear_combination hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

end T2511_R53_2

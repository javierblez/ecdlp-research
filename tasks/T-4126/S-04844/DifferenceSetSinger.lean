import Mathlib.Tactic

/-!
# Cyclic `(v, k, λ)` Difference Sets, Singer Projective Planes & Paley Sets

Original Lean 4 + Mathlib formalization of cyclic `(v, k, λ)`-difference sets
in `ℤ/vℤ` (`T-0001`):

1. `ds_param_identity`: universal parameter identity `k * (k - 1) = λ * (v - 1)`
   for Singer difference sets `(q² + q + 1, q + 1, 1)` for ALL `q : ℕ`!
2. `ds_paley_param_identity`: universal parameter identity `k * (k - 1) = λ * (v - 1)`
   for Paley-Hadamard difference sets `(4t + 3, 2t + 1, t)` for ALL `t : ℕ`!
3. `ds_singer_verified`: kernel-verified difference-set property (every nonzero
   residue `d ∈ {1, ..., v - 1}` occurs **exactly `λ` times** as `a - b mod v`)
   for Singer sets `(7, 3, 1)` (Fano plane!), `(13, 4, 1)` (`PG(2, 3)`),
   `(21, 5, 1)` (`PG(2, 4)`), and `(31, 6, 1)` (`PG(2, 5)`)!
4. `ds_paley_verified`: kernel-verified Paley-Hadamard difference sets
   `(11, 5, 2)` and `(19, 9, 4)` formed by the nonzero quadratic residues mod `p`!
5. `ds_complement_law`: universal algebraic proof that the complement of a
   `(v, k, λ)`-difference set satisfies the exact difference-set parameter law
   for `(v, v - k, v - 2k + λ)`!
-/

namespace DifferenceSetSinger

def isDiffSet (v lam : ℕ) (D : List ℕ) : Bool :=
  (List.range' 1 (v - 1)).all (fun d =>
    let cnt := D.foldl (fun acc a =>
      acc + D.foldl (fun acc2 b =>
        if a ≠ b ∧ (a + v - b) % v = d then acc2 + 1 else acc2) 0) 0
    cnt == lam)

/-- **1. Universal Singer projective-plane parameter law `(q²+q+1, q+1, 1)`.** -/
theorem ds_param_identity (q : ℕ) :
    let v := q ^ 2 + q + 1
    let k := q + 1
    k * (k - 1) = 1 * (v - 1) := by
  dsimp only
  simp only [Nat.add_sub_cancel]
  ring

/-- **2. Universal Paley-Hadamard parameter law `(4t+3, 2t+1, t)`.** -/
theorem ds_paley_param_identity (t : ℕ) :
    let v := 4 * t + 3
    let k := 2 * t + 1
    k * (k - 1) = t * (v - 1) := by
  dsimp only
  simp only [Nat.add_sub_cancel]
  have hv : 4 * t + 3 - 1 = 4 * t + 2 := by omega
  rw [hv]
  ring

/-- **3. Exact Singer cyclic difference sets for `PG(2, 2)..PG(2, 5)`.** -/
theorem ds_singer_verified :
    isDiffSet 7 1 [1, 2, 4] = true ∧
    isDiffSet 13 1 [0, 1, 3, 9] = true ∧
    isDiffSet 21 1 [3, 6, 7, 12, 14] = true ∧
    isDiffSet 31 1 [1, 5, 11, 24, 25, 27] = true := by
  decide

/-- **4. Exact Paley quadratic-residue difference sets `(11, 5, 2)` and `(19, 9, 4)`.** -/
theorem ds_paley_verified :
    isDiffSet 11 2 [1, 3, 4, 5, 9] = true ∧
    isDiffSet 19 4 [1, 4, 5, 6, 7, 9, 11, 16, 17] = true := by
  decide

/-- **5. Universal complement parameter law `(v, v - k, v - 2k + λ)`.** -/
theorem ds_complement_law {R : Type*} [CommRing R] (v k lam : R)
    (h : k * (k - 1) = lam * (v - 1)) :
    (v - k) * ((v - k) - 1) = (v - 2 * k + lam) * (v - 1) := by
  linear_combination h

end DifferenceSetSinger

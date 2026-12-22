import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

namespace B56G_2

open Finset

/-- `Bulletproofs` (Bünz et al. S&P 2018, Sec. 4.3) Aggregated `m`-Value (`m * n`-Bit) Range-Proof
    Inner-Product Reduction over ANY `Field F`: Exact Quadratic Decomposition & Constant-Term Identity
    `t_0 = ∑_{j=0}^{m-1} z^(j + 2) * v_j + δ(y, z)`. -/
theorem bulletproofs_aggregated_range_proof {F : Type*} [Field F] {m n : ℕ}
    (v : Fin m → F) (aL aR sL sR : Fin m → Fin n → F) (y z : F) :
    let l0 : Fin m → Fin n → F := fun j i => aL j i - z
    let r0 : Fin m → Fin n → F := fun j i => y ^ (j.val * n + i.val) * (aR j i + z) + z ^ (j.val + 2) * (2 : F) ^ i.val
    let r1 : Fin m → Fin n → F := fun j i => y ^ (j.val * n + i.val) * sR j i
    let t0 : F := ∑ j : Fin m, ∑ i : Fin n, l0 j i * r0 j i
    let t1 : F := ∑ j : Fin m, ∑ i : Fin n, (l0 j i * r1 j i + sL j i * r0 j i)
    let t2 : F := ∑ j : Fin m, ∑ i : Fin n, sL j i * r1 j i
    let delta : F :=
      (z - z ^ 2) * (∑ j : Fin m, ∑ i : Fin n, y ^ (j.val * n + i.val)) -
      ∑ j : Fin m, z ^ (j.val + 3) * (∑ i : Fin n, (2 : F) ^ i.val)
    (∀ X : F,
      (∑ j : Fin m, ∑ i : Fin n, (l0 j i + sL j i * X) * (r0 j i + r1 j i * X)) =
        t0 + t1 * X + t2 * X ^ 2) ∧
    ((∀ j i, aR j i = aL j i - 1) →
     (∀ j i, aL j i * aR j i = 0) →
     (∀ j, ∑ i : Fin n, (2 : F) ^ i.val * aL j i = v j) →
      t0 = (∑ j : Fin m, z ^ (j.val + 2) * v j) + delta) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro X
    have hexp : ∀ j i,
        ((aL j i - z) + sL j i * X) *
          ((y ^ (j.val * n + i.val) * (aR j i + z) + z ^ (j.val + 2) * (2 : F) ^ i.val) +
            y ^ (j.val * n + i.val) * sR j i * X) =
        (aL j i - z) * (y ^ (j.val * n + i.val) * (aR j i + z) + z ^ (j.val + 2) * (2 : F) ^ i.val) +
        ((aL j i - z) * (y ^ (j.val * n + i.val) * sR j i) +
          sL j i * (y ^ (j.val * n + i.val) * (aR j i + z) + z ^ (j.val + 2) * (2 : F) ^ i.val)) * X +
        (sL j i * (y ^ (j.val * n + i.val) * sR j i)) * X ^ 2 := fun j i => by ring
    simp_rw [hexp]
    simp only [sum_add_distrib, ← sum_mul]
  · intro haR hbit hval
    have hterm : ∀ j i,
        (aL j i - z) * (y ^ (j.val * n + i.val) * (aR j i + z) + z ^ (j.val + 2) * (2 : F) ^ i.val) =
        z ^ (j.val + 2) * ((2 : F) ^ i.val * aL j i) +
        (z - z ^ 2) * y ^ (j.val * n + i.val) -
        z ^ (j.val + 3) * (2 : F) ^ i.val := by
      intro j i
      have h1 : (aL j i - z) * (aR j i + z) = z - z ^ 2 := by
        calc (aL j i - z) * (aR j i + z)
            = aL j i * aR j i + z * (aL j i - aR j i) - z ^ 2 := by ring
          _ = 0 + z * (aL j i - (aL j i - 1)) - z ^ 2 := by rw [hbit j i, haR j i]
          _ = z - z ^ 2 := by ring
      have hz3 : z * z ^ (j.val + 2) = z ^ (j.val + 3) := by rw [pow_succ']; ring
      calc (aL j i - z) * (y ^ (j.val * n + i.val) * (aR j i + z) + z ^ (j.val + 2) * (2 : F) ^ i.val)
          = y ^ (j.val * n + i.val) * ((aL j i - z) * (aR j i + z)) +
            z ^ (j.val + 2) * ((2 : F) ^ i.val * aL j i) -
            (z * z ^ (j.val + 2)) * (2 : F) ^ i.val := by ring
        _ = z ^ (j.val + 2) * ((2 : F) ^ i.val * aL j i) +
            (z - z ^ 2) * y ^ (j.val * n + i.val) -
            z ^ (j.val + 3) * (2 : F) ^ i.val := by rw [h1, hz3]; ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have hsumv : (∑ j : Fin m, z ^ (j.val + 2) * ∑ i : Fin n, (2 : F) ^ i.val * aL j i) =
        ∑ j : Fin m, z ^ (j.val + 2) * v j :=
      sum_congr rfl fun j _ => by rw [hval j]
    rw [hsumv]; ring

end B56G_2

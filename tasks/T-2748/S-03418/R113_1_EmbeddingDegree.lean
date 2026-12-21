import Mathlib

namespace R113_1_EmbeddingDegree

/-- Multiplicative closure of the embedding-degree relation `(p : ZMod r)^k = 1`:
if `p^k = 1` in `ZMod r`, then `p^(k * m) = 1` for every `m : ℕ`. -/
theorem embedding_degree_mul_closure (p r k m : ℕ)
    (hk : (p : ZMod r) ^ k = 1) :
    (p : ZMod r) ^ (k * m) = 1 := by
  rw [pow_mul, hk, one_pow]

/-- Supersingular trace-zero (`t = 0`, `#E(F_p) = p + 1`) implies embedding degree `k ≤ 2`:
if `r ∣ p + 1`, then `(p : ZMod r)^2 = 1`. -/
theorem trace_zero_implies_k_divides_two (p r : ℕ) (hdvd : r ∣ p + 1) :
    (p : ZMod r) ^ 2 = 1 := by
  have hp1 : ((p + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff (p + 1) r).mpr hdvd
  have hp : (p : ZMod r) = -1 := by
    push_cast at hp1
    linear_combination hp1
  rw [hp]
  ring

/-- Fermat upper bound on embedding degree: for prime `r` not dividing `p`, `(p : ZMod r)^(r - 1) = 1`. -/
theorem embedding_degree_divides_r_sub_one (p r : ℕ) [Fact r.Prime] (hp : (p : ZMod r) ≠ 0) :
    (p : ZMod r) ^ (r - 1) = 1 :=
  ZMod.pow_card_sub_one_eq_one hp

end R113_1_EmbeddingDegree

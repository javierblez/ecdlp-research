import Mathlib

namespace R117_1_KangarooSound

/-- Exact Pollard-Kangaroo tame-wild collision extraction in any `AddCommGroup`:
if `(b + d_t) • P = Q + d_w • P`, then `Q = (b + d_t - d_w) • P`. -/
theorem kangaroo_tame_wild_extract {G : Type*} [AddCommGroup G] (P Q : G) (b d_t d_w : ℤ)
    (hcoll : (b + d_t) • P = Q + d_w • P) :
    Q = (b + d_t - d_w) • P := by
  rw [sub_zsmul, hcoll]
  abel

/-- Exact interval-shift reduction: if `Q = x • P` with `a ≤ x ≤ b`, then
`Q - a • P = (x - a) • P` with `0 ≤ x - a ≤ b - a`. -/
theorem interval_shift_reduction {G : Type*} [AddCommGroup G] (P Q : G) (a b x : ℤ)
    (hQ : Q = x • P) (ha : a ≤ x) (hb : x ≤ b) :
    Q - a • P = (x - a) • P ∧ 0 ≤ x - a ∧ x - a ≤ b - a := by
  refine ⟨?_, by omega, by omega⟩
  rw [hQ, sub_zsmul]; abel

end R117_1_KangarooSound

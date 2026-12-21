import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B12G_2

/-- Baby-Step Giant-Step AM-GM space-time optimality bound: covering order `N` via `B` baby steps
    and `G` giant steps (`N ≤ B * G`) requires `(B + G)^2 ≥ 4 * N` (so `B + G ≥ 2*√N`), with
    strict excess `(B - G)^2` whenever `B ≠ G`. -/
theorem bsgs_spacetime_amgm_bound (N B G : ℤ) (hcov : N ≤ B * G) :
    (B + G) ^ 2 = 4 * B * G + (B - G) ^ 2 ∧ 4 * N ≤ (B + G) ^ 2 := by
  have hid : (B + G) ^ 2 = 4 * B * G + (B - G) ^ 2 := by ring
  refine ⟨hid, ?_⟩
  nlinarith [sq_nonneg (B - G)]

/-- Exact Hasse quadratic-twist product bracket: for ANY elliptic curve `#E = p + 1 - t` and its
    quadratic twist `#E' = p + 1 + t` obeying Hasse's theorem `t^2 ≤ 4*p`, prove `#E + #E' = 2*(p + 1)`,
    `#E * #E' = (p + 1)^2 - t^2`, and `(p - 1)^2 ≤ #E * #E' ≤ (p + 1)^2`. -/
theorem hasse_twist_product_bracket (p t : ℤ) (hhasse : t ^ 2 ≤ 4 * p) :
    let E := p + 1 - t
    let Et := p + 1 + t
    (E + Et = 2 * (p + 1)) ∧
    (E * Et = (p + 1) ^ 2 - t ^ 2) ∧
    ((p - 1) ^ 2 ≤ E * Et ∧ E * Et ≤ (p + 1) ^ 2) := by
  dsimp only
  have hprod : (p + 1 - t) * (p + 1 + t) = (p + 1) ^ 2 - t ^ 2 := by ring
  refine ⟨by ring, hprod, ?_, ?_⟩
  · have hdiff : (p + 1) ^ 2 - (p - 1) ^ 2 = 4 * p := by ring
    linarith
  · nlinarith [sq_nonneg t]

end B12G_2

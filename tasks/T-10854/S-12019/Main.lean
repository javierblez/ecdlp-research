import Mathlib.Tactic

namespace ECDLP
namespace R1120

/-! # T-10854: H3 weak-target density corollary (`W_tgt = 0`)

Self-contained corollary of `ECDLP.R1120.H3` case `W_tgt = 0`: for natural
numbers `r N_iso M_weak c W_find W_tot` with `1 <= c`, `1 <= M_weak`,
`W_find <= W_tot`, `N_iso <= c * M_weak * W_find`, and
`(c * M_weak)^2 * r <= N_iso^2`, we have `r <= W_find^2` (intermediate),
`r <= W_tot^2`, and `W_find^2 <= W_tot^2`.
-/

/-- H3 weak-target corollary: `c, M_weak >= 1` and the density/isogeny
bound force `r <= W_find^2 <= W_tot^2`. -/
theorem H3_weak_target_corollary (r N_iso M_weak c W_find W_tot : Nat)
    (hc : 1 <= c)
    (hM : 1 <= M_weak)
    (hW : W_find <= W_tot)
    (hN : N_iso <= c * M_weak * W_find)
    (hDens : (c * M_weak) ^ 2 * r <= N_iso ^ 2) :
    r <= W_tot ^ 2 ∧ W_find ^ 2 <= W_tot ^ 2 ∧ r <= W_find ^ 2 := by
  -- The density inequality transfers through N_iso <= (c*M_weak)*W_find.
  have hNsq : N_iso ^ 2 <= (c * M_weak * W_find) ^ 2 :=
    Nat.pow_le_pow_left hN 2
  have hApos : 0 < (c * M_weak) ^ 2 := by
    have hcpos : 0 < c := by omega
    have hMpos : 0 < M_weak := by omega
    have hApos' : 0 < c * M_weak := Nat.mul_pos hcpos hMpos
    exact pow_pos hApos' 2
  have hmid : (c * M_weak) ^ 2 * r <= (c * M_weak) ^ 2 * W_find ^ 2 := by
    calc
      (c * M_weak) ^ 2 * r <= N_iso ^ 2 := hDens
      _ <= (c * M_weak * W_find) ^ 2 := hNsq
      _ = (c * M_weak) ^ 2 * W_find ^ 2 := by ring
  have hr_find : r <= W_find ^ 2 :=
    Nat.le_of_mul_le_mul_left hmid hApos
  have hfind_tot : W_find ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left hW 2
  have hr_tot : r <= W_tot ^ 2 := le_trans hr_find hfind_tot
  exact ⟨hr_tot, hfind_tot, hr_find⟩

/-- `main` alias for the H3 weak-target corollary. -/
theorem main (r N_iso M_weak c W_find W_tot : Nat)
    (hc : 1 <= c)
    (hM : 1 <= M_weak)
    (hW : W_find <= W_tot)
    (hN : N_iso <= c * M_weak * W_find)
    (hDens : (c * M_weak) ^ 2 * r <= N_iso ^ 2) :
    r <= W_tot ^ 2 ∧ W_find ^ 2 <= W_tot ^ 2 ∧ r <= W_find ^ 2 :=
  H3_weak_target_corollary r N_iso M_weak c W_find W_tot
    hc hM hW hN hDens

end R1120
end ECDLP

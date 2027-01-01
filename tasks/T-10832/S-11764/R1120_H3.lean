namespace ECDLP.R1120

/-- Tate-invariant hybrid collapse (H3): either the target search already
    reaches `sqrt r`, or a weak-target isogeny search bounded by
    `c * M_weak * W_find` together with `(c * M_weak)^2 * r <= N_iso^2`
    forces `r <= W_find^2`. In both cases `r <= W_tot^2`. -/
theorem H3
    (r N_iso M_weak c W_find W_tgt W_tot : Nat)
    (hc : 1 <= c)
    (hM : 1 <= M_weak)
    (hW : W_find + W_tgt <= W_tot)
    (h : r <= W_tgt ^ 2 ∨
      (N_iso <= c * M_weak * W_find ∧ (c * M_weak) ^ 2 * r <= N_iso ^ 2)) :
    r <= W_tot ^ 2 := by
  have hfind_le : W_find <= W_tot := by omega
  have htgt_le : W_tgt <= W_tot := by omega
  rcases h with h1 | ⟨h2, h3⟩
  · exact Nat.le_trans h1 (Nat.pow_le_pow_left htgt_le 2)
  · have hcm_pos : 0 < (c * M_weak) ^ 2 := by
      apply Nat.pow_pos
      exact Nat.mul_pos (by omega) (by omega)
    have hsq : N_iso ^ 2 <= (c * M_weak * W_find) ^ 2 :=
      Nat.pow_le_pow_left h2 2
    have h4 : (c * M_weak) ^ 2 * r <= (c * M_weak) ^ 2 * W_find ^ 2 :=
      Nat.le_trans h3 (by
        have heq : (c * M_weak * W_find) ^ 2
            = (c * M_weak) ^ 2 * W_find ^ 2 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            ac_rfl
        omega)
    have h5 : r <= W_find ^ 2 := Nat.le_of_mul_le_mul_left h4 hcm_pos
    exact Nat.le_trans h5 (Nat.pow_le_pow_left hfind_le 2)

end ECDLP.R1120

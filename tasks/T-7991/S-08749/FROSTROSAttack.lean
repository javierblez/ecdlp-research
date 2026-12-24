import Mathlib

/-!
# T-7991: Polynomial-Time Parallel-Session ROS Forgery on Unbound 2-Round Schnorr vs. FROST Binding Defense

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) covering:
1. `nat_lt_two_pow_bits_sum`: every natural number `Δ < 2^l` admits an exact bit vector
   `b : Fin l → Bool` with `∑ j : Fin l, (if b j then 2^(j:ℕ) else 0) = Δ`.
2. `ros_binary_challenge_synthesis`: over any `[Field F]` (e.g. `ZMod r`), given `l` open
   sessions with distinct challenges `c0 j ≠ c1 j` and weights `w j = 2^(j:ℕ) / (c1 j - c0 j)`,
   choosing bit vector `b` synthesizes the exact linear combination
   `∑ j, w j * (if b j then c1 j else c0 j) = (∑ j, w j * c0 j) + ∑ j, (if b j then 2^(j:ℕ) else 0)`.
3. `ros_unbound_forgery_valid`: in any `[AddCommGroup G]` where `r • Y = 0`, combining `l`
   unbound 2-round Schnorr responses (`s j • G = D j + c j • Y`) with weights `w j` satisfying
   `r ∣ ((∑ j, w j * c j) - c_star)` produces a valid forged Schnorr signature
   `s_star • G = R_star + c_star • Y` for `R_star = ∑ j, w j • D j` and `s_star = ∑ j, w j * s j`.
4. `ros_bound_nonce_mismatch_defeats_forgery`: when FROST binding factors `ρ_j` couple each
   session commitment to the message (`R_j = D_j + ρ_j • E_j`), combining responses yields
   `s_star • G = (∑ j, w j • D j) + (∑ j, (w j * ρ j) • E j) + c_star • Y`; if the accumulated
   binding shift deviates from the committed target `R_star` by a nonzero group element,
   the linear ROS forgery strictly fails (`s_star • G ≠ R_star + c_star • Y`).
-/

namespace FROSTROSAttack

section BinaryExpansion

/-- Every `Δ < 2^l` has an exact `l`-bit binary expansion over `Fin l`. -/
theorem nat_lt_two_pow_bits_sum :
    ∀ (l Δ : ℕ), Δ < 2 ^ l →
      ∃ b : Fin l → Bool, (∑ j : Fin l, if b j then 2 ^ (j : ℕ) else 0) = Δ
  | 0, Δ, h => by
      have h0 : Δ = 0 := by omega
      exact ⟨Fin.elim0, by simp [h0]⟩
  | l + 1, Δ, h => by
      have hhalf : Δ / 2 < 2 ^ l := by
        rw [pow_succ'] at h
        omega
      obtain ⟨b_hi, hb_hi⟩ := nat_lt_two_pow_bits_sum l (Δ / 2) hhalf
      let b : Fin (l + 1) → Bool := Fin.cons (Δ % 2 == 1) b_hi
      refine ⟨b, ?_⟩
      rw [Fin.sum_univ_succ]
      have h0 : b 0 = (Δ % 2 == 1) := rfl
      have hsucc : ∀ j : Fin l, b j.succ = b_hi j := fun _ => rfl
      simp only [h0, hsucc, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
      have hmul : (∑ j : Fin l, if b_hi j then 2 * 2 ^ (j : ℕ) else 0) =
          2 * (∑ j : Fin l, if b_hi j then 2 ^ (j : ℕ) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        cases b_hi j <;> simp
      rw [hmul, hb_hi]
      have hmod : Δ % 2 = 0 ∨ Δ % 2 = 1 := Nat.mod_two_eq_zero_or_one Δ
      rcases hmod with h0' | h1'
      · simp [h0']; omega
      · simp [h1']; omega

end BinaryExpansion

section ROSLinearSynthesis

variable {F : Type*} [Field F]

/-- **Benhamouda et al. (EUROCRYPT 2021) polynomial-time ROS challenge synthesis**:
given `l` sessions with distinct challenges `c0 j ≠ c1 j` and weights
`w j = (2 : F)^(j:ℕ) / (c1 j - c0 j)`, selecting bit `b j` in each session shifts the
weighted challenge sum by the exact binary number `∑ j, if b j then 2^j else 0`. -/
theorem ros_binary_challenge_synthesis {l : ℕ}
    (c0 c1 : Fin l → F) (hne : ∀ j : Fin l, c0 j ≠ c1 j) (b : Fin l → Bool) :
    let w : Fin l → F := fun j => ((2 : F) ^ (j : ℕ)) / (c1 j - c0 j)
    (∑ j : Fin l, w j * (if b j then c1 j else c0 j)) =
      (∑ j : Fin l, w j * c0 j) + (∑ j : Fin l, if b j then (2 : F) ^ (j : ℕ) else 0) := by
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hden : c1 j - c0 j ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne j))
  cases b j
  · simp
  · simp only [↓reduceIte]
    field_simp [hden]
    ring

end ROSLinearSynthesis

section UnboundForgeriesAndFROSTDefense

variable {G : Type*} [AddCommGroup G]

/-- **Unbound 2-round Schnorr ROS forgery validity**: combining `l` open unbound signing
sessions (`s j • G_gen = D j + c j • Y`) with weights `w j` satisfying
`r ∣ ((∑ j, w j * c j) - c_star)` (where `r • Y = 0`) produces a valid forged Schnorr
signature `(R_star, s_star)` on the target challenge `c_star`:
`s_star • G_gen = R_star + c_star • Y`. -/
theorem ros_unbound_forgery_valid {l : ℕ}
    (G_gen Y : G) (r : ℤ) (hrY : r • Y = 0)
    (D : Fin l → G) (c s w : Fin l → ℤ) (c_star : ℤ)
    (horacle : ∀ j : Fin l, s j • G_gen = D j + c j • Y)
    (hros : r ∣ ((∑ j : Fin l, w j * c j) - c_star)) :
    let R_star : G := ∑ j : Fin l, w j • D j
    let s_star : ℤ := ∑ j : Fin l, w j * s j
    s_star • G_gen = R_star + c_star • Y := by
  dsimp only
  have hlin : (∑ j : Fin l, w j * s j) • G_gen =
      (∑ j : Fin l, w j • D j) + (∑ j : Fin l, w j * c j) • Y := by
    rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_smul, horacle j, smul_add, smul_smul]
  rw [hlin]
  rcases hros with ⟨q, hq⟩
  have hc : (∑ j : Fin l, w j * c j) = c_star + q * r := by linear_combination hq
  rw [hc, add_smul, mul_smul, hrY, smul_zero, add_zero]

/-- **FROST binding defense against linear ROS forgery**: when FROST binding factors `ρ_j`
are enabled (`s j • G_gen = (D j + ρ j • E j) + c j • Y`), the linear combination
`s_star = ∑ w j * s j` satisfies
`s_star • G_gen = (∑ w j • D j) + (∑ (w j * ρ j) • E j) + c_star • Y`.
Hence whenever the accumulated binding shift `∑ (w j * ρ j) • E j` differs from the
committed target offset `E_target`, the ROS forgery strictly fails:
`s_star • G_gen ≠ ((∑ w j • D j) + E_target) + c_star • Y`. -/
theorem ros_bound_nonce_mismatch_defeats_forgery {l : ℕ}
    (G_gen Y E_target : G) (r : ℤ) (hrY : r • Y = 0)
    (D E : Fin l → G) (ρ c s w : Fin l → ℤ) (c_star : ℤ)
    (horacle : ∀ j : Fin l, s j • G_gen = (D j + ρ j • E j) + c j • Y)
    (hros : r ∣ ((∑ j : Fin l, w j * c j) - c_star))
    (hmismatch : (∑ j : Fin l, (w j * ρ j) • E j) ≠ E_target) :
    let R_target : G := (∑ j : Fin l, w j • D j) + E_target
    let s_star : ℤ := ∑ j : Fin l, w j * s j
    s_star • G_gen ≠ R_target + c_star • Y := by
  dsimp only
  have hlin : (∑ j : Fin l, w j * s j) • G_gen =
      ((∑ j : Fin l, w j • D j) + (∑ j : Fin l, (w j * ρ j) • E j)) +
        (∑ j : Fin l, w j * c j) • Y := by
    rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_smul, horacle j, smul_add, smul_add, smul_smul, smul_smul]
  rcases hros with ⟨q, hq⟩
  have hc : (∑ j : Fin l, w j * c j) = c_star + q * r := by linear_combination hq
  rw [hc, add_smul, mul_smul, hrY, smul_zero, add_zero] at hlin
  intro heq
  rw [hlin] at heq
  apply hmismatch
  exact add_left_cancel (add_right_cancel heq)

end UnboundForgeriesAndFROSTDefense

end FROSTROSAttack

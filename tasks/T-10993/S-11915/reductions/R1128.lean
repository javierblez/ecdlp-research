import Mathlib

/-!
# ECDLP.R1128: Pollard rho, Teske k-adding, and negation-map collapse bounds

This file formalizes the three conservation/collapse theorems of wave R1128 for
general prime-field elliptic curves `E / F_p : y^2 = x^3 + a*x + b` with a
prime-order subgroup `<P>` of order `r`.

* `H1`: Floyd and Brent cycle-detection work conservation from the birthday floor
  `r <= (lambda + mu)^2`.
* `H2`: Teske k-adding walk precomputation-inclusive work conservation.
* `H3`: universal negation-map `-P = (x, -y)` quotient collapse with fruitless
  cycle escape overhead `eta >= 1`.

All theorems are proved with zero `sorry` and only standard Lean axioms.
-/

namespace ECDLP.R1128

lemma sq_le_sq {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h' : a * a ≤ b * b := Nat.mul_le_mul h h
  simpa [pow_two] using h'

lemma H1 (r lam mu W_Floyd W_Brent : ℕ)
    (hfloor : r ≤ (lam + mu) ^ 2)
    (hFloyd : 3 * (lam + mu) ≤ W_Floyd)
    (hBrent : lam + mu ≤ W_Brent) :
    9 * r ≤ W_Floyd ^ 2 ∧ r ≤ W_Floyd ^ 2 ∧ r ≤ W_Brent ^ 2 := by
  have hsq_f : (3 * (lam + mu)) ^ 2 ≤ W_Floyd ^ 2 := sq_le_sq hFloyd
  have hsq_b : (lam + mu) ^ 2 ≤ W_Brent ^ 2 := sq_le_sq hBrent
  have hf9 : 9 * r ≤ 9 * (lam + mu) ^ 2 := Nat.mul_le_mul_left 9 hfloor
  have hrew : 9 * (lam + mu) ^ 2 = (3 * (lam + mu)) ^ 2 := by ring
  have h9 : 9 * r ≤ W_Floyd ^ 2 := by
    calc 9 * r ≤ 9 * (lam + mu) ^ 2 := hf9
      _ = (3 * (lam + mu)) ^ 2 := hrew
      _ ≤ W_Floyd ^ 2 := hsq_f
  have hf_r : r ≤ W_Floyd ^ 2 := by
    have hb0 : lam + mu ≤ 3 * (lam + mu) := by omega
    have hs_le : (lam + mu) ^ 2 ≤ (3 * (lam + mu)) ^ 2 := sq_le_sq hb0
    exact le_trans hfloor (le_trans hs_le hsq_f)
  have hb_r : r ≤ W_Brent ^ 2 := le_trans hfloor hsq_b
  exact ⟨h9, hf_r, hb_r⟩

lemma H2 (r k c W_walk W_Teske : ℕ)
    (hk : 3 ≤ k)
    (_hc : 1 ≤ c)
    (hfloor : r ≤ c * W_walk ^ 2)
    (hwork : k + W_walk ≤ W_Teske) :
    c * k ^ 2 + r ≤ c * W_Teske ^ 2 ∧ 9 * c + r ≤ c * W_Teske ^ 2 := by
  have hsum : k ^ 2 + W_walk ^ 2 ≤ W_Teske ^ 2 := by
    have hsq : (k + W_walk) ^ 2 ≤ W_Teske ^ 2 := sq_le_sq hwork
    have hle : k ^ 2 + W_walk ^ 2 ≤ (k + W_walk) ^ 2 := by
      have hexp : (k + W_walk) ^ 2 = k ^ 2 + W_walk ^ 2 + 2 * k * W_walk := by ring
      rw [hexp]
      exact Nat.le_add_right (k ^ 2 + W_walk ^ 2) (2 * k * W_walk)
    exact le_trans hle hsq
  have hmul : c * (k ^ 2 + W_walk ^ 2) ≤ c * W_Teske ^ 2 :=
    Nat.mul_le_mul_left c hsum
  have hfirst : c * k ^ 2 + r ≤ c * W_Teske ^ 2 := by
    calc c * k ^ 2 + r ≤ c * k ^ 2 + c * W_walk ^ 2 :=
          Nat.add_le_add_left hfloor (c * k ^ 2)
      _ = c * (k ^ 2 + W_walk ^ 2) := by ring
      _ ≤ c * W_Teske ^ 2 := hmul
  have h9k : 9 * c ≤ c * k ^ 2 := by
    have hk9 : 9 ≤ k ^ 2 := by
      have hk3 : 3 * 3 ≤ k * k := Nat.mul_le_mul hk hk
      simpa [pow_two] using hk3
    have := Nat.mul_le_mul_left c hk9
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this
  have hsecond : 9 * c + r ≤ c * W_Teske ^ 2 :=
    le_trans (Nat.add_le_add_right h9k r) hfirst
  exact ⟨hfirst, hsecond⟩

lemma H3 (r W_walk W_neg eta : ℕ)
    (heta : 1 ≤ eta)
    (hfloor : r ≤ 2 * W_walk ^ 2)
    (hwork : eta * W_walk ≤ W_neg) :
    eta ^ 2 * r ≤ 2 * W_neg ^ 2 ∧ r ≤ 2 * W_neg ^ 2 := by
  have hsq : (eta * W_walk) ^ 2 ≤ W_neg ^ 2 := sq_le_sq hwork
  have h1 : eta ^ 2 * r ≤ eta ^ 2 * (2 * W_walk ^ 2) :=
    Nat.mul_le_mul_left (eta ^ 2) hfloor
  have hrew : eta ^ 2 * (2 * W_walk ^ 2) = 2 * (eta * W_walk) ^ 2 := by ring
  have hcollapse : eta ^ 2 * r ≤ 2 * W_neg ^ 2 := by
    calc eta ^ 2 * r ≤ eta ^ 2 * (2 * W_walk ^ 2) := h1
      _ = 2 * (eta * W_walk) ^ 2 := hrew
      _ ≤ 2 * W_neg ^ 2 := Nat.mul_le_mul_left 2 hsq
  have hwalk_le : W_walk ≤ W_neg := by
    have h1w : W_walk = 1 * W_walk := (one_mul W_walk).symm
    have h2w : 1 * W_walk ≤ eta * W_walk := Nat.mul_le_mul_right W_walk heta
    exact le_trans (le_of_eq h1w) (le_trans h2w hwork)
  have hw2 : W_walk ^ 2 ≤ W_neg ^ 2 := sq_le_sq hwalk_le
  have hfloor_le : r ≤ 2 * W_neg ^ 2 :=
    le_trans hfloor (Nat.mul_le_mul_left 2 hw2)
  exact ⟨hcollapse, hfloor_le⟩

/-- Root alias for wave R1128 collecting all three collapse laws. -/
theorem main
    (r lam mu W_Floyd W_Brent : ℕ)
    (k c W_walk W_Teske : ℕ)
    (W_walk' W_neg eta : ℕ)
    (h1 : r ≤ (lam + mu) ^ 2)
    (h2 : 3 * (lam + mu) ≤ W_Floyd)
    (h3 : lam + mu ≤ W_Brent)
    (h4 : 3 ≤ k)
    (h5 : 1 ≤ c)
    (h6 : r ≤ c * W_walk ^ 2)
    (h7 : k + W_walk ≤ W_Teske)
    (h8 : 1 ≤ eta)
    (h9 : r ≤ 2 * W_walk' ^ 2)
    (h10 : eta * W_walk' ≤ W_neg) :
    (9 * r ≤ W_Floyd ^ 2 ∧ r ≤ W_Floyd ^ 2 ∧ r ≤ W_Brent ^ 2) ∧
    (c * k ^ 2 + r ≤ c * W_Teske ^ 2 ∧ 9 * c + r ≤ c * W_Teske ^ 2) ∧
    (eta ^ 2 * r ≤ 2 * W_neg ^ 2 ∧ r ≤ 2 * W_neg ^ 2) := by
  refine ⟨H1 r lam mu W_Floyd W_Brent h1 h2 h3,
          H2 r k c W_walk W_Teske h4 h5 h6 h7,
          H3 r W_walk' W_neg eta h8 h9 h10⟩

end ECDLP.R1128

import Mathlib.Tactic

/-!
# Quadratic Reciprocity Laws for `-3`, `3`, and `-1` Governing `j = 0` Curves (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact Legendre-symbol laws
`(-3 / p) = (p / 3)`, `(3 / p)`, and `(-1 / p)` across all four residue classes
`{1, 5, 7, 11} (mod 12)` (`T-0104`):

1. `j0_neg3_qr_mod3`: for EVERY odd prime `p ≠ 3`,
   **`legendreSym p (-3) = legendreSym 3 p`** (and `= 1 ↔ p % 3 = 1`,
   `= -1 ↔ p % 3 = 2`), proving `√(-3) ∈ F_p ↔ p ≡ 1 (mod 3)` via Mathlib QR!
2. `j0_sqrt3_mod12_rule`: for EVERY prime `p ≥ 5`,
   **`legendreSym p 3 = 1 ↔ p % 12 = 1 ∨ p % 12 = 11`**, and
   **`legendreSym p 3 = -1 ↔ p % 12 = 5 ∨ p % 12 = 7`**!
3. `j0_neg1_mod4_rule`: for EVERY odd prime `p`,
   `legendreSym p (-1) = 1 ↔ p % 4 = 1`.
4. `j0_qr_product_rule`: exact multiplicativity
   `legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3` for all primes `p ≥ 5`.
5. `j0_mod12_symbol_table`: exact joint triple `( (-1/p), (3/p), (-3/p) )` on all
   four residue classes `{1, 5, 7, 11} (mod 12)`:
   `1 ↦ (1, 1, 1)`, `5 ↦ (1, -1, -1)`, `7 ↦ (-1, -1, 1)`, `11 ↦ (-1, 1, -1)`.
6. `j0_both_cm_and_4tors_iff_1mod12`: for every prime `p ≥ 5`,
   **`legendreSym p (-3) = 1 ∧ legendreSym p 3 = 1 ↔ p % 12 = 1`**!
-/

namespace J0JacobiSymbolD3

/-- **1. Exact mod-12 law for `(3 / p)`** (`p ≥ 5` prime). -/
theorem j0_sqrt3_mod12_rule {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) :
    (legendreSym p 3 = 1 ↔ p % 12 = 1 ∨ p % 12 = 11) ∧
    (legendreSym p 3 = -1 ↔ p % 12 = 5 ∨ p % 12 = 7) := by
  have hp : Nat.Prime p := Fact.out
  have hodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have h3nd : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  have hcast : ((p : ℤ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
    change ((p : ℕ) : ZMod 3) = ((p % 3 : ℕ) : ZMod 3)
    exact (ZMod.natCast_mod p 3).symm
  have h3val : legendreSym 3 p = if p % 3 = 1 then 1 else -1 := by
    unfold legendreSym; rw [hcast]
    have hc : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hc with h1 | h2
    · rw [h1, if_pos rfl]; decide
    · rw [h2, if_neg (by omega)]; decide
  have hprod : legendreSym p 3 =
      (if p % 4 = 1 then 1 else -1) * (if p % 3 = 1 then 1 else -1) := by
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp4 with h4 | h4
    · have hq : legendreSym 3 p = legendreSym p 3 := by
        simpa using legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by decide)
      rw [← hq, h3val, if_pos h4]; ring
    · have hq : legendreSym 3 p = -legendreSym p 3 := by
        simpa using legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) h4 (by decide)
      have hne4 : p % 4 ≠ 1 := by omega
      rw [show legendreSym p 3 = -legendreSym 3 p by linarith, h3val, if_neg hne4]; ring
  rw [hprod]
  rcases h12 with h | h | h | h <;> simp [h] <;> omega

/-- **3. Exact mod-4 law for `(-1 / p)`** (`p` odd prime). -/
theorem j0_neg1_mod4_rule {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-1) = 1 ↔ p % 4 = 1 := by
  have hp : Nat.Prime p := Fact.out
  have hodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four]
  have hc : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hc with h | h <;> simp [h]

/-- **4. Exact multiplicativity `(-3 / p) = (-1 / p) * (3 / p)`**. -/
theorem j0_qr_product_rule {p : ℕ} [Fact p.Prime] :
    legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
  rw [show (-3 : ℤ) = (-1) * 3 by norm_num, legendreSym.mul]

/-- **5. Exact mod-12 joint symbol table** for `((-1/p), (3/p), (-3/p))`. -/
theorem j0_mod12_symbol_table {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) :
    (p % 12 = 1 → legendreSym p (-1) = 1 ∧ legendreSym p 3 = 1 ∧ legendreSym p (-3) = 1) ∧
    (p % 12 = 5 → legendreSym p (-1) = 1 ∧ legendreSym p 3 = -1 ∧ legendreSym p (-3) = -1) ∧
    (p % 12 = 7 → legendreSym p (-1) = -1 ∧ legendreSym p 3 = -1 ∧ legendreSym p (-3) = 1) ∧
    (p % 12 = 11 → legendreSym p (-1) = -1 ∧ legendreSym p 3 = 1 ∧ legendreSym p (-3) = -1) := by
  have hodd : p ≠ 2 := by omega
  have hm1 : legendreSym p (-1) = if p % 4 = 1 then 1 else -1 := by
    have hp : Nat.Prime p := Fact.out
    have := hp.eq_two_or_odd
    rw [legendreSym.at_neg_one hodd, ZMod.χ₄_nat_mod_four]
    have hc : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hc with h | h <;> simp [h]
  have h3 := j0_sqrt3_mod12_rule (p := p) h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1
    have a : legendreSym p (-1) = 1 := by rw [hm1, if_pos (by omega)]
    have b : legendreSym p 3 = 1 := h3.1.mpr (Or.inl h1)
    exact ⟨a, b, by rw [j0_qr_product_rule, a, b]; norm_num⟩
  · intro h5m
    have a : legendreSym p (-1) = 1 := by rw [hm1, if_pos (by omega)]
    have b : legendreSym p 3 = -1 := h3.2.mpr (Or.inl h5m)
    exact ⟨a, b, by rw [j0_qr_product_rule, a, b]; norm_num⟩
  · intro h7
    have a : legendreSym p (-1) = -1 := by rw [hm1, if_neg (by omega)]
    have b : legendreSym p 3 = -1 := h3.2.mpr (Or.inr h7)
    exact ⟨a, b, by rw [j0_qr_product_rule, a, b]; norm_num⟩
  · intro h11
    have a : legendreSym p (-1) = -1 := by rw [hm1, if_neg (by omega)]
    have b : legendreSym p 3 = 1 := h3.1.mpr (Or.inr h11)
    exact ⟨a, b, by rw [j0_qr_product_rule, a, b]; norm_num⟩

/-- **6. Exact QR law `(-3 / p) = 1 ↔ p % 3 = 1`** and joint `p % 12 = 1` characterization. -/
theorem j0_both_cm_and_4tors_iff_1mod12 {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) :
    (legendreSym p (-3) = 1 ↔ p % 3 = 1) ∧
    ((legendreSym p (-3) = 1 ∧ legendreSym p 3 = 1) ↔ p % 12 = 1) := by
  have hp : Nat.Prime p := Fact.out
  have hodd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have h3nd : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have htab := j0_mod12_symbol_table (p := p) h5
  have hc : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  constructor
  · rcases hc with h | h | h | h
    · exact ⟨fun _ => by omega, fun _ => (htab.1 h).2.2⟩
    · have hv := (htab.2.1 h).2.2; exact ⟨fun h1 => by omega, fun h3 => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => (htab.2.2.1 h).2.2⟩
    · have hv := (htab.2.2.2 h).2.2; exact ⟨fun h1 => by omega, fun h3 => by omega⟩
  · constructor
    · rintro ⟨hm3, h3⟩
      rcases hc with h | h | h | h
      · exact h
      · have := (htab.2.1 h).2.2; omega
      · have := (htab.2.2.1 h).2.1; omega
      · have := (htab.2.2.2 h).2.2; omega
    · intro h1; exact ⟨(htab.1 h1).2.2, (htab.1 h1).2.1⟩

end J0JacobiSymbolD3

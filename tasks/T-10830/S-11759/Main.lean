import Mathlib

/-!
# `ECDLP.R1120.H1`: Velu Isogeny-Transfer Work Conservation

For a general prime-field elliptic curve
`E / F_p : y^2 = x^3 + a x + b` (`p > 3`, `4 a^3 + 27 b^2 != 0 mod p`)
with a prime-order subgroup `<P>` of order `r`, transferring an ECDLP
instance along a degree-`d` isogeny `phi : E -> E'` with `gcd(d, r) = 1`
cannot yield `o(sqrt(r))` total classical work.

This file proves the purely arithmetic conservation statement `H1`.
For natural numbers `r, s, W_iso, W_tgt, W_tot` with `1 <= s` and
`W_iso + W_tgt <= W_tot`:

* Part (a): if `r <= W_tgt^2`, then
  `W_iso^2 + r <= W_tot^2` and `r <= W_tot^2`.
* Part (b): if `r <= s * W_tgt^2` and `s <= W_iso`, then
  `s^3 + r <= s * W_tot^2` and `r <= W_tot^3`.

The proof uses only elementary monotone arithmetic over `Nat`; there are
no `sorry`s, no custom axioms, and no `native_decide`.
-/

namespace ECDLP
namespace R1120

/-- Part (a): generic isogeny-transfer work conservation. -/
theorem H1_part_a (r W_iso W_tgt W_tot : ℕ)
    (h_sum : W_iso + W_tgt ≤ W_tot)
    (h_r : r ≤ W_tgt * W_tgt) :
    W_iso * W_iso + r ≤ W_tot * W_tot ∧ r ≤ W_tot * W_tot := by
  have hsq : (W_iso + W_tgt) * (W_iso + W_tgt) ≤ W_tot * W_tot :=
    Nat.mul_le_mul h_sum h_sum
  have h_expand :
      (W_iso + W_tgt) * (W_iso + W_tgt) =
        W_iso * W_iso + W_tgt * W_tgt + 2 * (W_iso * W_tgt) := by
    ring
  have hcross : W_iso * W_iso + r ≤ (W_iso + W_tgt) * (W_iso + W_tgt) := by
    rw [h_expand]
    have h1 : W_iso * W_iso + r ≤ W_iso * W_iso + W_tgt * W_tgt :=
      Nat.add_le_add_left h_r (W_iso * W_iso)
    have h2 : W_iso * W_iso + W_tgt * W_tgt ≤
        W_iso * W_iso + W_tgt * W_tgt + 2 * (W_iso * W_tgt) :=
      Nat.le_add_right (W_iso * W_iso + W_tgt * W_tgt) (2 * (W_iso * W_tgt))
    exact le_trans h1 h2
  have h_iso : W_iso * W_iso + r ≤ W_tot * W_tot := le_trans hcross hsq
  have ht_le : W_tgt ≤ W_tot := by omega
  have ht_sq : W_tgt * W_tgt ≤ W_tot * W_tot := Nat.mul_le_mul ht_le ht_le
  have h_r_tot : r ≤ W_tot * W_tot := le_trans h_r ht_sq
  exact ⟨h_iso, h_r_tot⟩

/-- Part (b): speed-factor isogeny-transfer work conservation. -/
theorem H1_part_b (r s W_iso W_tgt W_tot : ℕ)
    (h_s_pos : 1 ≤ s)
    (h_sum : W_iso + W_tgt ≤ W_tot)
    (h_r : r ≤ s * (W_tgt * W_tgt))
    (h_s_iso : s ≤ W_iso) :
    s * s * s + r ≤ s * (W_tot * W_tot) ∧
      r ≤ W_tot * W_tot * W_tot := by
  have h_s_wtgt : s + W_tgt ≤ W_tot := by omega
  have hsq : (s + W_tgt) * (s + W_tgt) ≤ W_tot * W_tot :=
    Nat.mul_le_mul h_s_wtgt h_s_wtgt
  have hmul : s * ((s + W_tgt) * (s + W_tgt)) ≤ s * (W_tot * W_tot) :=
    Nat.mul_le_mul_left s hsq
  have h_expand :
      s * ((s + W_tgt) * (s + W_tgt)) =
        s * s * s + 2 * s * s * W_tgt + s * (W_tgt * W_tgt) := by
    ring
  have h_mid : s * s * s + r ≤ s * ((s + W_tgt) * (s + W_tgt)) := by
    rw [h_expand]
    calc
      s * s * s + r ≤ s * s * s + s * (W_tgt * W_tgt) :=
        Nat.add_le_add_left h_r (s * s * s)
      _ ≤ s * s * s + (2 * s * s * W_tgt + s * (W_tgt * W_tgt)) :=
        Nat.add_le_add_left
          (Nat.le_add_left (s * (W_tgt * W_tgt)) (2 * s * s * W_tgt))
          (s * s * s)
      _ = s * s * s + 2 * s * s * W_tgt + s * (W_tgt * W_tgt) := by ring
  have h_first : s * s * s + r ≤ s * (W_tot * W_tot) := le_trans h_mid hmul
  have hs_tot : s ≤ W_tot := by omega
  have ht_tot : W_tgt ≤ W_tot := by omega
  have hW2 : W_tgt * W_tgt ≤ W_tot * W_tot := Nat.mul_le_mul ht_tot ht_tot
  have h1 : s * (W_tgt * W_tgt) ≤ W_tot * (W_tgt * W_tgt) :=
    Nat.mul_le_mul_right (W_tgt * W_tgt) hs_tot
  have h2 : W_tot * (W_tgt * W_tgt) ≤ W_tot * (W_tot * W_tot) :=
    Nat.mul_le_mul_left W_tot hW2
  have h3 : W_tot * (W_tot * W_tot) = W_tot * W_tot * W_tot := by ring
  have h_second : r ≤ W_tot * W_tot * W_tot := by
    calc
      r ≤ s * (W_tgt * W_tgt) := h_r
      _ ≤ W_tot * (W_tgt * W_tgt) := h1
      _ ≤ W_tot * (W_tot * W_tot) := h2
      _ = W_tot * W_tot * W_tot := h3
  exact ⟨h_first, h_second⟩

/-- Combined Velu isogeny-transfer work conservation statement. -/
theorem H1 (r s W_iso W_tgt W_tot : ℕ)
    (h_s_pos : 1 ≤ s)
    (h_sum : W_iso + W_tgt ≤ W_tot)
    (h_r_a : r ≤ W_tgt * W_tgt)
    (h_r_b : r ≤ s * (W_tgt * W_tgt))
    (h_s_iso : s ≤ W_iso) :
    (W_iso * W_iso + r ≤ W_tot * W_tot ∧ r ≤ W_tot * W_tot) ∧
      (s * s * s + r ≤ s * (W_tot * W_tot) ∧
        r ≤ W_tot * W_tot * W_tot) :=
  ⟨H1_part_a r W_iso W_tgt W_tot h_sum h_r_a,
    H1_part_b r s W_iso W_tgt W_tot h_s_pos h_sum h_r_b h_s_iso⟩

/-- Wrapper with the same signature as `H1`. -/
theorem prove_H1 (r s W_iso W_tgt W_tot : ℕ)
    (h_s_pos : 1 ≤ s)
    (h_sum : W_iso + W_tgt ≤ W_tot)
    (h_r_a : r ≤ W_tgt * W_tgt)
    (h_r_b : r ≤ s * (W_tgt * W_tgt))
    (h_s_iso : s ≤ W_iso) :
    (W_iso * W_iso + r ≤ W_tot * W_tot ∧ r ≤ W_tot * W_tot) ∧
      (s * s * s + r ≤ s * (W_tot * W_tot) ∧
        r ≤ W_tot * W_tot * W_tot) :=
  H1 r s W_iso W_tgt W_tot h_s_pos h_sum h_r_a h_r_b h_s_iso

/-- Main entry point, identical to `H1`. -/
theorem main (r s W_iso W_tgt W_tot : ℕ)
    (h_s_pos : 1 ≤ s)
    (h_sum : W_iso + W_tgt ≤ W_tot)
    (h_r_a : r ≤ W_tgt * W_tgt)
    (h_r_b : r ≤ s * (W_tgt * W_tgt))
    (h_s_iso : s ≤ W_iso) :
    (W_iso * W_iso + r ≤ W_tot * W_tot ∧ r ≤ W_tot * W_tot) ∧
      (s * s * s + r ≤ s * (W_tot * W_tot) ∧
        r ≤ W_tot * W_tot * W_tot) :=
  H1 r s W_iso W_tgt W_tot h_s_pos h_sum h_r_a h_r_b h_s_iso

end R1120
end ECDLP

/-- Top-level alias for `ECDLP.R1120.H1`. -/
theorem ECDLP_R1120_H1 (r s W_iso W_tgt W_tot : ℕ)
    (h_s_pos : 1 ≤ s)
    (h_sum : W_iso + W_tgt ≤ W_tot)
    (h_r_a : r ≤ W_tgt * W_tgt)
    (h_r_b : r ≤ s * (W_tgt * W_tgt))
    (h_s_iso : s ≤ W_iso) :
    (W_iso * W_iso + r ≤ W_tot * W_tot ∧ r ≤ W_tot * W_tot) ∧
      (s * s * s + r ≤ s * (W_tot * W_tot) ∧
        r ≤ W_tot * W_tot * W_tot) :=
  ECDLP.R1120.H1 r s W_iso W_tgt W_tot h_s_pos h_sum h_r_a h_r_b h_s_iso

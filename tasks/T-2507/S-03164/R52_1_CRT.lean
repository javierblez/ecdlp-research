import Mathlib

namespace T2507_R52_1

open Finset

/-!
# T-2507 (R52.1): `G_6`-Accelerated Shared-Secret Multi-Curve CRT Bijection & Product GGM Bound

For coprime positive integers `r1, r2` (`Nat.Coprime r1 r2`):
1. Explicit CRT ring equivalence `ZMod (r1 * r2) ≃+* ZMod r1 × ZMod r2` (`ZMod.chineseRemainder`)
   and exact cardinality `Fintype.card (ZMod (r1 * r2)) = r1 * r2`.
2. `G_6` product GGM upper bound: for winning sets `W1 ⊆ ZMod r1`, `W2 ⊆ ZMod r2` with
   `W1.card ≤ 6 * C(t1 + 2, 2) + 1` and `W2.card ≤ 6 * C(t2 + 2, 2) + 1`,
   `|(W1 ×ˢ W2)| / (r1 * r2) ≤ ((6 * C(t1 + 2, 2) + 1) / r1) * ((6 * C(t2 + 2, 2) + 1) / r2)`.
3. Simultaneous multi-curve certificate lemma: if `n : ℕ` satisfies `n % r1 = n1` and `n % r2 = n2`,
   and `r1 • P1 = 0`, `r2 • P2 = 0`, then `n • P1 = n1 • P1` and `n • P2 = n2 • P2`.
-/

/-- Explicit CRT ring isomorphism `ZMod (r1 * r2) ≃+* ZMod r1 × ZMod r2`. -/
def crtRingEquiv {r1 r2 : ℕ} (hcop : Nat.Coprime r1 r2) :
    ZMod (r1 * r2) ≃+* ZMod r1 × ZMod r2 :=
  ZMod.chineseRemainder hcop

/-- Exact cardinality of the CRT product space is `r1 * r2`. -/
theorem crt_card_eq (r1 r2 : ℕ) [NeZero r1] [NeZero r2] (hcop : Nat.Coprime r1 r2) :
    Fintype.card (ZMod (r1 * r2)) = r1 * r2 := by
  have he := (crtRingEquiv hcop).toEquiv
  rw [Fintype.card_congr he, Fintype.card_prod, ZMod.card, ZMod.card]

/-- **`G_6` shared-secret 2-curve CRT product GGM upper bound**. -/
theorem g6_crt_product_ggm_bound (r1 r2 t1 t2 : ℕ) [NeZero r1] [NeZero r2]
    (W1 : Finset (ZMod r1)) (W2 : Finset (ZMod r2))
    (h1 : W1.card ≤ 6 * Nat.choose (t1 + 2) 2 + 1)
    (h2 : W2.card ≤ 6 * Nat.choose (t2 + 2) 2 + 1) :
    (((W1 ×ˢ W2).card : ℚ) / ((r1 * r2 : ℕ) : ℚ)) ≤
      (((6 * Nat.choose (t1 + 2) 2 + 1 : ℕ) : ℚ) / (r1 : ℚ)) *
      (((6 * Nat.choose (t2 + 2) 2 + 1 : ℕ) : ℚ) / (r2 : ℚ)) := by
  have hr1 : (0 : ℚ) < (r1 : ℚ) := Nat.cast_pos.mpr (NeZero.pos r1)
  have hr2 : (0 : ℚ) < (r2 : ℚ) := Nat.cast_pos.mpr (NeZero.pos r2)
  rw [Finset.card_product]
  push_cast
  rw [div_mul_div_comm]
  have hnum : (W1.card : ℚ) * (W2.card : ℚ) ≤
      ((6 * Nat.choose (t1 + 2) 2 + 1 : ℕ) : ℚ) *
      ((6 * Nat.choose (t2 + 2) 2 + 1 : ℕ) : ℚ) :=
    mul_le_mul (Nat.cast_le.mpr h1) (Nat.cast_le.mpr h2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  push_cast at hnum
  exact div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hr1 hr2))

/-- Helper: `(n % r) • P = n • P` whenever `r • P = 0`. -/
theorem nsmul_mod_eq {G : Type*} [AddCommGroup G] (P : G) (r n : ℕ) (hord : r • P = 0) :
    (n % r) • P = n • P := by
  conv_rhs => rw [← Nat.div_add_mod n r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

/-- **Simultaneous multi-curve CRT certificate lemma**:
if `n % r1 = n1`, `n % r2 = n2`, `n1 • P1 = Q1`, `n2 • P2 = Q2`, `r1 • P1 = 0`, `r2 • P2 = 0`,
then `n • P1 = Q1 ∧ n • P2 = Q2`. -/
theorem crt_simultaneous_cert {G1 G2 : Type*} [AddCommGroup G1] [AddCommGroup G2]
    (P1 Q1 : G1) (P2 Q2 : G2) (r1 r2 n n1 n2 : ℕ)
    (hord1 : r1 • P1 = 0) (hord2 : r2 • P2 = 0)
    (hm1 : n % r1 = n1) (hm2 : n % r2 = n2)
    (hQ1 : n1 • P1 = Q1) (hQ2 : n2 • P2 = Q2) :
    n • P1 = Q1 ∧ n • P2 = Q2 := by
  constructor
  · rw [← nsmul_mod_eq P1 r1 n hord1, hm1, hQ1]
  · rw [← nsmul_mod_eq P2 r2 n hord2, hm2, hQ2]

end T2507_R52_1

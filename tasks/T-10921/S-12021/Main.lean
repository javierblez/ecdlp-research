import Mathlib.Tactic

namespace ECDLP
namespace R1124

lemma amgm3 (x y z : Nat) : 27 * x * y * z <= (x + y + z) ^ 3 := by
  have hx : (0 : Int) <= (x : Int) := by exact_mod_cast Nat.zero_le x
  have hy : (0 : Int) <= (y : Int) := by exact_mod_cast Nat.zero_le y
  have hz : (0 : Int) <= (z : Int) := by exact_mod_cast Nat.zero_le z
  have hU : (0 : Int) <= (x : Int) + y + z := by linarith
  have h1 : (0 : Int) <= ((x : Int) - y) ^ 2 := sq_nonneg _
  have h2 : (0 : Int) <= ((y : Int) - z) ^ 2 := sq_nonneg _
  have h3 : (0 : Int) <= ((z : Int) - x) ^ 2 := sq_nonneg _
  have hsquare : (0 : Int) <=
      (((x : Int) - y) ^ 2 + ((y : Int) - z) ^ 2 + ((z : Int) - x) ^ 2) := by
    linarith
  have hUterm : (0 : Int) <= ((x : Int) + y + z) *
      (((x : Int) - y) ^ 2 + ((y : Int) - z) ^ 2 + ((z : Int) - x) ^ 2) :=
    mul_nonneg hU hsquare
  have ht1 : (0 : Int) <= (x : Int) * ((y : Int) - z) ^ 2 := mul_nonneg hx h2
  have ht2 : (0 : Int) <= (y : Int) * ((z : Int) - x) ^ 2 := mul_nonneg hy h3
  have ht3 : (0 : Int) <= (z : Int) * ((x : Int) - y) ^ 2 := mul_nonneg hz h1
  have hid : 2 * ((((x : Int) + y + z) ^ 3) - 27 * x * y * z) =
      ((x : Int) + y + z) *
          (((x : Int) - y) ^ 2 + ((y : Int) - z) ^ 2 + ((z : Int) - x) ^ 2) +
        6 * ((x : Int) * ((y : Int) - z) ^ 2 +
          (y : Int) * ((z : Int) - x) ^ 2 +
          (z : Int) * ((x : Int) - y) ^ 2) := by ring
  have hsum : (0 : Int) <= (x : Int) * ((y : Int) - z) ^ 2 +
      (y : Int) * ((z : Int) - x) ^ 2 +
      (z : Int) * ((x : Int) - y) ^ 2 := by linarith
  have hrhs : (0 : Int) <=
      ((x : Int) + y + z) *
          (((x : Int) - y) ^ 2 + ((y : Int) - z) ^ 2 + ((z : Int) - x) ^ 2) +
        6 * ((x : Int) * ((y : Int) - z) ^ 2 +
          (y : Int) * ((z : Int) - x) ^ 2 +
          (z : Int) * ((x : Int) - y) ^ 2) := by
    nlinarith [hUterm, hsum]
  have hint : ((27 * x * y * z : Nat) : Int) <= (((x + y + z) ^ 3 : Nat) : Int) := by
    push_cast
    linarith [hid, hrhs]
  exact_mod_cast hint

/-- Three-factor Pohlig-Hellman conservation corollary. -/
theorem H1_three_factor (A B C W_A W_B W_C W_PH : Nat)
    (hA : A <= W_A ^ 2)
    (hB : B <= W_B ^ 2)
    (hC : C <= W_C ^ 2)
    (hW : W_A + W_B + W_C <= W_PH) :
    A + B + C <= W_PH ^ 2 ∧ 27 * (A * B * C) <= W_PH ^ 6 := by
  have hsum_sq : A + B + C <= W_A ^ 2 + W_B ^ 2 + W_C ^ 2 := by omega
  have hsq_ge : W_A ^ 2 + W_B ^ 2 + W_C ^ 2 <= (W_A + W_B + W_C) ^ 2 := by
    have hEq : (W_A + W_B + W_C) ^ 2 =
        W_A ^ 2 + W_B ^ 2 + W_C ^ 2 +
          2 * (W_A * W_B + W_A * W_C + W_B * W_C) := by ring
    rw [hEq]
    exact Nat.le_add_right _ _
  have hWsq : (W_A + W_B + W_C) ^ 2 <= W_PH ^ 2 :=
    Nat.pow_le_pow_left hW 2
  have hfirst : A + B + C <= W_PH ^ 2 := le_trans hsum_sq (le_trans hsq_ge hWsq)
  have hprod_le : A * B * C <= W_A ^ 2 * W_B ^ 2 * W_C ^ 2 := by
    have hAB : A * B <= W_A ^ 2 * W_B ^ 2 := Nat.mul_le_mul hA hB
    exact Nat.mul_le_mul hAB hC
  have hAM : 27 * W_A * W_B * W_C <= (W_A + W_B + W_C) ^ 3 :=
    amgm3 W_A W_B W_C
  have hAMsq : (27 * W_A * W_B * W_C) ^ 2 <=
      ((W_A + W_B + W_C) ^ 3) ^ 2 :=
    Nat.pow_le_pow_left hAM 2
  have hAMeqL : (27 * W_A * W_B * W_C) ^ 2 =
      729 * (W_A ^ 2 * W_B ^ 2 * W_C ^ 2) := by ring
  have hAMeqR : ((W_A + W_B + W_C) ^ 3) ^ 2 =
      (W_A + W_B + W_C) ^ 6 := by ring
  rw [hAMeqL, hAMeqR] at hAMsq
  have h27 : 27 * (W_A ^ 2 * W_B ^ 2 * W_C ^ 2) <=
      729 * (W_A ^ 2 * W_B ^ 2 * W_C ^ 2) := by
    exact Nat.mul_le_mul_right _ (by norm_num)
  have hWsix : (W_A + W_B + W_C) ^ 6 <= W_PH ^ 6 :=
    Nat.pow_le_pow_left hW 6
  have hsecond : 27 * (A * B * C) <= W_PH ^ 6 := by
    have hprod27 : 27 * (A * B * C) <= 27 * (W_A ^ 2 * W_B ^ 2 * W_C ^ 2) :=
      Nat.mul_le_mul_left 27 hprod_le
    exact le_trans hprod27 (le_trans h27 (le_trans hAMsq hWsix))
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for the k-factor PH conservation corollary. -/
theorem main (A B C W_A W_B W_C W_PH : Nat)
    (hA : A <= W_A ^ 2)
    (hB : B <= W_B ^ 2)
    (hC : C <= W_C ^ 2)
    (hW : W_A + W_B + W_C <= W_PH) :
    A + B + C <= W_PH ^ 2 ∧ 27 * (A * B * C) <= W_PH ^ 6 :=
  H1_three_factor A B C W_A W_B W_C W_PH hA hB hC hW

end R1124
end ECDLP

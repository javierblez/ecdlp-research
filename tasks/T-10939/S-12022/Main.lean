import Mathlib.Tactic

namespace ECDLP
namespace R1125

/-- Cubic AM-GM identity over integers:
`4(a+b)^3 - 27 a^2 b = (a - 2b)^2 (4a + b)`. -/
lemma cubic_amgm_identity (a b : Int) :
    4 * (a + b) ^ 3 - 27 * a ^ 2 * b =
      (a - 2 * b) ^ 2 * (4 * a + b) := by ring

/-- Equality case of cubic AM-GM for naturals `a,b` with `b>=1`:
`27*a^2*b = 4*(a+b)^3` iff `a = 2*b`. -/
theorem cubic_amgm_eq_iff (a b : Nat) (hb : 1 <= b) :
    27 * a ^ 2 * b = 4 * (a + b) ^ 3 ↔ a = 2 * b := by
  constructor
  · intro h
    have hid := cubic_amgm_identity (a : Int) (b : Int)
    have hcast : (27 : Int) * (a : Int) ^ 2 * (b : Int) =
        4 * ((a : Int) + (b : Int)) ^ 3 := by exact_mod_cast h
    have hprod : ((a : Int) - 2 * (b : Int)) ^ 2 *
        (4 * (a : Int) + (b : Int)) = 0 := by
      linarith
    have hbpos : (0 : Int) < (b : Int) := by exact_mod_cast hb
    have hanonneg : (0 : Int) <= (a : Int) := by exact_mod_cast Nat.zero_le a
    have hfacpos : (0 : Int) < 4 * (a : Int) + (b : Int) := by nlinarith
    have hsqzero : ((a : Int) - 2 * (b : Int)) ^ 2 = 0 := by
      exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hfacpos)
    have hlin : (a : Int) - 2 * (b : Int) = 0 := by
      nlinarith [sq_nonneg ((a : Int) - 2 * (b : Int))]
    have hInt : (a : Int) = 2 * (b : Int) := by linarith
    exact_mod_cast hInt
  · intro h
    subst h
    ring

/-- Tight `27/4` witness: `F=2, T_rel=4, r=16, W_tot=12` gives
`27*16^2 = 4*12^3`. -/
theorem tight_witness_27_4 :
    27 * (16 : Nat) ^ 2 = 4 * (12 : Nat) ^ 3 := by norm_num

/-- Same witness in the R1125.H1 variables:
`F=2, T_rel=4, r=16, W_tot=12`. -/
theorem witness_H1_parameters :
    let F := 2
    let T_rel := 4
    let r := 16
    let W_tot := 12
    T_rel = 2 * F ∧ r = T_rel * F ^ 2 ∧ W_tot = F * T_rel + F ^ 2 ∧
      27 * r ^ 2 = 4 * W_tot ^ 3 := by
  norm_num

end R1125
end ECDLP

namespace ECDLP
namespace R1125

/-- Cubic AM-GM inequality for naturals: `27*a^2*b <= 4*(a+b)^3`. -/
lemma cubic_amgm_le (a b : Nat) : 27 * a ^ 2 * b <= 4 * (a + b) ^ 3 := by
  have hid := cubic_amgm_identity (a : Int) (b : Int)
  have hsq : (0 : Int) <= ((a : Int) - 2 * (b : Int)) ^ 2 := sq_nonneg _
  have hb : (0 : Int) <= (b : Int) := by exact_mod_cast Nat.zero_le b
  have ha : (0 : Int) <= (a : Int) := by exact_mod_cast Nat.zero_le a
  have hfac : (0 : Int) <= 4 * (a : Int) + (b : Int) := by linarith
  have hnonneg : (0 : Int) <= ((a : Int) - 2 * (b : Int)) ^ 2 *
      (4 * (a : Int) + (b : Int)) := mul_nonneg hsq hfac
  have hint : ((27 * a ^ 2 * b : Nat) : Int) <=
      ((4 * (a + b) ^ 3 : Nat) : Int) := by
    push_cast
    linarith [hid, hnonneg]
  exact_mod_cast hint

/-- R1125.H1 inequality and exact equality characterization. -/
theorem H1_ineq_and_equality (F T_rel r W_rel W_LA W_tot : Nat)
    (hF : 1 <= F)
    (hr : r <= T_rel * F ^ 2)
    (hWrel : F * T_rel <= W_rel)
    (hWLA : F ^ 2 <= W_LA)
    (hWtot : W_rel + W_LA <= W_tot) :
    27 * r ^ 2 <= 4 * W_tot ^ 3 ∧ r <= W_tot ^ 2 ∧
      (27 * r ^ 2 = 4 * W_tot ^ 3 ↔
        T_rel = 2 * F ∧ r = T_rel * F ^ 2 ∧
          W_tot = F * T_rel + F ^ 2) := by
  have hFpos : 0 < F := by omega
  -- Basic chain pieces.
  have hr_sq : r ^ 2 <= (T_rel * F ^ 2) ^ 2 :=
    Nat.pow_le_pow_left hr 2
  have hstep1 : 27 * r ^ 2 <= 27 * (T_rel * F ^ 2) ^ 2 :=
    Nat.mul_le_mul_left 27 hr_sq
  have hB1_eq : 27 * (T_rel * F ^ 2) ^ 2 =
      F ^ 3 * (27 * T_rel ^ 2 * F) := by ring
  have hAM : 27 * T_rel ^ 2 * F <= 4 * (T_rel + F) ^ 3 :=
    cubic_amgm_le T_rel F
  have hB1B2 : F ^ 3 * (27 * T_rel ^ 2 * F) <=
      F ^ 3 * (4 * (T_rel + F) ^ 3) :=
    Nat.mul_le_mul_left (F ^ 3) hAM
  have hB2_eq : F ^ 3 * (4 * (T_rel + F) ^ 3) =
      4 * (F * (T_rel + F)) ^ 3 := by ring
  have hFT_le : F * (T_rel + F) <= W_tot := by
    have h1 : F * (T_rel + F) = F * T_rel + F ^ 2 := by ring
    rw [h1]
    exact le_trans (Nat.add_le_add hWrel hWLA) hWtot
  have hcube_le : 4 * (F * (T_rel + F)) ^ 3 <= 4 * W_tot ^ 3 :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hFT_le 3)
  have hchain_end : 27 * (T_rel * F ^ 2) ^ 2 <= 4 * W_tot ^ 3 := by
    calc
      27 * (T_rel * F ^ 2) ^ 2 = F ^ 3 * (27 * T_rel ^ 2 * F) := hB1_eq
      _ <= F ^ 3 * (4 * (T_rel + F) ^ 3) := hB1B2
      _ = 4 * (F * (T_rel + F)) ^ 3 := hB2_eq
      _ <= 4 * W_tot ^ 3 := hcube_le
  have hfirst : 27 * r ^ 2 <= 4 * W_tot ^ 3 :=
    le_trans hstep1 hchain_end
  -- Square-root floor r <= W_tot^2.
  have hsecond : r <= W_tot ^ 2 := by
    have hFT_rel : F * T_rel <= W_tot := by
      have h1 : F * T_rel <= F * T_rel + F ^ 2 := Nat.le_add_right _ _
      have h2 : F * T_rel + F ^ 2 <= W_rel + W_LA :=
        Nat.add_le_add hWrel hWLA
      exact le_trans h1 (le_trans h2 hWtot)
    rcases Nat.eq_zero_or_pos T_rel with hT0 | hTpos
    · subst T_rel
      have hr0 : r = 0 := by simpa using hr
      subst r
      exact Nat.zero_le _
    · have hT1 : 1 <= T_rel := hTpos
      have hTF_bound : T_rel * F ^ 2 <= (F * T_rel) ^ 2 := by
        have hEq : (F * T_rel) ^ 2 = F ^ 2 * T_rel ^ 2 := by ring
        rw [hEq]
        have hFt : F ^ 2 >= 1 := by
          have := Nat.pow_le_pow_left hF 2
          simpa using this
        have hTt : T_rel ^ 2 >= T_rel := by
          have hh : T_rel * 1 <= T_rel * T_rel :=
            Nat.mul_le_mul_left T_rel hT1
          simpa [pow_two] using hh
        calc
          T_rel * F ^ 2 = F ^ 2 * T_rel := by ring
          _ <= F ^ 2 * T_rel ^ 2 := Nat.mul_le_mul_left (F ^ 2) hTt
      have hsqrt : T_rel * F ^ 2 <= W_tot ^ 2 := by
        have hsq : (F * T_rel) ^ 2 <= W_tot ^ 2 :=
          Nat.pow_le_pow_left hFT_rel 2
        exact le_trans hTF_bound hsq
      exact le_trans hr hsqrt
  -- Equality characterization.
  have heq_iff : 27 * r ^ 2 = 4 * W_tot ^ 3 ↔
      T_rel = 2 * F ∧ r = T_rel * F ^ 2 ∧ W_tot = F * T_rel + F ^ 2 := by
    constructor
    · intro heq
      -- All inequalities in the chain are equalities.
      have hB1_le_D : 27 * (T_rel * F ^ 2) ^ 2 <= 4 * W_tot ^ 3 := hchain_end
      have hA_le_B1 := hstep1
      have hA_eq_B1 : 27 * r ^ 2 = 27 * (T_rel * F ^ 2) ^ 2 := by
        exact le_antisymm hA_le_B1 (by rw [heq]; exact hB1_le_D)
      have hB1_eq_D : 27 * (T_rel * F ^ 2) ^ 2 = 4 * W_tot ^ 3 := by
        rw [← hA_eq_B1]; exact heq
      have hB1_le_B2 : F ^ 3 * (27 * T_rel ^ 2 * F) <=
          F ^ 3 * (4 * (T_rel + F) ^ 3) := hB1B2
      have hB2_le_D : F ^ 3 * (4 * (T_rel + F) ^ 3) <= 4 * W_tot ^ 3 := by
        rw [hB2_eq]; exact hcube_le
      have hB1eq : 27 * (T_rel * F ^ 2) ^ 2 =
          F ^ 3 * (27 * T_rel ^ 2 * F) := hB1_eq
      have hB2eq : F ^ 3 * (4 * (T_rel + F) ^ 3) =
          4 * (F * (T_rel + F)) ^ 3 := hB2_eq
      have hB1_le_B2' : 27 * (T_rel * F ^ 2) ^ 2 <=
          F ^ 3 * (4 * (T_rel + F) ^ 3) := by
        rw [hB1eq]; exact hB1_le_B2
      have hB2_le_D' : F ^ 3 * (4 * (T_rel + F) ^ 3) <=
          27 * (T_rel * F ^ 2) ^ 2 := by
        rw [hB1_eq_D, hB2_eq]; exact hcube_le
      have hB1eqB2 : 27 * (T_rel * F ^ 2) ^ 2 =
          F ^ 3 * (4 * (T_rel + F) ^ 3) :=
        le_antisymm hB1_le_B2' hB2_le_D'
      -- r = T_rel * F^2
      have hr2_eq : r ^ 2 = (T_rel * F ^ 2) ^ 2 := by
        have hcancel := Nat.mul_left_cancel (by norm_num : 0 < (27 : Nat)) hA_eq_B1
        exact hcancel
      have hr_eq : r = T_rel * F ^ 2 :=
        Nat.pow_left_injective (by norm_num : (2 : Nat) ≠ 0) hr2_eq
      -- T_rel = 2F
      have hAM_eq : 27 * T_rel ^ 2 * F = 4 * (T_rel + F) ^ 3 := by
        have h1 : 27 * (T_rel * F ^ 2) ^ 2 =
            F ^ 3 * (27 * T_rel ^ 2 * F) := hB1_eq
        have h2 : F ^ 3 * (4 * (T_rel + F) ^ 3) =
            F ^ 3 * (4 * (T_rel + F) ^ 3) := rfl
        rw [h1] at hB1eqB2
        exact Nat.mul_left_cancel (pow_pos hFpos 3) hB1eqB2
      have hT_eq : T_rel = 2 * F :=
        (cubic_amgm_eq_iff T_rel F hF).mp hAM_eq
      -- W_tot = F*T_rel + F^2
      have hW_eq : W_tot = F * T_rel + F ^ 2 := by
        have hcube_eq : (F * (T_rel + F)) ^ 3 = W_tot ^ 3 := by
          have hFcube : F ^ 3 * (4 * (T_rel + F) ^ 3) = 4 * W_tot ^ 3 := by
            rw [← hB1eqB2, hB1_eq_D]
          have h1 : 4 * (F * (T_rel + F)) ^ 3 = 4 * W_tot ^ 3 := by
            rw [← hB2_eq]
            exact hFcube
          exact Nat.mul_left_cancel (by norm_num : 0 < (4 : Nat)) h1
        have hFT_eq : F * (T_rel + F) = W_tot :=
          Nat.pow_left_injective (by norm_num : (3 : Nat) ≠ 0) hcube_eq
        have hring : F * (T_rel + F) = F * T_rel + F ^ 2 := by ring
        rw [hring] at hFT_eq
        exact hFT_eq.symm
      exact ⟨hT_eq, hr_eq, hW_eq⟩
    · rintro ⟨hT, hr_eq, hW⟩
      subst T_rel
      subst r
      subst W_tot
      ring
  exact ⟨hfirst, hsecond, heq_iff⟩

end R1125
end ECDLP

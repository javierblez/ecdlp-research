import Mathlib

namespace ECDLP.R1123

theorem amgm_sq (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h : (4 * (a : ℤ) * (b : ℤ) ≤ ((a : ℤ) + (b : ℤ)) ^ 2) := by
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact_mod_cast h

theorem H1 (r M T_hit T_el D W_par : ℕ)
    (hM : 1 ≤ M) (h_tail : T_hit + D ≤ T_el)
    (h_work : M * T_el ≤ W_par) (h_floor : r ≤ (M * T_hit) ^ 2) :
    r + (M * D) ^ 2 ≤ W_par ^ 2 ∧ r ≤ W_par ^ 2 ∧ r ≤ (M * T_el) ^ 2 := by
  have hT : T_hit ≤ T_el := by omega
  have hMD : M * D ≤ M * T_el := by
    exact Nat.mul_le_mul_left M (by omega : D ≤ T_el)
  have hMTH : M * T_hit ≤ W_par :=
    le_trans (Nat.mul_le_mul_left M hT) h_work
  have hMDW : M * D ≤ W_par := le_trans hMD h_work
  have hsum' : M * (T_hit + D) ≤ W_par :=
    le_trans (Nat.mul_le_mul_left M h_tail) h_work
  have hsum : M * T_hit + M * D ≤ W_par := by
    have hEq : M * (T_hit + D) = M * T_hit + M * D := by ring
    rw [hEq] at hsum'
    exact hsum'
  have hsq : (M * T_hit + M * D) ^ 2 ≤ W_par ^ 2 :=
    Nat.pow_le_pow_left hsum 2
  have hexp : (M * T_hit + M * D) ^ 2 =
      (M * T_hit) ^ 2 + 2 * (M * T_hit) * (M * D) + (M * D) ^ 2 := by
    ring
  have hsq' : (M * T_hit) ^ 2 + 2 * (M * T_hit) * (M * D) + (M * D) ^ 2 ≤
      W_par ^ 2 := by
    simpa [hexp] using hsq
  have h1 : r + (M * D) ^ 2 ≤ (M * T_hit) ^ 2 + (M * D) ^ 2 :=
    Nat.add_le_add_right h_floor _
  have h2 : (M * T_hit) ^ 2 + (M * D) ^ 2 ≤
      (M * T_hit) ^ 2 + 2 * (M * T_hit) * (M * D) + (M * D) ^ 2 := by
    omega
  have h3 : r + (M * D) ^ 2 ≤
      (M * T_hit) ^ 2 + 2 * (M * T_hit) * (M * D) + (M * D) ^ 2 :=
    le_trans h1 h2
  have h_par : r + (M * D) ^ 2 ≤ W_par ^ 2 := le_trans h3 hsq'
  have h_par2 : r ≤ W_par ^ 2 :=
    le_trans h_floor (Nat.pow_le_pow_left hMTH 2)
  have h_el : r ≤ (M * T_el) ^ 2 :=
    le_trans h_floor (Nat.pow_le_pow_left (Nat.mul_le_mul_left M hT) 2)
  exact ⟨h_par, h_par2, h_el⟩

theorem H2 (r M D N_DP W_par C_comm W_tot : ℕ)
    (hD : 1 ≤ D) (hfloor : r ≤ W_par ^ 2)
    (hstorage : W_par ≤ D * N_DP) (hproc : M * D ≤ W_par)
    (hcomm : W_par + C_comm * N_DP ≤ W_tot) :
    r ≤ (D * N_DP) ^ 2 ∧ M ≤ N_DP ∧
      (D + C_comm) ^ 2 * r ≤ (D * W_tot) ^ 2 := by
  have h1 : r ≤ (D * N_DP) ^ 2 :=
    le_trans hfloor (Nat.pow_le_pow_left hstorage 2)
  have h2 : M ≤ N_DP := by
    have h : M * D ≤ D * N_DP := le_trans hproc hstorage
    apply Nat.le_of_mul_le_mul_left _ hD
    simpa [mul_comm] using h
  have h3 : (D + C_comm) * W_par ≤ D * W_tot := by
    have hDt : D * (W_par + C_comm * N_DP) ≤ D * W_tot :=
      Nat.mul_le_mul_left D hcomm
    have h2' : C_comm * W_par ≤ D * (C_comm * N_DP) := by
      calc
        C_comm * W_par ≤ C_comm * (D * N_DP) :=
          Nat.mul_le_mul_left C_comm hstorage
        _ = D * (C_comm * N_DP) := by ring
    have h4 : D * W_par + C_comm * W_par ≤ D * W_tot := by
      calc
        D * W_par + C_comm * W_par ≤
            D * W_par + D * (C_comm * N_DP) :=
          Nat.add_le_add_left h2' _
        _ = D * (W_par + C_comm * N_DP) := by ring
        _ ≤ D * W_tot := hDt
    calc
      (D + C_comm) * W_par = D * W_par + C_comm * W_par := by ring
      _ ≤ D * W_tot := h4
  have h5 : (D + C_comm) ^ 2 * r ≤ ((D + C_comm) * W_par) ^ 2 := by
    calc
      (D + C_comm) ^ 2 * r ≤ (D + C_comm) ^ 2 * W_par ^ 2 :=
        Nat.mul_le_mul_left _ hfloor
      _ = ((D + C_comm) * W_par) ^ 2 := by ring
  exact ⟨h1, h2, le_trans h5 (Nat.pow_le_pow_left h3 2)⟩

theorem H3_serial (r M T_hit T_el D : ℕ)
    (hM : M = 1) (h_tail : T_hit + D ≤ T_el)
    (h_floor : r ≤ (M * T_hit) ^ 2) :
    r ≤ T_el ^ 2 := by
  subst M
  have hT : T_hit ≤ T_el := by omega
  calc
    r ≤ T_hit ^ 2 := by simpa using h_floor
    _ ≤ T_el ^ 2 := Nat.pow_le_pow_left hT 2

theorem H3_zero (r M D N_DP W_par : ℕ)
    (hD : D = 1) (hfloor : r ≤ W_par ^ 2)
    (hstorage : W_par ≤ N_DP) :
    r ≤ N_DP ^ 2 := by
  subst D
  have h : W_par ≤ N_DP := by simpa using hstorage
  exact le_trans hfloor (Nat.pow_le_pow_left h 2)

theorem H3 (r M T_hit T_el D N_DP W_par : ℕ)
    (hM : M = 1) (hD : D = 1) (h_tail : T_hit + D ≤ T_el)
    (h_floor : r ≤ (M * T_hit) ^ 2) (h_total : r ≤ W_par ^ 2)
    (h_storage : W_par ≤ N_DP) :
    r ≤ T_el ^ 2 ∧ r ≤ N_DP ^ 2 :=
  ⟨H3_serial r M T_hit T_el D hM h_tail h_floor,
   H3_zero r M D N_DP W_par hD h_total h_storage⟩

theorem main (r M T_hit T_el D N_DP W_par C_comm W_tot : ℕ)
    (hM : 1 ≤ M) (h_tail : T_hit + D ≤ T_el)
    (h_work : M * T_el ≤ W_par) (h_floor : r ≤ (M * T_hit) ^ 2)
    (hD : 1 ≤ D) (h_storage : W_par ≤ D * N_DP)
    (h_proc : M * D ≤ W_par)
    (h_comm : W_par + C_comm * N_DP ≤ W_tot) :
    (r + (M * D) ^ 2 ≤ W_par ^ 2 ∧ r ≤ W_par ^ 2 ∧
        r ≤ (M * T_el) ^ 2) ∧
    (r ≤ (D * N_DP) ^ 2 ∧ M ≤ N_DP ∧
        (D + C_comm) ^ 2 * r ≤ (D * W_tot) ^ 2) ∧
    (M = 1 → r ≤ T_el ^ 2) ∧
    (D = 1 → r ≤ N_DP ^ 2) := by
  have hT : T_hit ≤ T_el := by omega
  have h_total : r ≤ W_par ^ 2 :=
    le_trans h_floor
      (Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_left M hT) h_work) 2)
  exact ⟨H1 r M T_hit T_el D W_par hM h_tail h_work h_floor,
         H2 r M D N_DP W_par C_comm W_tot hD h_total h_storage h_proc h_comm,
         fun hM1 => H3_serial r M T_hit T_el D hM1 h_tail h_floor,
         fun hD1 => by
           have h : W_par ≤ N_DP := by simpa [hD1] using h_storage
           exact H3_zero r M D N_DP W_par hD1 h_total h⟩

end ECDLP.R1123
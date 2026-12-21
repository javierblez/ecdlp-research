import Mathlib

namespace R108_2_AuxiliaryCRT

/-- CRT uniqueness for coprime auxiliary-group moduli `m1, m2`:
if `x ≡ y [MOD m1]` and `x ≡ y [MOD m2]` with `Nat.Coprime m1 m2`, then `x ≡ y [MOD m1 * m2]`. -/
theorem crt_uniqueness_coprime (m1 m2 x y : ℕ)
    (hcop : Nat.Coprime m1 m2)
    (h1 : x ≡ y [MOD m1])
    (h2 : x ≡ y [MOD m2]) :
    x ≡ y [MOD m1 * m2] :=
  (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩

/-- Exact discrete-log uniqueness from auxiliary-group modulus `M ≥ r`:
if `x < r`, `y < r`, `r ≤ M`, and `x ≡ y [MOD M]`, then `x = y`. -/
theorem auxiliary_modulus_unique (r M x y : ℕ)
    (hM : r ≤ M) (hx : x < r) (hy : y < r) (hmod : x ≡ y [MOD M]) :
    x = y := by
  have hxM : x < M := lt_of_lt_of_le hx hM
  have hyM : y < M := lt_of_lt_of_le hy hM
  rw [Nat.ModEq, Nat.mod_eq_of_lt hxM, Nat.mod_eq_of_lt hyM] at hmod
  exact hmod

/-- Total CDH oracle query bound across `k` smooth prime-power factors each costing `≤ C` calls. -/
theorem smooth_factor_query_bound (k C : ℕ) (cost : Fin k → ℕ)
    (hbound : ∀ i : Fin k, cost i ≤ C) :
    ∑ i : Fin k, cost i ≤ k * C := by
  calc ∑ i : Fin k, cost i ≤ ∑ _i : Fin k, C := Finset.sum_le_sum (fun i _ => hbound i)
    _ = k * C := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end R108_2_AuxiliaryCRT

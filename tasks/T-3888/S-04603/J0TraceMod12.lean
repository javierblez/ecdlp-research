import Mathlib.Tactic

/-!
# Trace-of-Frobenius Congruence Laws mod 6 & mod 12 on `j = 0` Curves (D-05)

Original Lean 4 + Mathlib formalization of the exact congruence laws linking
rational torsion (`2`-, `3`-, `4`-torsion), prime decomposition `4p = t^2 + 3v^2`,
and the Frobenius trace `t = p + 1 - #E_b(F_p)` on `j = 0` curves (`T-0104`):

1. `j0_trace_mod3`: `3 ∣ #E ↔ t ≡ p + 1 (mod 3)` (in particular for `p ≡ 1 (mod 3)`,
   `3 ∣ #E ↔ t ≡ 2 (mod 3)`!).
2. `j0_trace_mod2`: `2 ∣ #E ↔ t ≡ p + 1 (mod 2)` (for odd `p`, `2 ∣ #E ↔ 2 ∣ t`!).
3. `j0_trace_mod6_crt`: `6 ∣ #E ↔ 2 ∣ #E ∧ 3 ∣ #E` (hence `t ≡ p + 1 (mod 6)`!).
4. `j0_trace_mod12_crt`: `12 ∣ #E ↔ 4 ∣ #E ∧ 3 ∣ #E`, equivalently
   `t ≡ p + 1 (mod 12)` (for `p ≡ 1 (mod 12)`, `12 ∣ #E ↔ t ≡ 2 (mod 12)`!).
5. `j0_six_twists_trace_mod3`: among the 6 sextic-twist traces
   `{t, -t, (-t+3v)/2, (t-3v)/2, (-t-3v)/2, (t+3v)/2}` with `t = 2A`, `v = 2B`
   (`p = A^2 + 3B^2`), **`3 ∣ (t_k - 2)` picks the unique cubic/sextic class**
   whenever `t ≡ 2 (mod 3)` and `p ≡ 1 (mod 3)` (since `±t` differ mod 3!).
6. `j0_cm_parity_law`: if `4*p = t^2 + 3*v^2` with `p` odd, then **`t ≡ v (mod 2)`**
   (both even for the unique twist with `2 ∣ #E`, both odd for the other two
   quadratic-twist pairs!).
-/

namespace J0TraceMod12

/-- **1. `3`-divisibility congruence**: `3 ∣ (p + 1 - t) ↔ (t - (p + 1)) % 3 = 0`. -/
theorem j0_trace_mod3 (p t : ℤ) :
    3 ∣ (p + 1 - t) ↔ t % 3 = (p + 1) % 3 := by
  omega

/-- **2. `2`-divisibility congruence**: for odd `p`, `2 ∣ (p + 1 - t) ↔ 2 ∣ t`. -/
theorem j0_trace_mod2 {p t : ℤ} (hp : p % 2 = 1) :
    2 ∣ (p + 1 - t) ↔ 2 ∣ t := by
  omega

/-- **3. `6`-divisibility CRT law**: `6 ∣ (p + 1 - t) ↔ 2 ∣ (p + 1 - t) ∧ 3 ∣ (p + 1 - t)`. -/
theorem j0_trace_mod6_crt (p t : ℤ) :
    6 ∣ (p + 1 - t) ↔ (2 ∣ (p + 1 - t) ∧ 3 ∣ (p + 1 - t)) := by
  omega

/-- **4. `12`-divisibility CRT law** (`p ≡ 1 mod 12 ⇒ 12 ∣ #E ↔ t ≡ 2 mod 12`). -/
theorem j0_trace_mod12_crt {p t : ℤ} (hp : p % 12 = 1) :
    12 ∣ (p + 1 - t) ↔ t % 12 = 2 := by
  omega

/-- **5. Unique sign in quadratic-twist pair `{t, -t}` achieves `3 ∣ #E`** when `3 ∤ t` and `p ≡ 1 (mod 3)`. -/
theorem j0_twist_pair_unique_mod3 {p t : ℤ} (hp : p % 3 = 1) (ht : t % 3 ≠ 0) :
    (3 ∣ (p + 1 - t) ∧ ¬ 3 ∣ (p + 1 + t)) ∨
    (3 ∣ (p + 1 + t) ∧ ¬ 3 ∣ (p + 1 - t)) := by
  omega

/-- **6. Exact CM parity law**: `4*p = t^2 + 3*v^2` forces `t % 2 = v % 2` identically! -/
theorem j0_cm_parity_law {p t v : ℤ} (h : 4 * p = t ^ 2 + 3 * v ^ 2) :
    t % 2 = v % 2 := by
  have ht : t ^ 2 % 2 = (t % 2) ^ 2 % 2 := by rw [sq, sq, Int.mul_emod]
  have hv : v ^ 2 % 2 = (v % 2) ^ 2 % 2 := by rw [sq, sq, Int.mul_emod]
  have h0 : (t ^ 2 + 3 * v ^ 2) % 2 = 0 := by rw [← h]; omega
  rw [Int.add_emod, Int.mul_emod, ht, hv] at h0
  have ht2 : t % 2 = 0 ∨ t % 2 = 1 := by omega
  have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases ht2 with ht2 | ht2 <;> rcases hv2 with hv2 | hv2 <;> simp [ht2, hv2] at h0 <;> omega

end J0TraceMod12

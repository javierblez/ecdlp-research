import Mathlib

/-!
# T-2564: Pohlig-Hellman prime-power lifting, CRT uniqueness, and the finite-r GGM bound
-/

namespace PohligHellman

/-- **Exact prime-power lifting step**: in any additive group `G` with `(p^e) • P = 0`, if
`Q = n • P` and `n = xk + p^k * (d + p * m)` (so `d` is the `k`-th base-`p` digit of `n`),
then `(p^(e-1-k)) • (Q - xk • P) = d • ((p^(e-1)) • P)`. -/
theorem ph_lift_step {G : Type*} [AddCommGroup G] (P Q : G) (p e k xk d m n : ℕ)
    (hPe : (p ^ e) • P = 0) (hQ : Q = n • P)
    (hn : n = xk + p ^ k * (d + p * m)) (hk : k < e) :
    (p ^ (e - 1 - k)) • (Q - xk • P) = d • ((p ^ (e - 1)) • P) := by
  have h1 : Q - xk • P = (p ^ k * (d + p * m)) • P := by
    rw [hQ, hn, add_nsmul]
    abel
  rw [h1, ← mul_nsmul, mul_comm]
  have hexp : p ^ (e - 1 - k) * (p ^ k * (d + p * m)) = p ^ (e - 1) * (d + p * m) := by
    rw [← mul_assoc, ← pow_add, show e - 1 - k + k = e - 1 by omega]
  rw [hexp]
  have h2 : p ^ (e - 1) * (d + p * m) = p ^ (e - 1) * d + p ^ e * m := by
    rw [mul_add]
    congr 1
    rw [← mul_assoc, ← pow_succ, show e - 1 + 1 = e by omega]
  rw [h2, add_nsmul, mul_nsmul P (p ^ (e - 1)) d, mul_nsmul P (p ^ e) m, hPe, nsmul_zero,
    add_zero]

/-- **CRT uniqueness**: for coprime moduli `m1, m2`, two integers with the same residues
mod `m1` and mod `m2` are congruent mod `m1 * m2`. -/
theorem crt_unique (m1 m2 : ℕ) (hcop : Nat.Coprime m1 m2) (x x' : ℤ)
    (h1 : x ≡ x' [ZMOD m1]) (h2 : x ≡ x' [ZMOD m2]) :
    x ≡ x' [ZMOD (m1 * m2)] := by
  rw [Int.modEq_iff_dvd] at h1 h2 ⊢
  have hn1 : m1 ∣ (x' - x).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h
  have hn2 : m2 ∣ (x' - x).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr h2
    simpa using h
  have h12 : m1 * m2 ∣ (x' - x).natAbs := hcop.mul_dvd_of_dvd_of_dvd hn1 hn2
  have hdvd : ((m1 * m2 : ℕ) : ℤ) ∣ ((x' - x).natAbs : ℤ) := by exact_mod_cast h12
  exact dvd_trans hdvd (Int.natAbs_dvd.mpr dvd_rfl)

/-- **Finite-r GGM 1/2-probability lower bound**: if `(C(t+2,2) + 1) / r ≥ 1/2` then
`r ≤ 2 * C(t+2,2) + 2`. -/
theorem ggm_lower_bound (r t : ℕ) (hr : 0 < r)
    (h : (1 : ℚ) / 2 ≤ ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ)) :
    r ≤ 2 * Nat.choose (t + 2) 2 + 2 := by
  have hrq : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have h' : (r : ℚ) * (1 / 2) ≤ ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hrq)
    have h2 : (r : ℚ) * (((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ))
        = ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by
      field_simp
    rwa [h2] at h1
  have h2 : (r : ℚ) ≤ 2 * ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by linarith
  have h3 : (r : ℚ) ≤ ((2 * Nat.choose (t + 2) 2 + 2 : ℕ) : ℚ) := by
    have hcast : ((2 * Nat.choose (t + 2) 2 + 2 : ℕ) : ℚ)
        = 2 * ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [hcast]
    linarith
  exact_mod_cast h3

end PohligHellman

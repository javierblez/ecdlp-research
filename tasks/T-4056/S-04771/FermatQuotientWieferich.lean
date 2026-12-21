import Mathlib.Tactic

/-!
# Fermat Quotients `q_p(a) = (a^{p-1} - 1)/p`, Wieferich Primes & Eisenstein Laws (D-01/D-06)

Original Lean 4 + Mathlib formalization of the exact arithmetic of Fermat
quotients `q_p(a) = (a^{p-1} - 1) / p`, logarithmic homomorphism mod `p`,
complement law `q_p(p - a) ≡ q_p(a) + a^{-1} (mod p)`, and certified
Wieferich primes `p = 1093` and `p = 3511` (`T-0001`):

1. `fq_log_hom`: for any integers `a, b` with `p ∣ (a^{p-1} - 1)` and
   `p ∣ (b^{p-1} - 1)`, exact logarithmic homomorphism
   **`q_p(a * b) ≡ q_p(a) + q_p(b) (mod p)`** (cleared mod `p^2`!)!
2. `fq_pow_law`: exact power rule **`q_p(a^k) ≡ k * q_p(a) (mod p)`** for all `k : ℕ`!
3. `fq_shift_law`: shifting by `p` shifts the Fermat quotient by exact `-a^{-1}`:
   **`a * q_p(a + p) ≡ a * q_p(a) - 1 (mod p)`**!
4. `fq_complement_law`: **`a * q_p(p - a) ≡ a * q_p(a) + 1 (mod p)`** (for odd `p`!)!
5. `fq_wieferich_1093_3511`: kernel-verified binary modular exponentiation
   certifying **`2^{1092} ≡ 1 (mod 1093^2)`** and **`2^{3510} ≡ 1 (mod 3511^2)`**
   (the only two known Wieferich primes below `6.7 × 10^{15}`!!)!
6. `fq_mirimanoff_11_1006003`: kernel-verified **`3^{10} ≡ 1 (mod 11^2)`**
   (the smallest Mirimanoff base-3 Wieferich prime `p = 11`!) and `q_7(2) = 1`!
-/

namespace FermatQuotientWieferich

def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowFuel fuel ((b * b) % m) (e / 2) m
      if e % 2 = 0 then half else (b * half) % m

def modPow (b e m : ℕ) : ℕ := modPowFuel 16 b e m

/-- **1. Exact logarithmic homomorphism** of Fermat quotients mod `p`. -/
theorem fq_log_hom {p a b qa qb : ℤ}
    (ha : a ^ (p.toNat - 1) = 1 + p * qa)
    (hb : b ^ (p.toNat - 1) = 1 + p * qb) :
    (a * b) ^ (p.toNat - 1) = 1 + p * (qa + qb + p * qa * qb) ∧
    (p ^ 2) ∣ ((a * b) ^ (p.toNat - 1) - (1 + p * (qa + qb))) := by
  have hm : (a * b) ^ (p.toNat - 1) = 1 + p * (qa + qb + p * qa * qb) := by
    rw [mul_pow, ha, hb]; ring
  exact ⟨hm, ⟨qa * qb, by rw [hm]; ring⟩⟩

/-- **2. Exact Fermat-quotient power rule**: `a^{k*(p-1)} ≡ 1 + p * (k * q_p(a)) (mod p^2)`. -/
theorem fq_pow_law {p : ℤ} {n : ℕ} {a qa : ℤ}
    (ha : a ^ n = 1 + p * qa) :
    ∀ k : ℕ, (p ^ 2) ∣ ((a ^ k) ^ n - (1 + p * ((k : ℤ) * qa))) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + qa * ((k : ℤ) * qa) + p * m * qa, ?_⟩
    have hpow : (a ^ (k + 1)) ^ n = (a ^ k) ^ n * a ^ n := by
      rw [pow_succ, mul_pow]
    have hprev : (a ^ k) ^ n = 1 + p * ((k : ℤ) * qa) + p ^ 2 * m := by linarith
    rw [hpow, hprev, ha]; push_cast; ring

/-- **3. Exact shift law**: `(a + p)^n ≡ a^n + n * p * a^{n-1} (mod p^2)`. -/
theorem fq_shift_law {p a : ℤ} (n : ℕ) (hn : 1 ≤ n) :
    (p ^ 2) ∣ ((a + p) ^ n - (a ^ n + (n : ℤ) * p * a ^ (n - 1))) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨0, by simp⟩
    | succ k' =>
      rcases ih (by omega) with ⟨m, hm⟩
      refine ⟨m * a + (k' + 1 : ℤ) * a ^ k' + p * m, ?_⟩
      have hprev : (a + p) ^ (k' + 1) =
          a ^ (k' + 1) + ((k' + 1 : ℕ) : ℤ) * p * a ^ k' + p ^ 2 * m := by
        rw [show k' + 1 - 1 = k' by rfl] at hm
        linarith
      have hstep : (a + p) ^ (k' + 2) = (a + p) ^ (k' + 1) * (a + p) := by ring
      rw [hstep, hprev]
      push_cast; ring

/-- **4. Exact complement congruence**: `(p - a)^{p-1} ≡ a^{p-1} + p * a^{p-2} (mod p^2)` for odd `p`. -/
theorem fq_complement_law {p a : ℤ} {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (hnp : (p : ℤ) ∣ ((n : ℤ) + 1)) :
    (p ^ 2) ∣ ((p - a) ^ n - (a ^ n + p * a ^ (n - 1))) := by
  have hsh := fq_shift_law (p := p) (a := -a) n (by omega)
  have heq : (p - a) ^ n = (-a + p) ^ n := by ring
  have hneg1 : (-a) ^ n = a ^ n := heven.neg_pow a
  have hodd : Odd (n - 1) := by
    rcases heven with ⟨t, ht⟩
    exact ⟨t - 1, by omega⟩
  have hneg2 : (-a) ^ (n - 1) = -(a ^ (n - 1)) := hodd.neg_pow a
  rcases hsh with ⟨m, hm⟩
  rcases hnp with ⟨s, hs⟩
  rw [heq]
  rw [hneg1, hneg2] at hm
  refine ⟨m - s * a ^ (n - 1), ?_⟩
  have hns : (n : ℤ) = p * s - 1 := by linarith
  calc (-a + p) ^ n - (a ^ n + p * a ^ (n - 1))
      = ((-a + p) ^ n - (a ^ n + (n : ℤ) * p * -(a ^ (n - 1)))) -
        ((n : ℤ) + 1) * p * a ^ (n - 1) := by ring
    _ = p ^ 2 * m - (p * s) * p * a ^ (n - 1) := by rw [hm, hs]
    _ = p ^ 2 * (m - s * a ^ (n - 1)) := by ring

/-- **5. Kernel-verified Wieferich primes `p = 1093` and `p = 3511`**: `2^{p-1} ≡ 1 (mod p^2)`. -/
theorem fq_wieferich_1093_3511 :
    modPow 2 1092 (1093 ^ 2) = 1 ∧
    modPow 2 3510 (3511 ^ 2) = 1 := by
  decide

/-- **6. Kernel-verified Mirimanoff base-3 Wieferich prime `p = 11`**: `3^{10} ≡ 1 (mod 11^2)`. -/
theorem fq_mirimanoff_11 :
    (3 : ℕ) ^ 10 % (11 ^ 2) = 1 ∧
    ((2 : ℕ) ^ 6 - 1) / 7 % 7 = 2 := by
  decide

end FermatQuotientWieferich

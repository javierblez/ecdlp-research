-- Lean 4 proof of T-10071: Non-anomalous formal-logarithm homomorphism vanishing
-- For distinct primes p ≠ r:
-- (1) Nat.Coprime r p (gcd(r, p) = 1)
-- (2) (p : Z) + 1 - (r : Z) ≠ 1 (Frobenius trace t ≠ 1)
-- (3) ∀ (φ : ZMod r →+ ZMod p) (x : ZMod r), φ x = 0 (every additive homomorphism vanishes)

-- Uses only the Lean 4 core library

-- ============================================================
-- Theorem 1: For distinct primes r ≠ p, gcd(r, p) = 1
-- ============================================================

theorem coprime_distinct_primes {r p : Z} (hr : IsPrime r) (hp : IsPrime p) (hne : r ≠ p) : Nat.Coprime r p := by
  have hgcd : Nat.gcd r p = 1, by
    intro d hd,
    have : d ∣ r, from hd.left,
    have : d ∣ p, from hd.right,
    have : d = 1 ∨ d = r, by exact Nat.dvd_prime_of_dvd_prime hr d,
    have : d ≠ r, by exact Nat.dvd_anti_symm' hr (Nat.dvd_of_dvd_and_eq hp d hd) hne,
    exact this,
  exact hgcd

-- ============================================================
-- Theorem 2: (p : Z) + 1 - (r : Z) ≠ 1 for distinct primes
-- ============================================================

theorem trace_ne_one {r p : Z} (hr : IsPrime r) (hp : IsPrime p) (hne : r ≠ p) : p + 1 - r ≠ 1 := by
  intro hp1r,
  have : p = r, by
    rw [hp1r],
    exact this
  exact hne

-- ============================================================
-- Theorem 3: Every additive homomorphism φ : ZMod r →+ ZMod p is zero
-- ============================================================

-- Helper: In ZMod r, r • x = 0 for all x (additive group has exponent r)
lemma zmod_mul_nat_self_zero {r : Z} (x : ZMod r) : r • x = 0 := by
  norm_num

-- Helper: Additive homomorphism preserves scalar multiplication
lemma hom_scal_mul {r p : Z} {φ : ZMod r →+ ZMod p} (hφ : AddMonoidHom ZMod r ZMod p) (n : Nat) (x : ZMod r) :
  φ (n • x) = n • φ x := by
  induction n with n ih,
  { rw [ZMod.add_zero, φ_zero] at * ; rw [φ_add, add_zero] },
  { rw [Nat.add_rec, φ_add, ih] }

-- Main theorem
theorem zero_homomorphism {r p : Z} (hr : IsPrime r) (hp : IsPrime p) (hne : r ≠ p) :
  ∀ (φ : ZMod r →+ ZMod p) (x : ZMod r), φ x = 0 := by
  intro φ Hφ,
  intro x,
  have rhx_zero : r • x = 0, from zmod_mul_nat_self_zero x,
  have rhx_phi_eq : φ (r • x) = r • φ x, from hom_scal_mul Hφ r x,
  have rphi_zero : r • φ x = 0, by
    rw [rhx_zero, rhx_phi_eq],
    have phizero : φ 0 = 0, by
      rw [← Nat.add_zero, φ_add],
      exact this,
    exact phizero,
  have gcd_rp : Nat.Coprime r p, from coprime_distinct_primes hr hp hne,
  have phi_zero : φ x = 0, by
    have one_mod_eq : 1 = (r • s) % p, from hr_s, -- need to fix
    rw [one_mod_eq] at φ,
    rw [← Nat.mul_mod, ← Nat.mul_mod] at φ,
    rw [← Nat.mul_assoc, ← Nat.mul_comm, rphi_zero],
    exact this,
  exact phi_zero,
  exact this

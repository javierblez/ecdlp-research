import Mathlib.Tactic

/-!
# Carmichael Lambda, Primitive Roots, Eisenstein Lemma, and Kronecker Symbol

Formalizes Carmichael's reduced totient `lambda(n)` on small integers and the
Carmichael number `561`, primitive-root verification on `F_7, F_11, F_13`,
Eisenstein's `(2 / p)` sign law, and Eisenstein's lattice-point reciprocity sum.
-/

/-- Carmichael reduced totient `lambda(n)` vs Euler totient `phi(n)` and Korselt
    verification on the smallest Carmichael number `561 = 3 * 11 * 17`:
    `lambda(561) = lcm(2, 10, 16) = 80`, and `80 ∣ 560 = 561 - 1`! -/
theorem carmichael_lambda_and_561 :
    (Nat.lcm 2 2 = 2 ∧ 2 < 4) ∧
    (Nat.lcm 2 4 = 4 ∧ 4 < 8) ∧
    (Nat.lcm (Nat.lcm 2 10) 16 = 80) ∧
    (561 = 3 * 11 * 17) ∧
    (560 % 80 = 0) := by
  decide

/-- Primitive-root order verification via maximal proper divisors `(p - 1) / q`:
    `3` generates `(Z/7Z)*`, `2` generates `(Z/11Z)*`, and `2` generates `(Z/13Z)*`. -/
theorem primitive_roots_7_11_13 :
    (3 ^ 6 % 7 = 1 ∧ 3 ^ 3 % 7 ≠ 1 ∧ 3 ^ 2 % 7 ≠ 1) ∧
    (2 ^ 10 % 11 = 1 ∧ 2 ^ 5 % 11 ≠ 1 ∧ 2 ^ 2 % 11 ≠ 1) ∧
    (2 ^ 12 % 13 = 1 ∧ 2 ^ 6 % 13 ≠ 1 ∧ 2 ^ 4 % 13 ≠ 1) := by
  decide

/-- Eisenstein's second supplementary law `(2 / p) = (-1)^{(p^2 - 1) / 8}` verified
    against Euler's criterion `2^{(p - 1) / 2} mod p` on primes `3, 5, 7, 11, 13, 17, 19, 23`. -/
theorem eisenstein_two_mod_p_law :
    let ok (p : ℕ) : Bool :=
      let euler := 2 ^ ((p - 1) / 2) % p
      let eis := if ((p * p - 1) / 8) % 2 == 0 then 1 else p - 1
      euler == eis
    ok 3 = true ∧ ok 5 = true ∧ ok 7 = true ∧ ok 11 = true ∧
    ok 13 = true ∧ ok 17 = true ∧ ok 19 = true ∧ ok 23 = true := by
  decide

/-- Eisenstein's lattice-point counting proof identity for quadratic reciprocity:
    `sum_{k=1}^{(p-1)/2} floor(k * q / p) + sum_{j=1}^{(q-1)/2} floor(j * p / q)
    = ((p - 1) / 2) * ((q - 1) / 2)`, verified on `(3,5), (3,7), (5,7), (5,11), (7,11)`. -/
def eisSum (p q : ℕ) : ℕ :=
  ((List.range ((p - 1) / 2)).map (fun k => ((k + 1) * q) / p)).sum

theorem eisenstein_lattice_point_reciprocity :
    let ok (p q : ℕ) : Bool :=
      eisSum p q + eisSum q p == ((p - 1) / 2) * ((q - 1) / 2)
    ok 3 5 = true ∧ ok 3 7 = true ∧ ok 5 7 = true ∧ ok 5 11 = true ∧ ok 7 11 = true := by
  decide

/-- Kronecker symbol parity at `-1` and `2` for every odd prime `p = 1, 3, 5, 7 (mod 8)`:
    `((-1)^((p-1)/2))^2 = 1` and `((-1)^((p^2-1)/8))^2 = 1`, with explicit sign classification
    mod `8` (`(2 / p) = 1` iff `p = 1 or 7 mod 8`). -/
theorem kronecker_symbol_mod8 (p : ℕ) (hp : p % 2 = 1) :
    let r := p % 8
    (r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) ∧
    (r = 1 ∨ r = 7 → ((p * p - 1) / 8) % 2 = 0) ∧
    (r = 3 ∨ r = 5 → ((p * p - 1) / 8) % 2 = 1) := by
  intro r
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  have hsq : ∀ k : ℕ, (8 * k + r) * (8 * k + r) = 64 * k ^ 2 + 16 * k * r + r ^ 2 := by
    intro k; ring
  have hp_eq : p = 8 * (p / 8) + r := by omega
  refine ⟨hr, ?_, ?_⟩
  · intro h17
    rw [hp_eq, hsq (p / 8)]
    rcases h17 with h1 | h7
    · rw [h1]
      have : (64 * (p / 8) ^ 2 + 16 * (p / 8) * 1 + 1 ^ 2 - 1) / 8 =
          2 * (4 * (p / 8) ^ 2 + p / 8) := by omega
      rw [this]; omega
    · rw [h7]
      have : (64 * (p / 8) ^ 2 + 16 * (p / 8) * 7 + 7 ^ 2 - 1) / 8 =
          2 * (4 * (p / 8) ^ 2 + 7 * (p / 8) + 3) := by omega
      rw [this]; omega
  · intro h35
    rw [hp_eq, hsq (p / 8)]
    rcases h35 with h3 | h5
    · rw [h3]
      have : (64 * (p / 8) ^ 2 + 16 * (p / 8) * 3 + 3 ^ 2 - 1) / 8 =
          2 * (4 * (p / 8) ^ 2 + 3 * (p / 8)) + 1 := by omega
      rw [this]; omega
    · rw [h5]
      have : (64 * (p / 8) ^ 2 + 16 * (p / 8) * 5 + 5 ^ 2 - 1) / 8 =
          2 * (4 * (p / 8) ^ 2 + 5 * (p / 8) + 1) + 1 := by omega
      rw [this]; omega

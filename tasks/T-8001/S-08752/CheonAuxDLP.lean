import Mathlib

/-!
# T-8001 companion: Cheon exponent split and Ω(r^{1/4}) complexity floor

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the arithmetic core of
Cheon's auxiliary-input DLP attack complexity:

1. `cheon_exponent_split`: if `r - 1 = d * q` and `k < r - 1`, then
   `k = k0 + j * q` with `k0 < q` and `j < d` (exponent split into the
   order-`q` subgroup and the `d`-element lift).
2. `cheon_index_unique`: the `(k0, j)` representation with `k0 < q` is unique.
3. `cheon_quarter_root_floor`: if `q ≤ S1^2` and `d ≤ S2^2` and `r - 1 = d*q`,
   then `r - 1 ≤ (S1 * S2)^2`; hence a balanced two-stage BSGS split has
   product of search bounds at least `r - 1`, giving the `Ω(r^{1/4})` per-stage
   floor when `d ≈ q`.
4. `cheon_d1_collapse`: when `d = 1` and `r - 1 = 1 * q`, `q ≤ S1^2` forces
   `r - 1 ≤ S1^2` (no speedup over generic `O(√r)` ECDLP).
-/

namespace CheonAuxDLP

/-- **Cheon exponent split**: for `r - 1 = d * q` and `k < r - 1`, there
exist `k0 < q` and `j < d` with `k = k0 + j * q`. -/
theorem cheon_exponent_split (d q k : ℕ) (hq : 0 < q)
    (hk : k < d * q) :
    ∃ k0 j : ℕ, k0 < q ∧ j < d ∧ k = k0 + j * q := by
  refine ⟨k % q, k / q, Nat.mod_lt k hq, ?_, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hk)
  · have hdm := Nat.div_add_mod k q
    rw [Nat.add_comm, Nat.mul_comm] at hdm
    exact hdm.symm

/-- **Uniqueness of the Cheon index split**: if `k = k0 + j * q = k0' + j' * q`
with `k0 < q` and `k0' < q` and `q > 0`, then `k0 = k0'` and `j = j'`. -/
theorem cheon_index_unique (q k0 k0' j j' : ℕ) (hq : 0 < q)
    (h0 : k0 < q) (h0' : k0' < q)
    (h : k0 + j * q = k0' + j' * q) :
    k0 = k0' ∧ j = j' := by
  have hm0 : k0 = (k0 + j * q) % q := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
  have hm0' : k0' = (k0' + j' * q) % q := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0']
  have hk : k0 = k0' := by
    calc
      k0 = (k0 + j * q) % q := hm0
      _ = (k0' + j' * q) % q := by rw [h]
      _ = k0' := hm0'.symm
  refine ⟨hk, ?_⟩
  have hmul : j * q = j' * q := by
    rw [hk] at h
    exact Nat.add_left_cancel h
  exact Nat.mul_right_cancel hq hmul

/-- **Cheon Ω(r^{1/4}) complexity floor**: with `r - 1 = d * q`, if the two
BSGS stages satisfy `q ≤ S1^2` and `d ≤ S2^2`, then
`r - 1 ≤ (S1 * S2)^2`. -/
theorem cheon_quarter_root_floor (r d q S1 S2 : ℕ)
    (hN : r - 1 = d * q) (hq : q ≤ S1 ^ 2) (hd : d ≤ S2 ^ 2) :
    r - 1 ≤ (S1 * S2) ^ 2 := by
  rw [hN, mul_pow]
  have hprod : d * q ≤ S2 ^ 2 * S1 ^ 2 := Nat.mul_le_mul hd hq
  simpa [Nat.mul_comm] using hprod

/-- Balanced corollary: if both stage search bounds are bounded by `S` and
`d * q = r - 1`, then `r - 1 ≤ S^4`; so `S ≥ (r - 1)^{1/4}`. -/
theorem cheon_balanced_quarter_floor (r d q S : ℕ)
    (hN : r - 1 = d * q) (hq : q ≤ S ^ 2) (hd : d ≤ S ^ 2) :
    r - 1 ≤ S ^ 4 := by
  have h := cheon_quarter_root_floor r d q S S hN hq hd
  simpa [pow_succ, pow_two, mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- **`d = 1` standard-ECDLP collapse**: when `r - 1 = 1 * q`, the phase-1
search bound satisfies `q ≤ S1^2 -> r - 1 ≤ S1^2`, i.e. no speedup over the
generic `O(√r)` BSGS bound. -/
theorem cheon_d1_collapse (r q S1 : ℕ)
    (h : r - 1 = 1 * q) (hq : q ≤ S1 ^ 2) :
    r - 1 ≤ S1 ^ 2 := by
  simpa [h] using hq

end CheonAuxDLP

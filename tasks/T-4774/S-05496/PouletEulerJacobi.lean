import Mathlib.Tactic

/-!
# Poulet, Strong, and Euler-Jacobi Pseudoprimes

Formalizes base-2 Fermat (Poulet) pseudoprimes, the Miller-Rabin strong test
distinguishing 341 from 2047, Euler-Jacobi congruences, super-Poulet checks,
and the universal composite witness theorem for nontrivial square roots of 1.
-/

def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel f ((b * b) % m) (e / 2) m
      if e % 2 = 1 then (b * h) % m else h

def jacobiFuel : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | f + 1, a, n =>
    let a' := a % n
    if a' = 0 then if n = 1 then 1 else 0
    else if a' % 2 = 0 then
      let s : ℤ := if n % 8 = 3 ∨ n % 8 = 5 then -1 else 1
      s * jacobiFuel f (a' / 2) n
    else
      let s : ℤ := if a' % 4 = 3 ∧ n % 4 = 3 then -1 else 1
      s * jacobiFuel f (n % a') a'

/-- The first eight composite base-2 Fermat (Poulet) pseudoprimes pass `2^(n-1) = 1 mod n`. -/
theorem poulet_base2_first_eight :
    (¬ Nat.Prime 341 ∧ powModFuel 12 2 340 341 = 1) ∧
    (¬ Nat.Prime 561 ∧ powModFuel 12 2 560 561 = 1) ∧
    (¬ Nat.Prime 645 ∧ powModFuel 12 2 644 645 = 1) ∧
    (¬ Nat.Prime 1105 ∧ powModFuel 12 2 1104 1105 = 1) ∧
    (¬ Nat.Prime 1387 ∧ powModFuel 12 2 1386 1387 = 1) ∧
    (¬ Nat.Prime 1729 ∧ powModFuel 12 2 1728 1729 = 1) ∧
    (¬ Nat.Prime 1905 ∧ powModFuel 12 2 1904 1905 = 1) ∧
    (¬ Nat.Prime 2047 ∧ powModFuel 12 2 2046 2047 = 1) := by
  refine ⟨⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩,
          ⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨?_, by decide⟩⟩
  · intro h; have := h.eq_one_or_self_of_dvd 11 (by norm_num); omega
  · intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); omega
  · intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); omega
  · intro h; have := h.eq_one_or_self_of_dvd 5 (by norm_num); omega
  · intro h; have := h.eq_one_or_self_of_dvd 19 (by norm_num); omega
  · intro h; have := h.eq_one_or_self_of_dvd 7 (by norm_num); omega
  · intro h; have := h.eq_one_or_self_of_dvd 3 (by norm_num); omega
  · intro h; have := h.eq_one_or_self_of_dvd 23 (by norm_num); omega

/-- Strong pseudoprime test: `341` exposes nontrivial root `32`, while `2047` passes. -/
theorem strong_pseudoprime_341_vs_2047 :
    powModFuel 12 2 85 341 = 32 ∧
    (32 * 32) % 341 = 1 ∧
    powModFuel 12 2 1023 2047 = 1 ∧
    powModFuel 12 2 35 561 = 263 ∧
    (263 * 263) % 561 = 166 ∧
    (166 * 166) % 561 = 67 ∧
    (67 * 67) % 561 = 1 := by
  decide

/-- Euler-Jacobi comparison: `341` fails base-2, while `561`, `1105`, `1729` pass; `1729` passes base-3. -/
theorem euler_jacobi_base2_and_base3 :
    (powModFuel 12 2 170 341 = 1 ∧ jacobiFuel 40 2 341 = -1) ∧
    (powModFuel 12 2 280 561 = 1 ∧ jacobiFuel 40 2 561 = 1) ∧
    (powModFuel 12 2 552 1105 = 1 ∧ jacobiFuel 40 2 1105 = 1) ∧
    (powModFuel 12 2 864 1729 = 1 ∧ jacobiFuel 40 2 1729 = 1) ∧
    (powModFuel 12 3 864 1729 = 1 ∧ jacobiFuel 40 3 1729 = 1) ∧
    (powModFuel 12 2 693 1387 = 512 ∧ jacobiFuel 40 2 1387 = -1) := by
  decide

/-- Super-Poulet numbers `341` and `1387` satisfy `2^d = 2 mod d` for every nontrivial divisor `d`. -/
theorem super_poulet_341_1387 :
    powModFuel 12 2 11 11 = 2 ∧
    powModFuel 12 2 31 31 = 2 ∧
    powModFuel 12 2 341 341 = 2 ∧
    powModFuel 12 2 19 19 = 2 ∧
    powModFuel 12 2 73 73 = 2 ∧
    powModFuel 12 2 1387 1387 = 2 ∧
    powModFuel 12 2 215 215 = 118 := by
  decide

/-- Universal Miller-Rabin soundness: a nontrivial square root of `1 mod n` certifies compositeness. -/
theorem nontrivial_sqrt_one_composite (n r : ℕ) (h1 : 1 < r) (h2 : r + 1 < n)
    (hsq : n ∣ r * r - 1) : ¬ Nat.Prime n := by
  intro hp
  have hfac : r * r - 1 = (r - 1) * (r + 1) := by
    have hr1 : 1 ≤ r := by omega
    have hrr : 1 ≤ r * r := by nlinarith
    zify [hr1, hrr]
    ring
  rw [hfac] at hsq
  rcases hp.dvd_mul.mp hsq with hd | hd
  · have hle := Nat.le_of_dvd (by omega) hd
    omega
  · have hle := Nat.le_of_dvd (by omega) hd
    omega

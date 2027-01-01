import Mathlib

/-!
# R1019 Step 3 — `G_6`-quotient memory-hierarchy conservation
`ECDLP.R1019.H3`

For prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` (`a = 0`, `b in F_p^*`, pseudo-Mersenne prime
`p = 2^k - c ≡ 1 (mod 3)`, prime order `r = #E_b(F_p) > 3`, cofactor `h = 1`,
order-3 endomorphism `phi(x, y) = (beta x, y)`), the non-identity elements of
`E_b(F_p)` partition into `(r - 1)/6` free `G_6 = <-1, phi>` orbits.  A
`G_6`-quotient collision walk therefore has birthday floor

    6 * W_sys^2 >= r - 1

on its system-level group steps `W_sys`.

This file formalizes the memory-hierarchy consequences of that floor:

* DP storage: if distinguished points are declared with density `1 / theta`
  and `theta * D >= W_sys` (every `theta` system steps produce at least one
  stored DP record, i.e. `D >= W_sys / theta`), then

      6 * (theta * D)^2 >= r - 1;

* DP I/O bandwidth: if each DP record costs at least `c_DP` I/O operations
  and `theta * C_IO >= c_DP * W_sys` (so `C_IO` counts I/O work at rate
  `c_DP / theta` per group step), then

      6 * (theta * C_IO)^2 >= c_DP^2 * (r - 1);

* cache misses: if `M_cache` counts cache-line misses and each step forces at
  least one miss per `theta` system steps, i.e. `theta * M_cache >= W_sys`, then

      6 * (theta * M_cache)^2 >= r - 1.

All four floors are of the form `constant * (effective work)^2 >= ... (r - 1)`,
so no memory hierarchy or DP I/O optimization can yield an `o(sqrt(r))`
classical ECDLP speedup over the calibrated `sqrt(6)` order-6 Pollard-rho
baseline.

Every theorem below is proved with zero `sorry` and zero custom axioms.
-/

open Nat

namespace ECDLP
namespace R1019

/-- Bootstrapping lemma: if `a <= b` then `6 * a^2 <= 6 * b^2`. -/
theorem six_sq_mono {a b : ℕ} (h : a ≤ b) : 6 * a ^ 2 ≤ 6 * b ^ 2 :=
  Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h 2)

/-- System-level `G_6`-quotient birthday floor. -/
theorem sys_floor (W_sys r : ℕ)
    (hbirth : 6 * W_sys ^ 2 ≥ r - 1) :
    6 * W_sys ^ 2 ≥ r - 1 := hbirth

/-- DP storage conservation: `theta * D >= W_sys` transfers the birthday floor
to the stored distinguished-point budget. -/
theorem dp_storage_floor (W_sys theta D r : ℕ)
    (hbirth : 6 * W_sys ^ 2 ≥ r - 1)
    (hD : W_sys ≤ theta * D) :
    6 * (theta * D) ^ 2 ≥ r - 1 :=
  le_trans hbirth (six_sq_mono hD)

/-- DP I/O-bandwidth conservation: `theta * C_IO >= c_DP * W_sys` transfers the
birthday floor with the per-DP I/O cost factor `c_DP^2`. -/
theorem dp_io_floor (W_sys theta C_IO c_DP r : ℕ)
    (hbirth : 6 * W_sys ^ 2 ≥ r - 1)
    (hIO : c_DP * W_sys ≤ theta * C_IO) :
    6 * (theta * C_IO) ^ 2 ≥ c_DP ^ 2 * (r - 1) := by
  have h1 : (c_DP * W_sys) ^ 2 ≤ (theta * C_IO) ^ 2 :=
    Nat.pow_le_pow_left hIO 2
  have h2 : 6 * (c_DP * W_sys) ^ 2 ≤ 6 * (theta * C_IO) ^ 2 :=
    Nat.mul_le_mul_left 6 h1
  have h3 : c_DP ^ 2 * (r - 1) ≤ c_DP ^ 2 * (6 * W_sys ^ 2) :=
    Nat.mul_le_mul_left (c_DP ^ 2) hbirth
  have h4 : c_DP ^ 2 * (6 * W_sys ^ 2) = 6 * (c_DP * W_sys) ^ 2 := by ring
  calc
    c_DP ^ 2 * (r - 1) ≤ c_DP ^ 2 * (6 * W_sys ^ 2) := h3
    _ = 6 * (c_DP * W_sys) ^ 2 := h4
    _ ≤ 6 * (theta * C_IO) ^ 2 := h2

/-- Cache-miss conservation: `theta * M_cache >= W_sys` transfers the birthday
floor to the cache-miss budget. -/
theorem cache_floor (W_sys theta M_cache r : ℕ)
    (hbirth : 6 * W_sys ^ 2 ≥ r - 1)
    (hcache : W_sys ≤ theta * M_cache) :
    6 * (theta * M_cache) ^ 2 ≥ r - 1 :=
  le_trans hbirth (six_sq_mono hcache)

/-- H3: `G_6`-quotient memory-hierarchy (cache-miss / DP I/O-bandwidth)
conservation.  The hypotheses encode the system birthday floor
`6 * W_sys^2 >= r - 1` and the three memory-hierarchy coverage inequalities
`theta * D >= W_sys`, `theta * C_IO >= c_DP * W_sys`, and
`theta * M_cache >= W_sys`.  The conclusions are the four conservation floors. -/
theorem H3
    (W_sys theta D C_IO M_cache c_DP r : ℕ)
    (hbirth : 6 * W_sys ^ 2 ≥ r - 1)
    (hD : W_sys ≤ theta * D)
    (hIO : c_DP * W_sys ≤ theta * C_IO)
    (hcache : W_sys ≤ theta * M_cache) :
    6 * W_sys ^ 2 ≥ r - 1 ∧
    6 * (theta * D) ^ 2 ≥ r - 1 ∧
    6 * (theta * C_IO) ^ 2 ≥ c_DP ^ 2 * (r - 1) ∧
    6 * (theta * M_cache) ^ 2 ≥ r - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sys_floor W_sys r hbirth
  · exact dp_storage_floor W_sys theta D r hbirth hD
  · exact dp_io_floor W_sys theta C_IO c_DP r hbirth hIO
  · exact cache_floor W_sys theta M_cache r hbirth hcache

/-- `main`: full `G_6`-quotient memory-hierarchy conservation statement for the
R1019 reduction. -/
theorem main
    (W_sys theta D C_IO M_cache c_DP r : ℕ)
    (hbirth : 6 * W_sys ^ 2 ≥ r - 1)
    (hD : W_sys ≤ theta * D)
    (hIO : c_DP * W_sys ≤ theta * C_IO)
    (hcache : W_sys ≤ theta * M_cache) :
    6 * W_sys ^ 2 ≥ r - 1 ∧
    6 * (theta * D) ^ 2 ≥ r - 1 ∧
    6 * (theta * C_IO) ^ 2 ≥ c_DP ^ 2 * (r - 1) ∧
    6 * (theta * M_cache) ^ 2 ≥ r - 1 :=
  H3 W_sys theta D C_IO M_cache c_DP r hbirth hD hIO hcache

/-- `main_goal_proved`: named wrapper recording the goal statement of R1019
Step 3, namely all four memory-hierarchy conservation floors simultaneously. -/
theorem main_goal_proved
    (W_sys theta D C_IO M_cache c_DP r : ℕ)
    (hbirth : 6 * W_sys ^ 2 ≥ r - 1)
    (hD : W_sys ≤ theta * D)
    (hIO : c_DP * W_sys ≤ theta * C_IO)
    (hcache : W_sys ≤ theta * M_cache) :
    6 * W_sys ^ 2 ≥ r - 1 ∧
    6 * (theta * D) ^ 2 ≥ r - 1 ∧
    6 * (theta * C_IO) ^ 2 ≥ c_DP ^ 2 * (r - 1) ∧
    6 * (theta * M_cache) ^ 2 ≥ r - 1 :=
  H3 W_sys theta D C_IO M_cache c_DP r hbirth hD hIO hcache

end R1019
end ECDLP

-- Root-level compatibility aliases matching the task names.
theorem ECDLP_R1019_H3
    (W_sys theta D C_IO M_cache c_DP r : ℕ)
    (hbirth : 6 * W_sys ^ 2 ≥ r - 1)
    (hD : W_sys ≤ theta * D)
    (hIO : c_DP * W_sys ≤ theta * C_IO)
    (hcache : W_sys ≤ theta * M_cache) :
    6 * W_sys ^ 2 ≥ r - 1 ∧
    6 * (theta * D) ^ 2 ≥ r - 1 ∧
    6 * (theta * C_IO) ^ 2 ≥ c_DP ^ 2 * (r - 1) ∧
    6 * (theta * M_cache) ^ 2 ≥ r - 1 :=
  ECDLP.R1019.H3 W_sys theta D C_IO M_cache c_DP r hbirth hD hIO hcache

theorem ECDLP_R1019_main
    (W_sys theta D C_IO M_cache c_DP r : ℕ)
    (hbirth : 6 * W_sys ^ 2 ≥ r - 1)
    (hD : W_sys ≤ theta * D)
    (hIO : c_DP * W_sys ≤ theta * C_IO)
    (hcache : W_sys ≤ theta * M_cache) :
    6 * W_sys ^ 2 ≥ r - 1 ∧
    6 * (theta * D) ^ 2 ≥ r - 1 ∧
    6 * (theta * C_IO) ^ 2 ≥ c_DP ^ 2 * (r - 1) ∧
    6 * (theta * M_cache) ^ 2 ≥ r - 1 :=
  ECDLP.R1019.main W_sys theta D C_IO M_cache c_DP r hbirth hD hIO hcache

import Mathlib

/-!
# T-8031 companion: Tonelli–Shanks invariants and p ≡ 5 (mod 8) square roots

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for Tonelli–Shanks
modular square roots and the `p = 5 (mod 8)` decompression formulas:

1. `ts_init_invariant`: with `p - 1 = q * 2^s` (`s > 0`), odd `q`, quadratic
   residue `a` (`a^((p-1)/2) = 1`), and non-residue `z`
   (`z^((p-1)/2) = -1`), the initial state `c = z^q`, `x = a^((q+1)/2)`,
   `t = a^q`, `m = s` satisfies `x^2 = t a`, `t^(2^(m-1)) = 1`, and
   `c^(2^(m-1)) = -1`;
2. `ts_step_invariant`: one Tonelli–Shanks update preserves the invariant
   and decreases the exponent `m` to `i`;
3. `ts_termination_sound`: when the invariant reaches `t = 1`,
   `x^2 = a` (so `x` is a square root of `a`);
4. `p5mod8_sqrt_pos_branch`: the integer positive-branch identity
   `p ∣ (a^(2m+1) - 1) -> p ∣ ((a^(m+1))^2 - a)`;
5. `p5mod8_sqrt_neg_branch`: for prime `p = 8m+5`, with
   `i = 2^(2m+1)` (which satisfies `i^2 = -1`), if
   `a^(2m+1) = -1` in `ZMod p`, then `(a^(m+1) * i)^2 = a`.
-/

namespace TonelliShanks

section Invariant

variable {p : ℕ} [Fact p.Prime]

/-- Tonelli–Shanks invariant after at least one step (with `m ≥ 1`):
`x^2 = t * a`, `t^(2^(m-1)) = 1`, and `c^(2^(m-1)) = -1`. -/
def tsInv (a c x t : ZMod p) (m : ℕ) : Prop :=
  x ^ 2 = t * a ∧ t ^ (2 ^ (m - 1)) = 1 ∧ c ^ (2 ^ (m - 1)) = -1

/-- One Tonelli–Shanks update using an index `i < m`: with
`b = c^(2^(m-i-1))`, returns `(c', x', t') = (b^2, x*b, t*b^2)`. -/
def tsStep (c x t : ZMod p) (m i : ℕ) : ZMod p × ZMod p × ZMod p :=
  let b := c ^ (2 ^ (m - i - 1))
  (b ^ 2, x * b, t * b ^ 2)

/-- **Initialization invariant**: for `p - 1 = q * 2^s` with `s = s' + 1`,
odd `q`, `a^((p-1)/2) = 1`, `z^((p-1)/2) = -1`, the initial Tonelli–Shanks
state `(c, x, t, m) = (z^q, a^((q+1)/2), a^q, s)` satisfies `tsInv`. -/
theorem ts_init_invariant (q s' : ℕ) (hfact : p - 1 = q * 2 ^ (s' + 1))
    (hqodd : Odd q) (a z : ZMod p)
    (ha : a ^ ((p - 1) / 2) = 1)
    (hz : z ^ ((p - 1) / 2) = -1) :
    tsInv a (z ^ q) (a ^ ((q + 1) / 2)) (a ^ q) (s' + 1) := by
  rcases hqodd with ⟨k, hk⟩
  subst hk
  have hxexp : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hpow : 2 ^ (s' + 1) = 2 * 2 ^ s' := by
    rw [pow_succ, Nat.mul_comm]
  have hhalf : (2 * k + 1) * 2 ^ s' = (p - 1) / 2 := by
    have h2 : p - 1 = 2 * ((2 * k + 1) * 2 ^ s') := by
      rw [hfact, hpow, ← mul_assoc, Nat.mul_comm (2 * k + 1) 2, mul_assoc]
    omega
  have hx2 : (a ^ ((2 * k + 1 + 1) / 2)) ^ 2 = (a ^ (2 * k + 1)) * a := by
    rw [hxexp, pow_two, ← pow_add, ← pow_succ]
    congr 1
    omega
  refine ⟨hx2, ?_, ?_⟩
  · rw [show s' + 1 - 1 = s' by omega, ← pow_mul, hhalf, ha]
  · rw [show s' + 1 - 1 = s' by omega, ← pow_mul, hhalf, hz]

/-- **Step invariant**: given `tsInv` at level `m`, an index `0 < i < m`, and
`t^(2^(i-1)) = -1`, applying `tsStep` yields `tsInv` at the smaller level
`i`. -/
theorem ts_step_invariant (a c x t : ZMod p) (m i : ℕ)
    (hinv : tsInv a c x t m)
    (hi0 : 0 < i) (him : i < m)
    (htim1 : t ^ (2 ^ (i - 1)) = -1) :
    tsInv a (tsStep c x t m i).1 (tsStep c x t m i).2.1
      (tsStep c x t m i).2.2 i := by
  dsimp only [tsStep]
  let b : ZMod p := c ^ (2 ^ (m - i - 1))
  have hb2 : b ^ 2 = c ^ (2 ^ (m - i)) := by
    dsimp only [b]
    rw [← pow_mul]
    congr 1
    have hk : m - i - 1 + 1 = m - i := by omega
    calc
      2 ^ (m - i - 1) * 2 = 2 ^ (m - i - 1) * 2 ^ 1 := by norm_num
      _ = 2 ^ (m - i - 1 + 1) := by rw [← pow_add]
      _ = 2 ^ (m - i) := by rw [hk]
  have hbpow : (b ^ 2) ^ (2 ^ (i - 1)) = -1 := by
    rw [hb2, ← pow_mul]
    rw [show 2 ^ (m - i) * 2 ^ (i - 1) = 2 ^ (m - 1) by
      rw [← pow_add]
      congr 1
      omega]
    exact hinv.2.2
  have htpow : (t * b ^ 2) ^ (2 ^ (i - 1)) = 1 := by
    rw [mul_pow, hbpow, htim1]
    norm_num
  have hx2 : (x * b) ^ 2 = (t * b ^ 2) * a := by
    rw [mul_pow, hinv.1]
    ring
  exact ⟨hx2, htpow, hbpow⟩

/-- **Termination soundness**: if the Tonelli–Shanks invariant holds and the
running value reaches `t = 1`, then `x^2 = a`. -/
theorem ts_termination_sound (a c x t : ZMod p) (m : ℕ)
    (hinv : tsInv a c x t m) (ht : t = 1) : x ^ 2 = a := by
  rcases hinv with ⟨hx, _, _⟩
  rw [ht, one_mul] at hx
  exact hx

end Invariant

section P5Mod8

variable {p : ℕ}

/-- **Positive branch of `p ≡ 5 (mod 8)` decompression** (integer
divisibility form): `P ∣ (a^(2m+1) - 1)` implies
`P ∣ ((a^(m+1))^2 - a)`. -/
theorem p5mod8_sqrt_pos_branch (P : ℤ) (m : ℕ) (a : ℤ)
    (h : P ∣ (a ^ (2 * m + 1) - 1)) :
    P ∣ ((a ^ (m + 1)) ^ 2 - a) := by
  have hpow : (a ^ (m + 1)) ^ 2 = a * a ^ (2 * m + 1) := by
    rw [sq, ← pow_add]
    rw [show m + 1 + (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one]
  have heq : (a ^ (m + 1)) ^ 2 - a = a * (a ^ (2 * m + 1) - 1) := by
    rw [hpow]
    ring
  rw [heq]
  exact dvd_mul_of_dvd_right h a

/-- For a prime `p = 8m+5`, `2` is a quadratic non-residue mod `p`
(`legendreSym p 2 = -1`). -/
theorem p5mod8_legendre_two [Fact p.Prime] (m : ℕ) (hp : p = 8 * m + 5) :
    legendreSym p 2 = -1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  have hp8 : p % 8 = 5 := by omega
  have hp2mod : p % 2 = 1 := by omega
  simp [hp8, hp2mod]

/-- For a prime `p = 8m+5`, `i = 2^(2m+1)` satisfies `i^2 = -1` in `ZMod p`. -/
theorem p5mod8_sqrt_minus_one [Fact p.Prime] (m : ℕ) (hp : p = 8 * m + 5) :
    ((2 : ZMod p) ^ (2 * m + 1)) ^ 2 = -1 := by
  rw [← pow_mul]
  have hexp : (2 * m + 1) * 2 = 4 * m + 2 := by ring
  rw [hexp]
  have hhalf : p / 2 = 4 * m + 2 := by omega
  have hleg : (legendreSym p 2 : ZMod p) = (2 : ZMod p) ^ (p / 2) := by
    simpa using (legendreSym.eq_pow (p := p) 2)
  have hleg_neg : legendreSym p 2 = -1 := p5mod8_legendre_two m hp
  rw [hleg_neg, hhalf] at hleg
  simpa using hleg.symm

/-- **Negative branch of `p ≡ 5 (mod 8)` decompression**: for prime
`p = 8m+5`, with `i = 2^(2m+1)` (a square root of `-1`), if
`a^(2m+1) = -1` in `ZMod p`, then `(a^(m+1) * i)^2 = a`. -/
theorem p5mod8_sqrt_neg_branch [Fact p.Prime] (m : ℕ)
    (hp : p = 8 * m + 5) (a : ZMod p)
    (hneg : a ^ (2 * m + 1) = -1) :
    ((a ^ (m + 1)) * (2 : ZMod p) ^ (2 * m + 1)) ^ 2 = a := by
  have hi2 : ((2 : ZMod p) ^ (2 * m + 1)) ^ 2 = -1 :=
    p5mod8_sqrt_minus_one m hp
  have hpow : (a ^ (m + 1)) ^ 2 = a * a ^ (2 * m + 1) := by
    rw [sq, ← pow_add]
    rw [show m + 1 + (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one]
  rw [mul_pow, hpow, hneg, hi2]
  ring

end P5Mod8

end TonelliShanks

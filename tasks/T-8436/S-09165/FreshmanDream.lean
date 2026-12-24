import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Proposal companion: freshman's dream, Frobenius powers, and prime binomial divisibility

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in `ZMod p` for prime `p`.
-/

namespace ECDLP.FreshmanDream

/-- Freshman's dream in `ZMod p` for prime `p`: `(x+y)^p = x^p + y^p`. -/
theorem freshman_dream {p : ℕ} [hp : Fact p.Prime] (x y : ZMod p) :
    (x + y) ^ p = x ^ p + y ^ p := by
  exact add_pow_char x y p

/-- Iterated Frobenius identity: `(x+y)^(p^n) = x^(p^n) + y^(p^n)`. -/
theorem freshman_dream_iter {p : ℕ} [hp : Fact p.Prime]
    (x y : ZMod p) (n : ℕ) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  exact add_pow_char_pow x y p n

/-- Frobenius is additive on finite sums in `ZMod p`. -/
theorem sum_frobenius {p : ℕ} [hp : Fact p.Prime]
    {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    (s.sum f) ^ p = s.sum (fun i => (f i) ^ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, freshman_dream, ih]

/-- Prime divisibility of interior binomial coefficients:
`p ∣ Nat.choose p k` for `0 < k < p`. -/
theorem prime_dvd_choose {p k : ℕ} (hp : Nat.Prime p)
    (hk0 : k ≠ 0) (hkp : k < p) :
    p ∣ Nat.choose p k :=
  Nat.Prime.dvd_choose_self hp hk0 hkp

end ECDLP.FreshmanDream

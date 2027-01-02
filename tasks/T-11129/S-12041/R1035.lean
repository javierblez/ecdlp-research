import Mathlib.Tactic

namespace ECDLP
namespace R1035

/-!
# R1035 Step 1: Odd-order halving and `phi`-equivariance (`ECDLP.R1035.H1`)

Target family: prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, `b ≠ 0`, odd prime order `r = 2h + 1 ≥ 5`,
cofactor `h = 1`, order-3 endomorphism `phi(x,y) = (beta x, y)` with
`beta^2 + beta + 1 = 0 mod p` and `phi(P) = [lambda]P` with
`lambda^2 + lambda + 1 = 0 mod r`.

Since `r` is odd, `h + 1 = (r + 1)/2` satisfies `2(h+1) ≡ 1 (mod r)`.
Consequently scalar halving `n ↦ (n - b_0)(h+1)` satisfies
`2((n - b_0)(h+1)) + b_0 ≡ n (mod r)` for `b_0 ≤ n`, and the eigenvalue
`lambda` commutes with this halving: `(lambda(h+1))(2n) ≡ lambda n (mod r)`.
-/

/-- `ECDLP.R1035.H1`: exact odd-order halving and `phi`-equivariance. -/
theorem H1 (r h n b0 lam : Nat)
    (hr : 5 <= r)
    (hval : 2 * h + 1 = r)
    (hb : b0 <= n) :
    (2 * (h + 1)) % r = 1 ∧
      (2 * ((n - b0) * (h + 1)) + b0) % r = n % r ∧
      ((lam * (h + 1)) * (2 * n)) % r = (lam * n) % r := by
  have hr_gt_one : 1 < r := by omega
  have h2eq : 2 * (h + 1) = r + 1 := by omega
  have h2mod : (2 * (h + 1)) % r = 1 := by
    rw [h2eq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hr_gt_one
  have h2m : 2 * (h + 1) ≡ 1 [MOD r] := by
    unfold Nat.ModEq
    rw [h2mod, Nat.mod_eq_of_lt hr_gt_one]
  have hsecond : (2 * ((n - b0) * (h + 1)) + b0) % r = n % r := by
    have hring : 2 * ((n - b0) * (h + 1)) + b0 =
        (n - b0) * (2 * (h + 1)) + b0 := by ring
    rw [hring]
    have hmul : (n - b0) * (2 * (h + 1)) ≡ (n - b0) * 1 [MOD r] :=
      Nat.ModEq.mul_left (n - b0) h2m
    have hadd : (n - b0) * (2 * (h + 1)) + b0 ≡ (n - b0) * 1 + b0 [MOD r] :=
      Nat.ModEq.add hmul (Nat.ModEq.refl (n := r) b0)
    have hsub : (n - b0) * 1 + b0 = n := by
      rw [mul_one]; exact Nat.sub_add_cancel hb
    rw [hsub] at hadd
    simpa [Nat.ModEq] using hadd
  have hthird : ((lam * (h + 1)) * (2 * n)) % r = (lam * n) % r := by
    have hring : (lam * (h + 1)) * (2 * n) = (lam * n) * (2 * (h + 1)) := by
      ring
    rw [hring]
    have hm : (lam * n) * (2 * (h + 1)) ≡ (lam * n) * 1 [MOD r] :=
      Nat.ModEq.mul_left (lam * n) h2m
    simp only [mul_one] at hm
    simpa [Nat.ModEq] using hm
  exact ⟨h2mod, hsecond, hthird⟩

/-- `main` alias for `ECDLP.R1035.H1`. -/
theorem main (r h n b0 lam : Nat)
    (hr : 5 <= r)
    (hval : 2 * h + 1 = r)
    (hb : b0 <= n) :
    (2 * (h + 1)) % r = 1 ∧
      (2 * ((n - b0) * (h + 1)) + b0) % r = n % r ∧
      ((lam * (h + 1)) * (2 * n)) % r = (lam * n) % r :=
  H1 r h n b0 lam hr hval hb

end R1035
end ECDLP

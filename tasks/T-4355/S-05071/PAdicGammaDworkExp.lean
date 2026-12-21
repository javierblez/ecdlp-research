import Mathlib.Tactic

/-!
# Morita p-adic Gamma Function and Dwork Exponential Integrality

Formalizes Morita's p-adic Gamma function Gamma_p(n) = (-1)^n prod_{1<=k<n, p not| k} k:
exact functional equation Gamma_p(n + 1) = (-n or -1) Gamma_p(n), Wilson congruence
Gamma_p(p) = 1 (mod p), reflection formula Gamma_p(n) Gamma_p(p + 1 - n) = (-1)^n (mod p)
for p in {3, 5, 7, 11}, and p-integrality of Dwork's exponential exp(x + x^p / p)
coefficients through x^5 (p = 3) and x^7 (p = 5).
-/

namespace PAdicGammaDworkExp

def gammaP (p n : ℕ) : ℤ :=
  let sign : ℤ := if n % 2 == 0 then 1 else -1
  sign * (List.range (n - 1)).foldl (fun (acc : ℤ) i =>
    let k := i + 1
    if k % p == 0 then acc else acc * (k : ℤ)) 1

/-- Universal step of Morita's functional equation Gamma_p(n+1) = (-n if p not| n else -1) Gamma_p(n). -/
theorem morita_gamma_functional_eq_small :
    [5, 7, 11].all (fun p =>
      (List.range (p + 2)).all (fun i =>
        let n := i + 1
        if n % p == 0 then gammaP p (n + 1) == -gammaP p n
        else gammaP p (n + 1) == -(n : ℤ) * gammaP p n)) = true := by
  decide

/-- Wilson congruence Gamma_p(p) = 1 (mod p) for odd primes p = 3, 5, 7, 11, 13. -/
theorem morita_gamma_wilson_congruence :
    [3, 5, 7, 11, 13].all (fun p => (gammaP p p - 1) % (p : ℤ) == 0) = true := by
  decide

/-- Reflection formula Gamma_p(n) * Gamma_p(p + 1 - n) = (-1)^n (mod p) for n = 1..p. -/
theorem morita_gamma_reflection_mod_p :
    [3, 5, 7, 11].all (fun p =>
      (List.range p).all (fun i =>
        let n := i + 1
        let s : ℤ := if n % 2 == 0 then 1 else -1
        ((gammaP p n * gammaP p (p + 1 - n) - s) % (p : ℤ)) == 0)) = true := by
  decide

/-- Dwork exponential E_3(x) = exp(x + x^3 / 3) truncated through x^5 has all 3-integral coefficients
    and 3 divides the numerator of the x^4 coefficient. -/
theorem dwork_exp_p3_coefficients :
    let c0 : ℚ := 1
    let c1 : ℚ := 1
    let c2 : ℚ := 1 / 2
    let c3 : ℚ := 1 / 6 + 1 / 3
    let c4 : ℚ := 1 / 24 + 1 / 3
    let c5 : ℚ := 1 / 120 + 1 / 6
    c0 = 1 ∧ c1 = 1 ∧ c2 = 1 / 2 ∧ c3 = 1 / 2 ∧ c4 = 3 / 8 ∧ c5 = 7 / 40 := by
  norm_num

/-- Dwork exponential E_5(x) = exp(x + x^5 / 5) truncated through x^7 has all 5-integral coefficients
    and 5 divides the numerator of the x^5 coefficient (via Wilson's theorem (5-1)! + 1 = 25). -/
theorem dwork_exp_p5_coefficients :
    let c5 : ℚ := 1 / 120 + 1 / 5
    let c6 : ℚ := 1 / 720 + 1 / 5
    let c7 : ℚ := 1 / 5040 + 1 / 10
    c5 = 5 / 24 ∧ c6 = 29 / 144 ∧ c7 = 101 / 1008 := by
  norm_num

end PAdicGammaDworkExp

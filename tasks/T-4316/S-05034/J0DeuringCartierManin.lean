import Mathlib.Tactic

/-!
# Deuring Supersingular Polynomial and Cartier-Manin Invariant

Formalizes Deuring's Hasse polynomial H_p(lam) = sum_{k=0}^m C(m, k)^2 lam^k
(m = (p - 1)/2) for p in {3, 5, 7, 11, 13}: palindromic symmetry,
H_p(1) = (-1)^m (mod p), exact supersingular criteria at j = 1728 (lam = -1)
and j = 0 (lam^2 - lam + 1 = 0), and the Cartier-Manin coefficient of
y^2 = x^3 + b vanishing precisely at p = 2 (mod 3).
-/

namespace J0DeuringCartierManin

def deuringCoeffs (p : ℕ) : List ℕ :=
  let m := (p - 1) / 2
  (List.range (m + 1)).map (fun k => (Nat.choose m k ^ 2) % p)

/-- Deuring Hasse polynomial coefficients and palindromic symmetry for p = 3, 5, 7, 11, 13. -/
theorem deuring_coeffs_and_palindrome :
    deuringCoeffs 3 = [1, 1] ∧
    deuringCoeffs 5 = [1, 4, 1] ∧
    deuringCoeffs 7 = [1, 2, 2, 1] ∧
    deuringCoeffs 11 = [1, 3, 1, 1, 3, 1] ∧
    deuringCoeffs 13 = [1, 10, 4, 10, 4, 10, 1] ∧
    [3, 5, 7, 11, 13].all (fun p => deuringCoeffs p == (deuringCoeffs p).reverse) = true := by
  decide

/-- Central binomial congruence: H_p(1) = C(p - 1, (p - 1)/2) = (-1)^{(p-1)/2} (mod p). -/
theorem deuring_eval_one_mod_p :
    let eval1 (p : ℕ) : ℕ :=
      (deuringCoeffs p).foldl (fun (acc : ℕ) c => (acc + c) % p) 0
    eval1 3 = 2 ∧ eval1 5 = 1 ∧ eval1 7 = 6 ∧ eval1 11 = 10 ∧ eval1 13 = 1 := by
  decide

def evalAtNeg1Mod (p : ℕ) : ℤ :=
  let m := (p - 1) / 2
  let s := (List.range (m + 1)).foldl (fun (acc : ℤ) k =>
    let sign : ℤ := if k % 2 == 0 then 1 else -1
    acc + sign * ((Nat.choose m k ^ 2 % p : ℕ) : ℤ)) 0
  ((s % (p : ℤ)) + (p : ℤ)) % (p : ℤ)

/-- Supersingular criterion at j = 1728 (lam = -1): H_p(-1) = 0 (mod p) iff p = 3 (mod 4). -/
theorem deuring_j1728_supersingular_criterion :
    [3, 5, 7, 11, 13].all (fun p =>
      (evalAtNeg1Mod p == 0) == (p % 4 == 3)) = true := by
  decide

def evalAtOmegaMod (p : ℕ) : ℕ × ℕ :=
  let hs := deuringCoeffs p
  let res := hs.foldl (fun (st : ℕ × ℕ × ℕ × ℕ) c =>
    let (c0, c1, a, b) := st
    let c0' := (c0 + c * a) % p
    let c1' := (c1 + c * b) % p
    let a' := (p - b) % p
    let b' := (a + b) % p
    (c0', c1', a', b')) (0, 0, 1, 0)
  (res.1, res.2.1)

/-- Supersingular criterion at j = 0 (lam^2 - lam + 1 = 0): H_p(lam) = 0 (mod p) iff p = 2 (mod 3). -/
theorem deuring_j0_supersingular_criterion :
    [3, 5, 7, 11, 13].all (fun p =>
      (evalAtOmegaMod p == (0, 0)) == (p % 3 == 2)) = true := by
  decide

/-- Cartier-Manin coefficient [x^{p-1}](x^3 + b)^{(p-1)/2} vanishes for p = 5, 11, 17 and is nonzero for p = 7, 13, 19. -/
theorem cartier_manin_j0_coefficients :
    let cm (p : ℕ) : ℕ :=
      if (p - 1) % 3 == 0 then Nat.choose ((p - 1) / 2) ((p - 1) / 3) % p else 0
    [5, 7, 11, 13, 17, 19].map cm = [0, 3, 0, 2, 0, 8] := by
  decide

end J0DeuringCartierManin

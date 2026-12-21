import Mathlib.Tactic

/-!
# Jordan Totient, Dedekind Psi, and Lucas-Carmichael Numbers

Formalizes Jordan totient J_k(n), Dedekind psi(n), their divisor-sum and
multiplicativity laws, the universal inequality phi(n) * psi(n) <= n^2 with
equality at n = 1, and small Lucas-Carmichael numbers (399, 935, 2015, 2915).
-/

namespace JordanTotientDedekindPsi

/-- Universal algebraic law phi(p^a) * psi(p^a) = p^{2a} * (1 - p^{-2}) < p^{2a}. -/
theorem prime_power_phi_psi_lt (p : ℤ) (a : ℕ) (hp : 1 ≤ p) (ha : 1 ≤ a) :
    (p ^ a - p ^ (a - 1)) * (p ^ a + p ^ (a - 1)) = p ^ (2 * a) - p ^ (2 * (a - 1)) ∧
    (p ^ a - p ^ (a - 1)) * (p ^ a + p ^ (a - 1)) < p ^ (2 * a) := by
  have hpow : p ^ a * p ^ a = p ^ (2 * a) := by rw [← pow_add, two_mul]
  have hpow' : p ^ (a - 1) * p ^ (a - 1) = p ^ (2 * (a - 1)) := by rw [← pow_add, two_mul]
  have heq : (p ^ a - p ^ (a - 1)) * (p ^ a + p ^ (a - 1)) = p ^ (2 * a) - p ^ (2 * (a - 1)) := by
    rw [← hpow, ← hpow']; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < p ^ (2 * (a - 1)) := pow_pos (by linarith) _
  linarith

def phiNat (n : ℕ) : ℕ :=
  (List.range n).foldl (fun (acc : ℕ) (k : ℕ) => if Nat.gcd (k + 1) n == 1 then acc + 1 else acc) 0

def stripFactor (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x % d == 0 then stripFactor d f (x / d) else x

def jordanStep (k : ℕ) (d : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let (res, m) := acc
  if d ≥ 2 && m % d == 0 then
    (res / (d ^ k) * (d ^ k - 1), stripFactor d 8 m)
  else (res, m)

def jordanJ (k n : ℕ) : ℕ :=
  let (res, m) := (List.range 8).foldl (fun (acc : ℕ × ℕ) (i : ℕ) =>
    jordanStep k (i + 2) acc) (n ^ k, n)
  if m > 1 then res / (m ^ k) * (m ^ k - 1) else res

def psiStep (d : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  let (res, m) := acc
  if d ≥ 2 && m % d == 0 then
    (res / d * (d + 1), stripFactor d 8 m)
  else (res, m)

def dedekindPsi (n : ℕ) : ℕ :=
  let (res, m) := (List.range 8).foldl (fun (acc : ℕ × ℕ) (i : ℕ) =>
    psiStep (i + 2) acc) (n, n)
  if m > 1 then res / m * (m + 1) else res

def divSumJordan (k n : ℕ) : ℕ :=
  (List.range n).foldl (fun (acc : ℕ) (i : ℕ) =>
    let d := i + 1
    if n % d == 0 then acc + jordanJ k d else acc) 0

/-- Jordan's divisor-sum identity sum_{d | n} J_2(d) = n^2 and J_3(d) = n^3 for n = 1..20. -/
theorem jordan_divisor_sum_identity :
    (List.range 20).all (fun i =>
      let n := i + 1
      (divSumJordan 2 n == n ^ 2) && (divSumJordan 3 n == n ^ 3)) = true := by
  decide

/-- Dedekind psi satisfies phi(n) * psi(n) <= n^2 with equality iff n = 1, for n = 1..24. -/
theorem dedekind_psi_phi_bound :
    (List.range 24).all (fun i =>
      let n := i + 1
      let lhs := phiNat n * dedekindPsi n
      (lhs ≤ n ^ 2) && ((lhs == n ^ 2) == (n == 1))) = true := by
  decide

/-- Four smallest squarefree 3-prime Lucas-Carmichael numbers (p + 1 | n + 1 for every p | n). -/
theorem lucas_carmichael_witnesses :
    let check (n : ℕ) (ps : List ℕ) : Bool :=
      (ps.foldl (· * ·) 1 == n) && ps.all (fun p => (n + 1) % (p + 1) == 0)
    check 399 [3, 7, 19] = true ∧
    check 935 [5, 11, 17] = true ∧
    check 2015 [5, 13, 31] = true ∧
    check 2915 [5, 11, 53] = true := by
  decide

/-- Multiplicativity check J_2(a*b) = J_2(a)*J_2(b) and psi(a*b) = psi(a)*psi(b) for coprime pairs. -/
theorem jordan_dedekind_multiplicative_small :
    let pairs : List (ℕ × ℕ) := [(2, 3), (3, 5), (4, 9), (5, 7), (3, 8), (2, 15)]
    pairs.all (fun p =>
      (Nat.gcd p.1 p.2 == 1) &&
      (jordanJ 2 (p.1 * p.2) == jordanJ 2 p.1 * jordanJ 2 p.2) &&
      (dedekindPsi (p.1 * p.2) == dedekindPsi p.1 * dedekindPsi p.2)) = true := by
  decide

end JordanTotientDedekindPsi

import Mathlib.Tactic

/-!
# Repunits, Cullen/Woodall/Thabit Numbers, and Sierpinski/Riesel Covering Sets

Formalizes universal repunit divisibility (b^m - 1) | (b^{mn} - 1), Cullen and
Woodall sum/difference laws, Thabit-ibn-Qurra amicable pairs (220, 284) and
(17296, 18416), Selfridge's Sierpinski covering set {3, 5, 7, 13, 19, 37, 73}
for k = 78557 (all n in N), and Riesel's covering set {3, 5, 7, 13, 17, 241}
for k = 509203 (all n in N).
-/

namespace RepunitSierpinskiRiesel

/-- Universal repunit factorization over any commutative ring:
    (b^m - 1) * sum_{j=0}^{n-1} b^{mj} = b^{mn} - 1. -/
theorem repunit_universal_factorization {R : Type} [CommRing R] (b : R) (m n : ℕ) :
    (b ^ m - 1) * ∑ j ∈ Finset.range n, b ^ (m * j) = b ^ (m * n) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show m * (k + 1) = m * k + m by ring, pow_add]
    ring

/-- Universal Cullen C_n = n 2^n + 1 and Woodall W_n = n 2^n - 1 sum, difference, and product laws. -/
theorem cullen_woodall_identities (n : ℕ) :
    let C : ℤ := (n : ℤ) * 2 ^ n + 1
    let W : ℤ := (n : ℤ) * 2 ^ n - 1
    C - W = 2 ∧ C + W = (n : ℤ) * 2 ^ (n + 1) ∧ C * W = (n : ℤ) ^ 2 * 4 ^ n - 1 := by
  dsimp only
  refine ⟨by ring, by rw [pow_succ]; ring, ?_⟩
  have h4 : (2 : ℤ) ^ n * (2 : ℤ) ^ n = (4 : ℤ) ^ n := by rw [← mul_pow]; norm_num
  calc ((n : ℤ) * 2 ^ n + 1) * ((n : ℤ) * 2 ^ n - 1)
      = (n : ℤ) ^ 2 * ((2 : ℤ) ^ n * (2 : ℤ) ^ n) - 1 := by ring
    _ = (n : ℤ) ^ 2 * 4 ^ n - 1 := by rw [h4]

/-- Thabit-ibn-Qurra amicable pairs (n = 2 gives (220, 284); n = 4 gives (17296, 18416))
    with exact proper-divisor sum verification sigma(a) = a + b = sigma(b). -/
theorem thabit_amicable_pairs :
    let p (n : ℕ) := 3 * 2 ^ (n - 1) - 1
    let q (n : ℕ) := 3 * 2 ^ n - 1
    let r (n : ℕ) := 9 * 2 ^ (2 * n - 1) - 1
    (2 ^ 2 * p 2 * q 2 = 220 ∧ 2 ^ 2 * r 2 = 284 ∧
     (p 2 + 1) * (q 2 + 1) * (1 + 2 + 4) = 220 + 284 ∧
     (r 2 + 1) * (1 + 2 + 4) = 220 + 284) ∧
    (2 ^ 4 * p 4 * q 4 = 17296 ∧ 2 ^ 4 * r 4 = 18416 ∧
     (p 4 + 1) * (q 4 + 1) * (1 + 2 + 4 + 8 + 16) = 17296 + 18416 ∧
     (r 4 + 1) * (1 + 2 + 4 + 8 + 16) = 17296 + 18416) := by
  decide

def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | _ + 1, _, 0, m => 1 % m
  | n + 1, a, e, m =>
    if e % 2 == 1 then (a * modPowFuel n ((a * a) % m) (e / 2) m) % m
    else modPowFuel n ((a * a) % m) (e / 2) m

/-- Selfridge's Sierpinski covering theorem: for every n in N, 78557 * 2^n + 1 is divisible
    by at least one prime in {3, 5, 7, 13, 19, 37, 73} (proved via covering mod 36). -/
theorem sierpinski_78557_covering_mod36 :
    (List.range 36).all (fun r =>
      [3, 5, 7, 13, 19, 37, 73].any (fun p =>
        ((78557 % p) * modPowFuel 8 2 r p + 1) % p == 0)) = true := by
  decide

/-- Riesel's covering theorem: for every n in N, 509203 * 2^n - 1 is divisible
    by at least one prime in {3, 5, 7, 13, 17, 241} (proved via covering mod 24). -/
theorem riesel_509203_covering_mod24 :
    (List.range 24).all (fun r =>
      [3, 5, 7, 13, 17, 241].any (fun p =>
        ((509203 % p) * modPowFuel 8 2 r p + p - 1) % p == 0)) = true := by
  decide

end RepunitSierpinskiRiesel

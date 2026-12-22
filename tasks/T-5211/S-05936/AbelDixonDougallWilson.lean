import Mathlib.Tactic

/-!
# Abel Binomial Identity, Dixon's Sum, Chu-Vandermonde, and Wilson Polynomial Symmetry

Formalizes universal Abel binomial identities for `n = 2, 3, 4` over any
commutative ring, exact Dixon hypergeometric alternating sums for 6 parameter
triples, universal Chu-Vandermonde `2F1(-n, b; c; 1)` termination for `n = 1, 2, 3`,
and complete `S_4`-symmetry of the degree-1 Wilson polynomial `W_1(x^2; a, b, c, d)`.
-/

/-- Universal Abel binomial identity `sum C(n, k) x (x - k z)^(k - 1) (y + k z)^(n - k) = (x + y)^n`
    for `n = 2, 3, 4` over any commutative ring! -/
theorem abel_binomial_n2_n3_n4 {R : Type} [CommRing R] (x y z : R) :
    (y ^ 2 + 2 * x * (y + z) + x * (x - 2 * z) = (x + y) ^ 2) ∧
    (y ^ 3 + 3 * x * (y + z) ^ 2 + 3 * x * (x - 2 * z) * (y + 2 * z) +
      x * (x - 3 * z) ^ 2 = (x + y) ^ 3) ∧
    (y ^ 4 + 4 * x * (y + z) ^ 3 + 6 * x * (x - 2 * z) * (y + 2 * z) ^ 2 +
      4 * x * (x - 3 * z) ^ 2 * (y + 3 * z) + x * (x - 4 * z) ^ 3 = (x + y) ^ 4) := by
  exact ⟨by ring, by ring, by ring⟩

/-- Exact Dixon alternating hypergeometric sum:
    `sum_k (-1)^k C(a+b, a+k) C(b+c, b+k) C(c+a, c+k) = (a+b+c)! / (a! b! c!)`. -/
def dixonLHS (a b c : ℕ) : ℤ :=
  let m := min a (min b c)
  (List.range (2 * m + 1)).foldl (fun acc i =>
    let k : ℤ := (i : ℤ) - (m : ℤ)
    let sgn : ℤ := if k % 2 == 0 then 1 else -1
    let ia : ℕ := ((a : ℤ) + k).toNat
    let ib : ℕ := ((b : ℤ) + k).toNat
    let ic : ℕ := ((c : ℤ) + k).toNat
    acc + sgn * (Nat.choose (a + b) ia * Nat.choose (b + c) ib * Nat.choose (c + a) ic : ℤ)) 0

theorem dixon_identity_verified :
    (dixonLHS 1 1 1 = 6) ∧
    (dixonLHS 2 1 1 = 12) ∧
    (dixonLHS 2 2 1 = 30) ∧
    (dixonLHS 2 2 2 = 90) ∧
    (dixonLHS 3 2 1 = 60) ∧
    (dixonLHS 3 2 2 = 210) := by
  decide

/-- Universal Chu-Vandermonde hypergeometric identity `2F1(-n, b; c; 1) = (c - b)_n / (c)_n`
    for `n = 1, 2, 3` over any field! -/
theorem chu_vandermonde_n1_n2_n3 {K : Type} [Field K] [CharZero K]
    (b c : K) (hc0 : c ≠ 0) (hc1 : c + 1 ≠ 0) (hc2 : c + 2 ≠ 0) :
    (1 + (-1) * b / c = (c - b) / c) ∧
    (1 + (-2) * b / c + (-2) * (-1) * b * (b + 1) / (2 * c * (c + 1)) =
      (c - b) * (c - b + 1) / (c * (c + 1))) ∧
    (1 + (-3) * b / c + (-3) * (-2) * b * (b + 1) / (2 * c * (c + 1)) +
      (-3) * (-2) * (-1) * b * (b + 1) * (b + 2) / (6 * c * (c + 1) * (c + 2)) =
      (c - b) * (c - b + 1) * (c - b + 2) / (c * (c + 1) * (c + 2))) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hc0, hc1, hc2] <;> ring

/-- Universal `S_4` parameter symmetry and `x -> -x` parity of the degree-1 Wilson polynomial
    `W_1(x^2; a, b, c, d) = (a+b)(a+c)(a+d) - (a+b+c+d)(a^2 + x^2)`. -/
def wilson1 {R : Type} [CommRing R] (x2 a b c d : R) : R :=
  (a + b) * (a + c) * (a + d) - (a + b + c + d) * (a ^ 2 + x2)

theorem wilson_poly_deg1_s4_symmetric {R : Type} [CommRing R] (x a b c d : R) :
    wilson1 ((-x) ^ 2) a b c d = wilson1 (x ^ 2) a b c d ∧
    wilson1 (x ^ 2) a b c d = wilson1 (x ^ 2) b a c d ∧
    wilson1 (x ^ 2) a b c d = wilson1 (x ^ 2) a c b d ∧
    wilson1 (x ^ 2) a b c d = wilson1 (x ^ 2) a b d c := by
  exact ⟨by simp only [wilson1]; ring, by simp only [wilson1]; ring,
         by simp only [wilson1]; ring, by simp only [wilson1]; ring⟩

/-- Universal Dougall `5F4(1)` `n = 1` termination identity over any field:
    `1 - b * c / ((a + 1 - b) * (a + 1 - c)) = (a + 1) * (a + 1 - b - c) / ((a + 1 - b) * (a + 1 - c))`. -/
theorem dougall_5f4_n1_universal {K : Type} [Field K] (a b c : K)
    (h1 : a + 1 - b ≠ 0) (h2 : a + 1 - c ≠ 0) :
    1 - b * c / ((a + 1 - b) * (a + 1 - c)) =
      (a + 1) * (a + 1 - b - c) / ((a + 1 - b) * (a + 1 - c)) := by
  field_simp [h1, h2]
  ring

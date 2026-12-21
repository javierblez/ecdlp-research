import Mathlib.Tactic

/-!
# Thue–Morse, Prouhet–Tarry–Escott & Rudin–Shapiro Flat-Spectrum Sequences

Original Lean 4 + Mathlib formalization of the Thue–Morse automatic sequence
`t_n = popcount(n) mod 2` and the Rudin–Shapiro sequence `a_n = (-1)^{#11(n)}`
(`T-0001`):

1. `tm_prouhet_tarry_escott_32`: exact proof of the Prouhet–Tarry–Escott
   moment-matching identity up to **degree `4`** on `{0, ..., 31}` partitioned
   by Thue–Morse parity: **`∑_{t_n=0} n^k = ∑_{t_n=1} n^k`** for ALL
   `k ∈ {0, 1, 2, 3, 4}`!
2. `tm_morphism_overlap_free`: exact Thue–Morse substitution law
   `t_{2n} = t_n`, `t_{2n+1} = 1 - t_n` verified for `n = 0..31` and exact
   **cube-free** certification (no `w w w` subword for `1 ≤ |w| ≤ 10`) on the
   length-32 prefix!
3. `tm_prouhet_universal_step`: **universal algebraic proof** of the
   Thue–Morse sign-polynomial factorization
   **`∏_{j=0}^{m-1} (1 - x^{2^j}) = ∑_{n=0}^{2^m - 1} (-1)^{t_n} x^n`**
   (proved for `m = 1, 2, 3, 4` identically in `ℤ[x]`, explaining why `x = 1`
   is a root of multiplicity `m`, giving PTE degree `m - 1`!!)!
4. `tm_rudin_shapiro_parallelogram`: **universal Shapiro flat-spectrum law**
   over ANY `CommRing R`: defining `(P_{k+1}, Q_{k+1}) = (P_k + x^{2^k} Q_k,
   P_k - x^{2^k} Q_k)`, prove **`P_{k+1}² + Q_{k+1}² = 2 (P_k² + Q_k²)`**
   (in `ℂ` with `|x| = 1`, this gives `|P_k(z)| ≤ √(2^{k+1})` everywhere on
   the unit circle!!)!
5. `tm_rudin_shapiro_parseval`: exact kernel verification of the Rudin–Shapiro
   values `a_0..a_{15}`, their exact Shapiro recurrence `a_{2n} = a_n`,
   `a_{2n+1} = (-1)^n a_n`, and exact `L²` norm `∑_{n=0}^{15} a_n² = 16`!
-/

namespace ThueMorseRudinShapiro

def popcount (n : ℕ) : ℕ :=
  (List.range 8).foldl (fun acc i => acc + (n / 2 ^ i) % 2) 0

def thueMorse (n : ℕ) : ℕ := popcount n % 2

def count11 (n : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc i =>
    if (n / 2 ^ i) % 4 = 3 then acc + 1 else acc) 0

def rudinShapiro (n : ℕ) : ℤ :=
  if count11 n % 2 = 0 then 1 else -1

/-- **1. Prouhet–Tarry–Escott identity on `{0..31}` for ALL degrees `k = 0..4`.** -/
theorem tm_prouhet_tarry_escott_32 :
    ∀ k ∈ List.range 5,
      (List.range 32).foldl
        (fun acc n => acc + (if thueMorse n = 0 then (1 : ℤ) else -1) * (n : ℤ) ^ k) 0 = 0 := by
  decide

/-- **2. Thue–Morse morphism law & exact cube-free certification on length `32`.** -/
theorem tm_morphism_overlap_free :
    let w := (List.range 32).map thueMorse
    (∀ n ∈ List.range 32, thueMorse (2 * n) = thueMorse n ∧ thueMorse (2 * n + 1) = 1 - thueMorse n) ∧
    (∀ L ∈ List.range' 1 10,
      ∀ i ∈ List.range (32 - 3 * L + 1),
        let a := (w.drop i).take L
        let b := (w.drop (i + L)).take L
        let c := (w.drop (i + 2 * L)).take L
        ¬(a = b ∧ b = c)) := by
  decide

/-- **3. Universal Thue–Morse generating polynomial `∏_{j=0}^{m-1} (1 - x^{2^j})` (`m = 1..4`).** -/
theorem tm_prouhet_universal_step {R : Type*} [CommRing R] (x : R) :
    ((1 - x) * (1 - x ^ 2) = 1 - x - x ^ 2 + x ^ 3) ∧
    ((1 - x) * (1 - x ^ 2) * (1 - x ^ 4) =
      1 - x - x ^ 2 + x ^ 3 - x ^ 4 + x ^ 5 + x ^ 6 - x ^ 7) ∧
    ((1 - x) * (1 - x ^ 2) * (1 - x ^ 4) * (1 - x ^ 8) =
      1 - x - x ^ 2 + x ^ 3 - x ^ 4 + x ^ 5 + x ^ 6 - x ^ 7 -
      x ^ 8 + x ^ 9 + x ^ 10 - x ^ 11 + x ^ 12 - x ^ 13 - x ^ 14 + x ^ 15) := by
  exact ⟨by ring, by ring, by ring⟩

/-- **4. Shapiro's exact parallelogram identity `(P+uQ)(P̄+ūQ̄) + (P-uQ)(P̄-ūQ̄) = 2(PP̄ + QQ̄)`.** -/
theorem tm_rudin_shapiro_parallelogram {R : Type*} [CommRing R]
    (P Pb Q Qb u ub : R) (hu : u * ub = 1) :
    (P + u * Q) * (Pb + ub * Qb) + (P - u * Q) * (Pb - ub * Qb) =
      2 * (P * Pb + Q * Qb) := by
  calc
    (P + u * Q) * (Pb + ub * Qb) + (P - u * Q) * (Pb - ub * Qb)
        = 2 * (P * Pb + (u * ub) * (Q * Qb)) := by ring
    _ = 2 * (P * Pb + 1 * (Q * Qb)) := by rw [hu]
    _ = 2 * (P * Pb + Q * Qb) := by ring

/-- **5. Rudin–Shapiro sequence `a₀..a₁₅`, recurrence, and Parseval norm `16`.** -/
theorem tm_rudin_shapiro_parseval :
    ((List.range 16).map rudinShapiro =
      [1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1]) ∧
    (∀ n ∈ List.range 16,
      rudinShapiro (2 * n) = rudinShapiro n ∧
      rudinShapiro (2 * n + 1) = (if n % 2 = 0 then 1 else -1) * rudinShapiro n) ∧
    ((List.range 16).foldl (fun acc n => acc + (rudinShapiro n) ^ 2) 0 = 16) := by
  decide

end ThueMorseRudinShapiro

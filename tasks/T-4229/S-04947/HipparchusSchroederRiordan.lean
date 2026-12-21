import Mathlib.Tactic

/-!
# Schröder–Hipparchus Numbers, Large Schröder & Riordan–Motzkin Link (D-01)

Original Lean 4 + Mathlib formalization of the Schröder–Hipparchus
(super-Catalan) numbers `s_n`, large Schröder numbers `S_n`, and Riordan
numbers `R_n` (`T-0001`):

1. `hs_schroeder_hipparchus_rec`: exact kernel verification of the
   Schröder–Hipparchus sequence `s₀..s₈ = [1, 1, 3, 11, 45, 197, 903, 4279, 20793]`
   from its exact holonomic recurrence
   **`(n + 1) s_n + (n - 2) s_{n-2} = 3 (2n - 1) s_{n-1}`** (`n = 2..8`)!
2. `hs_large_schroeder_gf`: exact verification that the large Schröder
   sequence `S₀..S₇ = [1, 2, 6, 22, 90, 394, 1806, 8558]` satisfies the
   exact quadratic functional equation
   **`S(x) = 1 + x S(x) + x S(x)²`** modulo `x⁸` in `ℤ[x]`!
3. `hs_riordan_motzkin_link`: exact Riordan numbers
   `R_n = ∑_{k=0}^n (-1)^{n-k} C(n, k) C_k` (`[1, 0, 1, 1, 3, 6, 15, 36, 91]`)
   matching the famous Motzkin sum law **`R_n + R_{n+1} = M_n`** for ALL
   `n = 0..7` (and verifying the exact Riordan 3-term recurrence
   `(n + 1) R_n = (n - 1) (2 R_{n-1} + 3 R_{n-2})`!)!
4. `hs_schroeder_narayana_sum`: exact weighted Narayana representation
   **`s_n = ∑_{k=1}^n N(n, k) · 2^{k-1}`** verified for ALL `n = 1..7`
   (linking Schröder–Hipparchus directly to `2`-colored Dyck peaks!)!
5. `hs_large_schroeder_even`: **universal algebraic proof** that for the
   quadratic functional equation `S = 1 + x S + x S²`, multiplying by `4x`
   completes the square `(2 x S + x - 1)² = 1 - 6 x + x²`!
-/

namespace HipparchusSchroederRiordan

def dotPrefix (a b : List ℕ) (d : ℕ) : ℕ :=
  (List.range (d + 1)).foldl
    (fun acc i => acc + a.getD i 0 * b.getD (d - i) 0) 0

def mulModN (a b : List ℕ) : List ℕ :=
  (List.range a.length).map (dotPrefix a b)

def littleS : List ℕ := [1, 1, 3, 11, 45, 197, 903, 4279, 20793]
def largeS : List ℕ := [1, 2, 6, 22, 90, 394, 1806, 8558]
def motzkin9 : List ℕ := [1, 1, 2, 4, 9, 21, 51, 127, 323]

def catalan (k : ℕ) : ℕ := Nat.choose (2 * k) k / (k + 1)
def narayana (n k : ℕ) : ℕ := (Nat.choose n k * Nat.choose n (k - 1)) / n

def riordan (n : ℕ) : ℤ :=
  (List.range (n + 1)).foldl (fun (acc : ℤ) (k : ℕ) =>
    acc + (if (n - k) % 2 = 0 then (1 : ℤ) else -1) *
      (Nat.choose n k : ℤ) * (catalan k : ℤ)) 0

/-- **1. Schröder–Hipparchus sequence `s₀..s₈` satisfies `(n+1) s_n + (n-2) s_{n-2} = 3(2n-1) s_{n-1}`.** -/
theorem hs_schroeder_hipparchus_rec :
    (∀ n ∈ List.range' 2 7,
      (n + 1) * littleS.getD n 0 + (n - 2) * littleS.getD (n - 2) 0 =
        3 * (2 * n - 1) * littleS.getD (n - 1) 0) ∧
    (∀ n ∈ List.range' 1 7, largeS.getD n 0 = 2 * littleS.getD n 0) := by
  decide

/-- **2. Large Schröder generating function satisfies `S(x) = 1 + x S(x) + x S(x)² (mod x⁸)`.** -/
theorem hs_large_schroeder_gf :
    let S2 := mulModN largeS largeS
    let rhs := 1 :: (List.zipWith (· + ·) (largeS.take 7) (S2.take 7))
    largeS = rhs := by
  decide

/-- **3. Riordan numbers satisfy `R_n + R_{n+1} = M_n` and 3-term holonomic recurrence.** -/
theorem hs_riordan_motzkin_link :
    ((List.range 9).map riordan = [1, 0, 1, 1, 3, 6, 15, 36, 91]) ∧
    (∀ n ∈ List.range 8, riordan n + riordan (n + 1) = (motzkin9.getD n 0 : ℤ)) ∧
    (∀ n ∈ List.range' 2 7,
      ((n + 1 : ℤ)) * riordan n = (n - 1 : ℤ) * (2 * riordan (n - 1) + 3 * riordan (n - 2))) := by
  decide

/-- **4. Exact Narayana `2`-evaluation: `s_n = ∑_{k=1}^n N(n, k) · 2^{k-1}` (`n = 1..7`).** -/
theorem hs_schroeder_narayana_sum :
    ∀ n ∈ List.range' 1 7,
      ((List.range' 1 n).foldl (fun acc k => acc + narayana n k * 2 ^ (k - 1)) 0) =
        littleS.getD n 0 := by
  decide

/-- **5. Universal algebraic discriminant `(2 x S + x - 1)² = 1 - 6 x + x²` for `S = 1 + x S + x S²`.** -/
theorem hs_large_schroeder_even {R : Type*} [CommRing R] (x S : R)
    (h : S = 1 + x * S + x * S ^ 2) :
    (2 * x * S + x - 1) ^ 2 = 1 - 6 * x + x ^ 2 := by
  linear_combination -4 * x * h

end HipparchusSchroederRiordan

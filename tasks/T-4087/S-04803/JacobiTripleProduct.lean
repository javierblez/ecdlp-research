import Mathlib.Tactic

/-!
# Jacobi Triple Product, Jacobi Cube & Gauss Triangular `q`-Series (D-01/D-06)

Original Lean 4 + Mathlib formalization of the finite-truncation `q`-series
identities arising from the Jacobi triple product and integer partition
generating functions (`T-0001`):

1. `jtp_jacobi_cube_mod_q16`: exact Jacobi cube identity
   `∏_{k=1}^{15} (1 - q^k)^3 ≡ ∑_{m=0}^5 (-1)^m (2m + 1) q^{m(m+1)/2} (mod q^{16})`
   verified via pure kernel `decide` using linear `O(N)` factor steps `(1 - q^k) · f`!
2. `jtp_gauss_triangular_mod_q16`: exact Gauss triangular-number identity
   `(∑_{m=0}^5 q^{m(m+1)/2}) · ∏_{k=1}^8 (1 - q^{2k-1}) ≡ ∏_{k=1}^7 (1 - q^{2k}) (mod q^{16})`!
3. `jtp_euler_partition_inverse`: exact inverse relation
   `∏_{k=1}^{15} (1 - q^k) · ∑_{n=0}^{15} p(n) q^n ≡ 1 (mod q^{16})`
   for the integer partition function `p(0..15) = [1,1,2,3,5,7,11,15,22,30,42,56,77,101,135,176]`!
4. `jtp_ramanujan_mod5_mod7`: Ramanujan's famous partition congruences
   `5 ∣ p(4), p(9), p(14)` and `7 ∣ p(5), p(12)` checked directly on `p`.
5. `jtp_triple_finite_z`: exact Laurent polynomial specialization of the
   Jacobi triple product `(1 - q^2)(1 + zq)(1 + z⁻¹q) = 1 + (z + z⁻¹)q - (z + z⁻¹)q^3 - q^4`
   in ANY field with `z ≠ 0`!
-/

namespace JacobiTripleProduct

/-- Exact linear `O(N)` multiplication by `(1 - q^k)` modulo `q^N`. -/
def mulOneMinusQk (k : ℕ) (f : List ℤ) : List ℤ :=
  (List.range f.length).map (fun d =>
    if d < k then f.getD d 0 else f.getD d 0 - f.getD (d - k) 0)

def applyFactors (f : List ℤ) : List ℕ → List ℤ
  | [] => f
  | k :: ks => applyFactors (mulOneMinusQk k f) ks

def dotPrefix (a b : List ℤ) (d : ℕ) : ℤ :=
  (List.range (d + 1)).foldl
    (fun acc i => acc + a.getD i 0 * b.getD (d - i) 0) 0

def mulMod (a b : List ℤ) : List ℤ :=
  (List.range a.length).map (dotPrefix a b)

def eu16 : List ℤ := [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1]
def odd16 : List ℤ := [1, -1, 0, -1, 1, -1, 1, -1, 2, -2, 2, -2, 3, -3, 3, -4]
def even16 : List ℤ := [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0]
def jacobiCube16 : List ℤ := [1, -3, 0, 5, 0, 0, -7, 0, 0, 0, 9, 0, 0, 0, 0, -11]
def gaussTri16 : List ℤ := [1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1]
def partitions16 : List ℤ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176]

/-- **1. Jacobi's cube identity `∏_{k=1}^{15} (1 - q^k)^3 ≡ ∑ (-1)^m (2m+1) q^{T_m} (mod q^{16})`.** -/
theorem jtp_jacobi_cube_mod_q16 :
    applyFactors (1 :: List.replicate 15 0) (List.range' 1 15) = eu16 ∧
    mulMod (mulMod eu16 eu16) eu16 = jacobiCube16 := by
  decide

/-- **2. Gauss's triangular identity `(∑ q^{T_m}) ∏ (1 - q^{2k-1}) ≡ ∏ (1 - q^{2k}) (mod q^{16})`.** -/
theorem jtp_gauss_triangular_mod_q16 :
    applyFactors (1 :: List.replicate 15 0) [1, 3, 5, 7, 9, 11, 13, 15] = odd16 ∧
    applyFactors (1 :: List.replicate 15 0) [2, 4, 6, 8, 10, 12, 14] = even16 ∧
    mulMod gaussTri16 odd16 = even16 := by
  decide

/-- **3. Exact partition generating function inverse `∏ (1 - q^k) · ∑ p(n) q^n ≡ 1 (mod q^{16})`.** -/
theorem jtp_euler_partition_inverse :
    mulMod eu16 partitions16 = 1 :: List.replicate 15 0 := by
  decide

/-- **4. Ramanujan partition congruences `5 ∣ p(4), p(9), p(14)` and `7 ∣ p(5), p(12)`.** -/
theorem jtp_ramanujan_mod5_mod7 :
    (partitions16.getD 4 0 % 5 = 0) ∧
    (partitions16.getD 9 0 % 5 = 0) ∧
    (partitions16.getD 14 0 % 5 = 0) ∧
    (partitions16.getD 5 0 % 7 = 0) ∧
    (partitions16.getD 12 0 % 7 = 0) := by
  decide

/-- **5. Exact symbolic Jacobi triple product `(1-q^2)(1+zq)(1+z⁻¹q)`.** -/
theorem jtp_triple_finite_z {F : Type*} [Field F] (z q : F) (hz : z ≠ 0) :
    (1 - q ^ 2) * (1 + z * q) * (1 + z⁻¹ * q) =
      1 + (z + z⁻¹) * q - (z + z⁻¹) * q ^ 3 - q ^ 4 := by
  field_simp [hz]
  ring

end JacobiTripleProduct

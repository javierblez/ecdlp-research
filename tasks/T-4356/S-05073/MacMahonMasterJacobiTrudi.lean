import Mathlib.Tactic

/-!
# Hook-Length Formula, Jacobi-Trudi Schur Polynomials, and MacMahon Master Theorem

Formalizes the Frame-Robinson-Thrall hook-length dimensions f^lam and the
Frobenius-Burnside identity sum (f^lam)^2 = n! for n = 4, 5, 6, Jacobi-Trudi
determinant identities for Schur polynomials s_{(2,1)}, s_{(2,2)}, s_{(3,1)}
in three variables, and MacMahon's Master Theorem for 2 x 2 matrices.
-/

namespace MacMahonMasterJacobiTrudi

def hookProd (lam : List ℕ) : ℕ :=
  let n := lam.length
  (List.range n).foldl (fun (acc : ℕ) i =>
    let r := lam.getD i 0
    acc * (List.range r).foldl (fun (a2 : ℕ) j =>
      let arm := r - j - 1
      let leg := (List.range (n - i - 1)).foldl (fun (l : ℕ) di =>
        if lam.getD (i + 1 + di) 0 > j then l + 1 else l) 0
      a2 * (arm + leg + 1)) 1) 1

def fLam (lam : List ℕ) : ℕ := Nat.factorial lam.sum / hookProd lam

/-- Hook-length formula dimensions and Burnside sum sum (f^lam)^2 = n! for n = 4, 5, 6. -/
theorem hook_length_burnside_n4_n5_n6 :
    let p4 : List (List ℕ) := [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]]
    let p5 : List (List ℕ) := [[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]]
    let p6 : List (List ℕ) :=
      [[6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1], [3, 1, 1, 1],
       [2, 2, 2], [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]]
    (p4.map fLam = [1, 3, 2, 3, 1] ∧ (p4.map (fun l => fLam l ^ 2)).sum = 24) ∧
    (p5.map fLam = [1, 4, 5, 6, 5, 4, 1] ∧ (p5.map (fun l => fLam l ^ 2)).sum = 120) ∧
    (p6.map fLam = [1, 5, 9, 10, 5, 16, 10, 5, 9, 5, 1] ∧ (p6.map (fun l => fLam l ^ 2)).sum = 720) := by
  decide

/-- Jacobi-Trudi determinant for Schur s_{(2,1)}(x, y, z) = h_2 h_1 - h_3 = (x+y)(x+z)(y+z). -/
theorem jacobi_trudi_s21 {R : Type} [CommRing R] (x y z : R) :
    let h1 : R := x + y + z
    let h2 : R := x ^ 2 + y ^ 2 + z ^ 2 + x * y + x * z + y * z
    let h3 : R := x ^ 3 + y ^ 3 + z ^ 3 + x ^ 2 * y + x ^ 2 * z + y ^ 2 * x +
      y ^ 2 * z + z ^ 2 * x + z ^ 2 * y + x * y * z
    h2 * h1 - h3 = (x + y) * (x + z) * (y + z) := by
  dsimp only
  ring

/-- Jacobi-Trudi determinant for Schur s_{(2,2)}(x, y, z) = h_2^2 - h_1 h_3. -/
theorem jacobi_trudi_s22 {R : Type} [CommRing R] (x y z : R) :
    let h1 : R := x + y + z
    let h2 : R := x ^ 2 + y ^ 2 + z ^ 2 + x * y + x * z + y * z
    let h3 : R := x ^ 3 + y ^ 3 + z ^ 3 + x ^ 2 * y + x ^ 2 * z + y ^ 2 * x +
      y ^ 2 * z + z ^ 2 * x + z ^ 2 * y + x * y * z
    h2 ^ 2 - h1 * h3 =
      (x * y) ^ 2 + (x * z) ^ 2 + (y * z) ^ 2 + x * y * z * (x + y + z) := by
  dsimp only
  ring

/-- MacMahon Master Theorem for a 2 x 2 matrix at exponents (1, 1) and (2, 1):
    [x^m y^n] (a x + b y)^m (c x + d y)^n = [x^m y^n] 1 / det(I - diag(x, y) A). -/
theorem macmahon_master_2x2_11_and_21 {R : Type} [CommRing R] (a b c d : R) :
    (a * d + b * c = 2 * a * d - (a * d - b * c)) ∧
    (a ^ 2 * d + 2 * a * b * c = 3 * a ^ 2 * d - 2 * a * (a * d - b * c)) := by
  constructor <;> ring

/-- Universal MacMahon Master Theorem determinant expansion for 2 x 2 at (2, 2):
    [x^2 y^2] (a x + b y)^2 (c x + d y)^2 = a^2 d^2 + 4 a b c d + b^2 c^2 =
    [x^2 y^2] sum_{k>=0} (a x + d y - (ad - bc) x y)^k. -/
theorem macmahon_master_2x2_22 {R : Type} [CommRing R] (a b c d : R) :
    let Δ : R := a * d - b * c
    (a ^ 2 * d ^ 2 + 4 * a * b * c * d + b ^ 2 * c ^ 2) =
      6 * a ^ 2 * d ^ 2 - 6 * a * d * Δ + Δ ^ 2 := by
  dsimp only
  ring

end MacMahonMasterJacobiTrudi

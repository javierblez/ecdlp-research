import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B56E_1

def d8Mul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def d8Sub (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - y.1, x.2 - y.2)

def d8Norm (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 + 2 * z.2 ^ 2

def d8Pow (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => d8Mul (d8Pow z n) z

private theorem d8Mul_assoc (x y z : ℤ × ℤ) : d8Mul (d8Mul x y) z = d8Mul x (d8Mul y z) := by
  unfold d8Mul; apply Prod.ext <;> ring

private theorem d8Mul_one (z : ℤ × ℤ) : d8Mul z (1, 0) = z := by
  rcases z with ⟨a, b⟩; unfold d8Mul; apply Prod.ext <;> ring

private theorem d8One_mul (z : ℤ × ℤ) : d8Mul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; unfold d8Mul; apply Prod.ext <;> ring

private theorem d8Norm_mul (x y : ℤ × ℤ) : d8Norm (d8Mul x y) = d8Norm x * d8Norm y := by
  unfold d8Norm d8Mul; ring

private theorem d8Pow_add (z : ℤ × ℤ) (m n : ℕ) : d8Pow z (m + n) = d8Mul (d8Pow z m) (d8Pow z n) := by
  induction n with
  | zero => simp [d8Pow, d8Mul_one]
  | succ n ih => rw [← Nat.add_assoc, d8Pow, d8Pow, ih, d8Mul_assoc]

private theorem d8Pow_mul (z : ℤ × ℤ) (k m : ℕ) : d8Pow z (k * m) = d8Pow (d8Pow z k) m := by
  induction m with
  | zero => simp [d8Pow]
  | succ m ih => rw [Nat.mul_succ, d8Pow_add, d8Pow, ih]

private theorem d8Norm_pow (z : ℤ × ℤ) (k : ℕ) : d8Norm (d8Pow z k) = d8Norm z ^ k := by
  induction k with
  | zero => unfold d8Pow d8Norm; ring
  | succ k ih => rw [d8Pow, d8Norm_mul, ih, pow_succ]

def psiD8 {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (P : G) : G :=
  a • P + b • φ P

def psiD8d {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (P : G) : G :=
  a • P - b • φ P

/-- Universal Bandersnatch `D = -8` (`ℤ[√-2]`, `j = 8000`) `F_{p^k}` Frobenius Tower (`∀ k : ℕ`) &
    Universal Split-Prime Torsion Decomposition `E[a^2 + 2*b^2] = ker([a + b√-2]) ⊕ ker([a - b√-2])`. -/
theorem universal_bandersnatch_d8_tower_and_torsion
    (π : ℤ × ℤ) (k : ℕ)
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = (-2 : ℤ) • P)
    (a b u v : ℤ) (hbez : u * (2 * a) - v * (a ^ 2 + 2 * b ^ 2) = 1) :
    let z := d8Pow π k
    let p := d8Norm π
    let l := a ^ 2 + 2 * b ^ 2
    (d8Norm z = p ^ k ∧
      (∀ m : ℕ, d8Pow π (k * m) = d8Pow z m) ∧
      d8Norm (d8Sub (d8Pow π (2 * k)) (1, 0)) = d8Norm (d8Sub z (1, 0)) * d8Norm (d8Sub z (-1, 0)) ∧
      d8Norm (d8Sub z (1, 0)) + d8Norm (d8Sub z (-1, 0)) = 2 * (p ^ k + 1)) ∧
    (∀ P : G, psiD8d φ a b (psiD8 φ a b P) = l • P ∧
              psiD8 φ a b (psiD8d φ a b P) = l • P ∧
              psiD8 φ a b P + psiD8d φ a b P = (2 * a) • P) ∧
    (∀ P : G, l • P = 0 →
      let P1 := u • psiD8d φ a b P
      let P2 := u • psiD8 φ a b P
      P = P1 + P2 ∧ psiD8 φ a b P1 = 0 ∧ psiD8d φ a b P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psiD8 φ a b Q1 = 0 → psiD8d φ a b Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  dsimp only
  set z := d8Pow π k
  set l := a ^ 2 + 2 * b ^ 2
  have hnorm : d8Norm z = d8Norm π ^ k := d8Norm_pow π k
  have h2k : d8Pow π (2 * k) = d8Mul z z := by
    rw [mul_comm 2 k, d8Pow_mul]; simp only [d8Pow, d8One_mul]; rfl
  have hadd1 : ∀ P Q : G, psiD8 φ a b (P + Q) = psiD8 φ a b P + psiD8 φ a b Q := fun P Q => by
    unfold psiD8; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psiD8d φ a b (P + Q) = psiD8d φ a b P + psiD8d φ a b Q := fun P Q => by
    unfold psiD8d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (c : ℤ) (P : G), psiD8 φ a b (c • P) = c • psiD8 φ a b P := fun c P => by
    unfold psiD8; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm a c, mul_comm b c]
  have hsmul2 : ∀ (c : ℤ) (P : G), psiD8d φ a b (c • P) = c • psiD8d φ a b P := fun c P => by
    unfold psiD8d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm a c, mul_comm b c]
  have hnorm1 : ∀ P : G, psiD8d φ a b (psiD8 φ a b P) = l • P := fun P => by
    unfold psiD8d psiD8
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hcoeff : l • P = (a * a) • P + (b * (b * 2)) • P := by
      rw [← add_zsmul]; congr 1; dsimp only [l]; ring
    have hba : (b * a) • φ P = (a * b) • φ P := by rw [mul_comm]
    have hneg2 : (b * (b * -2)) • P = -((b * (b * 2)) • P) := by
      have : b * (b * -2) = -(b * (b * 2)) := by ring
      rw [this, neg_zsmul]
    rw [hcoeff, hba, hneg2]; abel
  have hnorm2 : ∀ P : G, psiD8 φ a b (psiD8d φ a b P) = l • P := fun P => by
    unfold psiD8 psiD8d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hcoeff : l • P = (a * a) • P + (b * (b * 2)) • P := by
      rw [← add_zsmul]; congr 1; dsimp only [l]; ring
    have hba : (b * a) • φ P = (a * b) • φ P := by rw [mul_comm]
    have hneg2 : (b * (b * -2)) • P = -((b * (b * 2)) • P) := by
      have : b * (b * -2) = -(b * (b * 2)) := by ring
      rw [this, neg_zsmul]
    rw [hcoeff, hba, hneg2]; abel
  have htr : ∀ P : G, psiD8 φ a b P + psiD8d φ a b P = (2 * a) • P := fun P => by
    unfold psiD8 psiD8d
    have h2a : (2 * a) • P = a • P + a • P := by rw [← add_zsmul]; congr 1; ring
    rw [h2a]; abel
  have hbez' : u * (2 * a) = 1 + v * l := by
    calc u * (2 * a) = (u * (2 * a) - v * l) + v * l := by ring
      _ = 1 + v * l := by rw [hbez]
  refine ⟨⟨hnorm, fun m => d8Pow_mul π k m, ?_, ?_⟩, fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_⟩
  · rw [h2k, ← d8Norm_mul]
    congr 1; unfold d8Mul d8Sub; apply Prod.ext <;> ring
  · rw [← hnorm]; unfold d8Norm d8Sub; ring
  · intro P hl
    have hsum : u • psiD8d φ a b P + u • psiD8 φ a b P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul, hbez', add_zsmul, one_zsmul]
      rw [mul_zsmul, hl, zsmul_zero, add_zero]
    have hk1 : psiD8 φ a b (u • psiD8d φ a b P) = 0 := by rw [hsmul1, hnorm2 P, hl, zsmul_zero]
    have hk2 : psiD8d φ a b (u • psiD8 φ a b P) = 0 := by rw [hsmul2, hnorm1 P, hl, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1l : l • Q1 = 0 := by
      rw [← hnorm1 Q1, hQ1]; unfold psiD8d; simp [zsmul_zero]
    have hQ2l : l • Q2 = 0 := by
      rw [← hnorm2 Q2, hQ2]; unfold psiD8; simp [zsmul_zero]
    have hd1 : psiD8d φ a b P = (2 * a) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psiD8 φ a b P = (2 * a) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul, hbez', add_zsmul, one_zsmul, mul_zsmul, hQ1l, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul, hbez', add_zsmul, one_zsmul, mul_zsmul, hQ2l, zsmul_zero, add_zero]

end B56E_1

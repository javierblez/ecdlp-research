import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B58E_2

def d11Mul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def d11Sub (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - y.1, x.2 - y.2)

def d11Norm (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2

def d11Pow (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => d11Mul (d11Pow z n) z

private theorem d11Mul_assoc (x y z : ℤ × ℤ) : d11Mul (d11Mul x y) z = d11Mul x (d11Mul y z) := by
  unfold d11Mul; apply Prod.ext <;> ring

private theorem d11Mul_one (z : ℤ × ℤ) : d11Mul z (1, 0) = z := by
  rcases z with ⟨a, b⟩; unfold d11Mul; apply Prod.ext <;> ring

private theorem d11One_mul (z : ℤ × ℤ) : d11Mul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; unfold d11Mul; apply Prod.ext <;> ring

private theorem d11Norm_mul (x y : ℤ × ℤ) : d11Norm (d11Mul x y) = d11Norm x * d11Norm y := by
  unfold d11Norm d11Mul; ring

private theorem d11Pow_add (z : ℤ × ℤ) (m n : ℕ) : d11Pow z (m + n) = d11Mul (d11Pow z m) (d11Pow z n) := by
  induction n with
  | zero => simp [d11Pow, d11Mul_one]
  | succ n ih => rw [← Nat.add_assoc, d11Pow, d11Pow, ih, d11Mul_assoc]

private theorem d11Pow_mul (z : ℤ × ℤ) (k m : ℕ) : d11Pow z (k * m) = d11Pow (d11Pow z k) m := by
  induction m with
  | zero => simp [d11Pow]
  | succ m ih => rw [Nat.mul_succ, d11Pow_add, d11Pow, ih]

private theorem d11Norm_pow (z : ℤ × ℤ) (k : ℕ) : d11Norm (d11Pow z k) = d11Norm z ^ k := by
  induction k with
  | zero => unfold d11Pow d11Norm; ring
  | succ k ih => rw [d11Pow, d11Norm_mul, ih, pow_succ]

def psiD11 {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (P : G) : G :=
  a • P + b • φ P

def psiD11d {G : Type*} [AddCommGroup G] (φ : G →+ G) (a b : ℤ) (P : G) : G :=
  (a + b) • P - b • φ P

/-- Universal Heegner `D = -11` (`ℤ[(1+√-11)/2]`, `j = -32768`) `F_{p^k}` Frobenius Tower (`∀ k : ℕ`) &
    Universal Split-Prime Torsion Decomposition `E[a^2 + a*b + 3*b^2] = ker(ψ) ⊕ ker(ψd)`. -/
theorem universal_heegner_d11_tower_and_torsion
    (π : ℤ × ℤ) (k : ℕ)
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = φ P - (3 : ℤ) • P)
    (a b u v : ℤ) (hbez : u * (2 * a + b) - v * (a ^ 2 + a * b + 3 * b ^ 2) = 1) :
    let z := d11Pow π k
    let p := d11Norm π
    let l := a ^ 2 + a * b + 3 * b ^ 2
    (d11Norm z = p ^ k ∧
      (∀ m : ℕ, d11Pow π (k * m) = d11Pow z m) ∧
      d11Norm (d11Sub (d11Pow π (2 * k)) (1, 0)) = d11Norm (d11Sub z (1, 0)) * d11Norm (d11Sub z (-1, 0)) ∧
      d11Norm (d11Sub z (1, 0)) + d11Norm (d11Sub z (-1, 0)) = 2 * (p ^ k + 1)) ∧
    (∀ P : G, psiD11d φ a b (psiD11 φ a b P) = l • P ∧
              psiD11 φ a b (psiD11d φ a b P) = l • P ∧
              psiD11 φ a b P + psiD11d φ a b P = (2 * a + b) • P) ∧
    (∀ P : G, l • P = 0 →
      let P1 := u • psiD11d φ a b P
      let P2 := u • psiD11 φ a b P
      P = P1 + P2 ∧ psiD11 φ a b P1 = 0 ∧ psiD11d φ a b P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psiD11 φ a b Q1 = 0 → psiD11d φ a b Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  dsimp only
  set z := d11Pow π k
  set l := a ^ 2 + a * b + 3 * b ^ 2
  have hnorm : d11Norm z = d11Norm π ^ k := d11Norm_pow π k
  have h2k : d11Pow π (2 * k) = d11Mul z z := by
    rw [mul_comm 2 k, d11Pow_mul]; simp only [d11Pow, d11One_mul]; rfl
  have hadd1 : ∀ P Q : G, psiD11 φ a b (P + Q) = psiD11 φ a b P + psiD11 φ a b Q := fun P Q => by
    unfold psiD11; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psiD11d φ a b (P + Q) = psiD11d φ a b P + psiD11d φ a b Q := fun P Q => by
    unfold psiD11d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (c : ℤ) (P : G), psiD11 φ a b (c • P) = c • psiD11 φ a b P := fun c P => by
    unfold psiD11; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm a c, mul_comm b c]
  have hsmul2 : ∀ (c : ℤ) (P : G), psiD11d φ a b (c • P) = c • psiD11d φ a b P := fun c P => by
    unfold psiD11d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                        mul_comm (a + b) c, mul_comm b c]
  have hnorm1 : ∀ P : G, psiD11d φ a b (psiD11 φ a b P) = l • P := fun P => by
    unfold psiD11d psiD11
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_sub, ← mul_zsmul]
    have hP : ((a + b) * a) • P + (b * (b * 3)) • P = l • P := by
      rw [← add_zsmul]; congr 1; dsimp only [l]; ring
    have hφ0 : ((a + b) * b) • φ P - (b * a) • φ P - (b * b) • φ P = 0 := by
      have h1 : ((a + b) * b - b * a - b * b) • φ P = ((a + b) * b) • φ P - (b * a) • φ P - (b * b) • φ P := by
        rw [sub_zsmul, sub_zsmul]; abel
      rw [← h1, show (a + b) * b - b * a - b * b = 0 by ring, zero_zsmul]
    calc ((a + b) * a) • P + ((a + b) * b) • φ P - ((b * a) • φ P + ((b * b) • φ P - (b * (b * 3)) • P))
        = (((a + b) * a) • P + (b * (b * 3)) • P) + (((a + b) * b) • φ P - (b * a) • φ P - (b * b) • φ P) := by abel
      _ = l • P := by rw [hP, hφ0, add_zero]
  have hnorm2 : ∀ P : G, psiD11 φ a b (psiD11d φ a b P) = l • P := fun P => by
    unfold psiD11 psiD11d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, ← mul_zsmul]
    have hP : (a * (a + b)) • P + (b * (b * 3)) • P = l • P := by
      rw [← add_zsmul]; congr 1; dsimp only [l]; ring
    have hφ0 : (b * (a + b)) • φ P - (a * b) • φ P - (b * b) • φ P = 0 := by
      have h1 : (b * (a + b) - a * b - b * b) • φ P = (b * (a + b)) • φ P - (a * b) • φ P - (b * b) • φ P := by
        rw [sub_zsmul, sub_zsmul]; abel
      rw [← h1, show b * (a + b) - a * b - b * b = 0 by ring, zero_zsmul]
    calc (a * (a + b)) • P - (a * b) • φ P + ((b * (a + b)) • φ P - ((b * b) • φ P - (b * (b * 3)) • P))
        = ((a * (a + b)) • P + (b * (b * 3)) • P) + ((b * (a + b)) • φ P - (a * b) • φ P - (b * b) • φ P) := by abel
      _ = l • P := by rw [hP, hφ0, add_zero]
  have htr : ∀ P : G, psiD11 φ a b P + psiD11d φ a b P = (2 * a + b) • P := fun P => by
    unfold psiD11 psiD11d
    have h2ab : (2 * a + b) • P = a • P + (a + b) • P := by rw [← add_zsmul]; congr 1; ring
    rw [h2ab]; abel
  have hbez' : u * (2 * a + b) = 1 + v * l := by
    calc u * (2 * a + b) = (u * (2 * a + b) - v * l) + v * l := by ring
      _ = 1 + v * l := by rw [hbez]
  refine ⟨⟨hnorm, fun m => d11Pow_mul π k m, ?_, ?_⟩, fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_⟩
  · rw [h2k, ← d11Norm_mul]
    congr 1; unfold d11Mul d11Sub; apply Prod.ext <;> ring
  · rw [← hnorm]; unfold d11Norm d11Sub; ring
  · intro P hl
    have hsum : u • psiD11d φ a b P + u • psiD11 φ a b P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul, hbez', add_zsmul, one_zsmul]
      rw [mul_zsmul, hl, zsmul_zero, add_zero]
    have hk1 : psiD11 φ a b (u • psiD11d φ a b P) = 0 := by rw [hsmul1, hnorm2 P, hl, zsmul_zero]
    have hk2 : psiD11d φ a b (u • psiD11 φ a b P) = 0 := by rw [hsmul2, hnorm1 P, hl, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1l : l • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psiD11d; simp [zsmul_zero]
    have hQ2l : l • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psiD11; simp [zsmul_zero]
    have hd1 : psiD11d φ a b P = (2 * a + b) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psiD11 φ a b P = (2 * a + b) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul, hbez', add_zsmul, one_zsmul, mul_zsmul, hQ1l, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul, hbez', add_zsmul, one_zsmul, mul_zsmul, hQ2l, zsmul_zero, add_zero]

end B58E_2

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace B35F_2

/-- Universal `j = 0` Supersingular (`p = 3*m + 2 ≡ 2 mod 3`) Cubing Bijection `x ↦ x^3` with
    Explicit Inverse `y ↦ y^(2*m+1)` & Unique `x`-per-`y` Point Correspondence on `y^2 = x^3 + b`
    (Algebraic Proof of `#E_b(F_p) = p + 1`, Frobenius Trace `t = 0`). -/
theorem j0_supersingular_cubing_bijection_and_unique_x {F : Type*} [Field F]
    (m : ℕ) (hfermat : ∀ x : F, x ^ (3 * m + 2) = x) :
    let k := 2 * m + 1
    (∀ x : F, (x ^ 3) ^ k = x ∧ (x ^ k) ^ 3 = x) ∧
    (∀ x1 x2 : F, x1 ^ 3 = x2 ^ 3 → x1 = x2) ∧
    (∀ b y : F, ∃! x : F, y ^ 2 = x ^ 3 + b) ∧
    (∀ b y x : F, y ^ 2 = x ^ 3 + b ↔ x = (y ^ 2 - b) ^ k) := by
  dsimp only
  have hcube_inv : ∀ x : F, (x ^ 3) ^ (2 * m + 1) = x := by
    intro x
    have hpow : (x ^ 3) ^ (2 * m + 1) = x ^ (3 * (2 * m + 1)) := (pow_mul x 3 (2 * m + 1)).symm
    rw [hpow]
    have hexp : 3 * (2 * m + 1) = (3 * m + 2) + (3 * m + 1) := by omega
    rw [hexp, pow_add, hfermat x]
    have hexp2 : 1 + (3 * m + 1) = 3 * m + 2 := by omega
    calc x * x ^ (3 * m + 1) = x ^ 1 * x ^ (3 * m + 1) := by rw [pow_one]
      _ = x ^ (1 + (3 * m + 1)) := (pow_add x 1 (3 * m + 1)).symm
      _ = x ^ (3 * m + 2) := by rw [hexp2]
      _ = x := hfermat x
  have hinv_cube : ∀ x : F, (x ^ (2 * m + 1)) ^ 3 = x := by
    intro x
    rw [← pow_mul, mul_comm, pow_mul, hcube_inv x]
  have hinj : ∀ x1 x2 : F, x1 ^ 3 = x2 ^ 3 → x1 = x2 := fun x1 x2 h => by
    calc x1 = (x1 ^ 3) ^ (2 * m + 1) := (hcube_inv x1).symm
      _ = (x2 ^ 3) ^ (2 * m + 1) := by rw [h]
      _ = x2 := hcube_inv x2
  have hiff : ∀ b y x : F, y ^ 2 = x ^ 3 + b ↔ x = (y ^ 2 - b) ^ (2 * m + 1) := by
    intro b y x
    constructor
    · intro h
      have hsub : y ^ 2 - b = x ^ 3 := by rw [h]; ring
      rw [hsub, hcube_inv x]
    · intro hx
      rw [hx, hinv_cube]; ring
  refine ⟨fun x => ⟨hcube_inv x, hinv_cube x⟩, hinj, ?_, hiff⟩
  intro b y
  refine ⟨(y ^ 2 - b) ^ (2 * m + 1), (hiff b y _).mpr rfl, fun x hx => (hiff b y x).mp hx⟩

end B35F_2

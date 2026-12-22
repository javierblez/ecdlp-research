import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B35F_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2
def eDvd (a b : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, b = eMul a q
def eIrred (π : ℤ × ℤ) : Prop :=
  1 < eNorm π ∧ ∀ d : ℤ × ℤ, eDvd d π → eNorm d = 1 ∨ eNorm d = eNorm π

def eProd : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (1, 0)
  | x :: xs => eMul x (eProd xs)

private lemma eMul_assoc (x y z : ℤ × ℤ) : eMul (eMul x y) z = eMul x (eMul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  unfold eMul; dsimp only; apply Prod.ext <;> ring

private lemma eMul_one_left (x : ℤ × ℤ) : eMul (1, 0) x = x := by
  rcases x with ⟨a, b⟩; unfold eMul; dsimp only; apply Prod.ext <;> ring

private lemma eMul_one_right (x : ℤ × ℤ) : eMul x (1, 0) = x := by
  rcases x with ⟨a, b⟩; unfold eMul; dsimp only; apply Prod.ext <;> ring

private lemma eNorm_mul (x y : ℤ × ℤ) : eNorm (eMul x y) = eNorm x * eNorm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; unfold eNorm eMul; dsimp only; ring

private lemma eNorm_nonneg (x : ℤ × ℤ) : 0 ≤ eNorm x := by
  rcases x with ⟨a, b⟩; unfold eNorm; dsimp only
  have h : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  nlinarith

private lemma eProd_append (L1 L2 : List (ℤ × ℤ)) :
    eProd (L1 ++ L2) = eMul (eProd L1) (eProd L2) := by
  induction L1 with
  | nil => simp [eProd, eMul_one_left]
  | cons x xs ih => simp only [List.cons_append, eProd, ih, eMul_assoc]

private lemma eNorm_eProd (L : List (ℤ × ℤ)) :
    eNorm (eProd L) = (L.map eNorm).prod := by
  induction L with
  | nil => simp [eProd, eNorm]
  | cons x xs ih => simp only [eProd, List.map_cons, List.prod_cons, eNorm_mul, ih]

/-- Eisenstein `ℤ[ω]` Norm-Descent Existence of Finite Irreducible Factorization & List Norm-Product
    Theorem (Noetherian Factorization-Existence Half of UFD in `End(E) = ℤ[ω]`). -/
theorem eisenstein_irreducible_factorization_exists :
    (∀ L1 L2 : List (ℤ × ℤ), eProd (L1 ++ L2) = eMul (eProd L1) (eProd L2)) ∧
    (∀ L : List (ℤ × ℤ), eNorm (eProd L) = (L.map eNorm).prod) ∧
    (∀ α : ℤ × ℤ, 1 < eNorm α →
      ∃ L : List (ℤ × ℤ), (∀ π ∈ L, eIrred π) ∧ eProd L = α ∧ eNorm α = (L.map eNorm).prod) := by
  refine ⟨eProd_append, eNorm_eProd, ?_⟩
  have hmain : ∀ (k : ℕ) (α : ℤ × ℤ), (eNorm α).toNat = k → 1 < eNorm α →
      ∃ L : List (ℤ × ℤ), (∀ π ∈ L, eIrred π) ∧ eProd L = α := by
    intro k
    refine Nat.strongRecOn k (fun k ih => ?_)
    intro α hk hgt
    by_cases hirr : eIrred α
    · refine ⟨[α], ?_, ?_⟩
      · intro π hπ; simp only [List.mem_singleton] at hπ; rw [hπ]; exact hirr
      · simp [eProd, eMul_one_right]
    · unfold eIrred at hirr
      have hreducible : ∃ d : ℤ × ℤ, eDvd d α ∧ eNorm d ≠ 1 ∧ eNorm d ≠ eNorm α := by
        by_contra hno
        apply hirr
        refine ⟨hgt, fun d hd => ?_⟩
        by_contra hneither
        exact hno ⟨d, hd, fun h1 => hneither (Or.inl h1), fun h2 => hneither (Or.inr h2)⟩
      rcases hreducible with ⟨d, ⟨q, hq⟩, hd1, hda⟩
      have hnm : eNorm α = eNorm d * eNorm q := by rw [hq, eNorm_mul]
      have hdn : 0 ≤ eNorm d := eNorm_nonneg d
      have hqn : 0 ≤ eNorm q := eNorm_nonneg q
      have hd_pos : 0 < eNorm d := by
        by_contra h0; have : eNorm d = 0 := by omega
        rw [this, zero_mul] at hnm; omega
      have hq_pos : 0 < eNorm q := by
        by_contra h0; have : eNorm q = 0 := by omega
        rw [this, mul_zero] at hnm; omega
      have hd_gt1 : 1 < eNorm d := by omega
      have hq_gt1 : 1 < eNorm q := by
        by_contra hle; have hq1 : eNorm q = 1 := by omega
        rw [hq1, mul_one] at hnm; exact hda hnm.symm
      have hd_lt : eNorm d < eNorm α := by nlinarith
      have hq_lt : eNorm q < eNorm α := by nlinarith
      rcases ih (eNorm d).toNat (by omega) d rfl hd_gt1 with ⟨Ld, hLd_irr, hLd_prod⟩
      rcases ih (eNorm q).toNat (by omega) q rfl hq_gt1 with ⟨Lq, hLq_irr, hLq_prod⟩
      refine ⟨Ld ++ Lq, ?_, ?_⟩
      · intro π hπ
        rcases List.mem_append.mp hπ with h1 | h2
        · exact hLd_irr π h1
        · exact hLq_irr π h2
      · rw [eProd_append, hLd_prod, hLq_prod, ← hq]
  intro α hgt
  rcases hmain (eNorm α).toNat α rfl hgt with ⟨L, hL1, hL2⟩
  exact ⟨L, hL1, hL2, by rw [← hL2, eNorm_eProd]⟩

end B35F_1

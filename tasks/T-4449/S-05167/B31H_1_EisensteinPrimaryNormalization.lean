import Mathlib.Tactic.Ring

namespace B31H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)
def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

def isUnit (u : ℤ × ℤ) : Prop :=
  u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u = (-1, -1) ∨ u = (1, 1)

def isPrimary (x : ℤ × ℤ) : Prop := x.1 % 3 = 2 ∧ x.2 % 3 = 0
def isSemiPrimary (x : ℤ × ℤ) : Prop := x.1 % 3 ≠ 0 ∧ x.2 % 3 = 0

/-- Eisenstein `ℤ[ω]` Cubic-Reciprocity Primary-Element Existence, Uniqueness & Closure Theorem. -/
theorem eisenstein_cubic_reciprocity_primary_normalization :
    (∀ α : ℤ × ℤ, eNorm α % 3 ≠ 0 →
      (∃ u : ℤ × ℤ, isUnit u ∧ isPrimary (eMul u α)) ∧
      (∀ u1 u2 : ℤ × ℤ, isUnit u1 → isUnit u2 →
        isPrimary (eMul u1 α) → isPrimary (eMul u2 α) → u1 = u2)) ∧
    (∀ α : ℤ × ℤ, isSemiPrimary α → eNorm α % 3 = 1) ∧
    (∀ α β : ℤ × ℤ, isSemiPrimary α → isSemiPrimary β →
      isSemiPrimary (eMul α β) ∧ isSemiPrimary (eConj α)) ∧
    (∀ α : ℤ × ℤ, isPrimary α → isPrimary (eConj α)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hn
    unfold eNorm at hn; dsimp only at hn
    have huniq : ∀ u1 u2 : ℤ × ℤ, isUnit u1 → isUnit u2 →
        isPrimary (eMul u1 (a, b)) → isPrimary (eMul u2 (a, b)) → u1 = u2 := by
      intro u1 u2 hu1 hu2 hp1 hp2
      set x := eMul u1 (a, b)
      have hv_unit : isUnit (eMul u2 (eConj u1)) := by
        rcases hu1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hu2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (unfold eMul eConj isUnit; dsimp only; simp)
      have hvx : eMul (eMul u2 (eConj u1)) x = eMul u2 (a, b) := by
        dsimp only [x]
        rcases hu1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rcases u2 with ⟨c, d⟩; unfold eMul eConj; dsimp only; apply Prod.ext <;> ring)
      have hv1 : eMul u2 (eConj u1) = (1, 0) := by
        have hpx : isPrimary x := hp1
        have hpvx : isPrimary (eMul (eMul u2 (eConj u1)) x) := by rw [hvx]; exact hp2
        rcases hv_unit with h | h | h | h | h | h
        · exact h
        · rw [h] at hpvx; unfold isPrimary at hpx hpvx; unfold eMul at hpvx; dsimp only at hpx hpvx; omega
        · rw [h] at hpvx; unfold isPrimary at hpx hpvx; unfold eMul at hpvx; dsimp only at hpx hpvx; omega
        · rw [h] at hpvx; unfold isPrimary at hpx hpvx; unfold eMul at hpvx; dsimp only at hpx hpvx; omega
        · rw [h] at hpvx; unfold isPrimary at hpx hpvx; unfold eMul at hpvx; dsimp only at hpx hpvx; omega
        · rw [h] at hpvx; unfold isPrimary at hpx hpvx; unfold eMul at hpvx; dsimp only at hpx hpvx; omega
      rcases hu1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hu2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold eMul eConj at hv1; dsimp only at hv1;
       first | rfl | (exfalso; have hf := congrArg Prod.fst hv1; have hs := congrArg Prod.snd hv1;
                      dsimp only at hf hs; omega))
    refine ⟨?_, huniq⟩
    have ha : ∃ qa, a = 3 * qa ∨ a = 3 * qa + 1 ∨ a = 3 * qa + 2 := ⟨a / 3, by omega⟩
    have hb : ∃ qb, b = 3 * qb ∨ b = 3 * qb + 1 ∨ b = 3 * qb + 2 := ⟨b / 3, by omega⟩
    rcases ha with ⟨qa, rfl | rfl | rfl⟩ <;> rcases hb with ⟨qb, rfl | rfl | rfl⟩
    · exfalso; apply hn
      have h : (3 * qa) ^ 2 - 3 * qa * (3 * qb) + (3 * qb) ^ 2 =
          3 * (3 * qa ^ 2 - 3 * qa * qb + 3 * qb ^ 2) := by ring
      rw [h]; omega
    · refine ⟨(1, 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ?_⟩
      unfold isPrimary eMul; dsimp only; constructor <;> omega
    · refine ⟨(-1, -1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      unfold isPrimary eMul; dsimp only; constructor <;> omega
    · refine ⟨(-1, 0), Or.inr (Or.inl rfl), ?_⟩
      unfold isPrimary eMul; dsimp only; constructor <;> omega
    · refine ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      unfold isPrimary eMul; dsimp only; constructor <;> omega
    · exfalso; apply hn
      have h : (3 * qa + 1) ^ 2 - (3 * qa + 1) * (3 * qb + 2) + (3 * qb + 2) ^ 2 =
          3 * (3 * qa ^ 2 - 3 * qa * qb + 3 * qb ^ 2 + 3 * qb + 1) := by ring
      rw [h]; omega
    · refine ⟨(1, 0), Or.inl rfl, ?_⟩
      unfold isPrimary eMul; dsimp only; constructor <;> omega
    · exfalso; apply hn
      have h : (3 * qa + 2) ^ 2 - (3 * qa + 2) * (3 * qb + 1) + (3 * qb + 1) ^ 2 =
          3 * (3 * qa ^ 2 - 3 * qa * qb + 3 * qb ^ 2 + 3 * qa + 1) := by ring
      rw [h]; omega
    · refine ⟨(0, -1), Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      unfold isPrimary eMul; dsimp only; constructor <;> omega
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    unfold eNorm; dsimp only
    have ha' : ∃ qa, a = 3 * qa + 1 ∨ a = 3 * qa + 2 := ⟨a / 3, by omega⟩
    have hb' : ∃ qb, b = 3 * qb := ⟨b / 3, by omega⟩
    rcases ha' with ⟨qa, rfl | rfl⟩ <;> rcases hb' with ⟨qb, rfl⟩
    · have h : (3 * qa + 1) ^ 2 - (3 * qa + 1) * (3 * qb) + (3 * qb) ^ 2 =
          3 * (3 * qa ^ 2 + 2 * qa - 3 * qa * qb - qb + 3 * qb ^ 2) + 1 := by ring
      rw [h]; omega
    · have h : (3 * qa + 2) ^ 2 - (3 * qa + 2) * (3 * qb) + (3 * qb) ^ 2 =
          3 * (3 * qa ^ 2 + 4 * qa - 3 * qa * qb - 2 * qb + 3 * qb ^ 2 + 1) + 1 := by ring
      rw [h]; omega
  · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨ha, hb⟩ ⟨hc, hd⟩
    have ha' : ∃ qa, a = 3 * qa + 1 ∨ a = 3 * qa + 2 := ⟨a / 3, by omega⟩
    have hb' : ∃ qb, b = 3 * qb := ⟨b / 3, by omega⟩
    have hc' : ∃ qc, c = 3 * qc + 1 ∨ c = 3 * qc + 2 := ⟨c / 3, by omega⟩
    have hd' : ∃ qd, d = 3 * qd := ⟨d / 3, by omega⟩
    rcases ha' with ⟨qa, rfl | rfl⟩ <;> rcases hb' with ⟨qb, rfl⟩ <;>
    rcases hc' with ⟨qc, rfl | rfl⟩ <;> rcases hd' with ⟨qd, rfl⟩ <;>
    (unfold isSemiPrimary eMul eConj; dsimp only; refine ⟨⟨?_, ?_⟩, ⟨by omega, by omega⟩⟩)
    · have h : (3 * qa + 1) * (3 * qc + 1) - 3 * qb * (3 * qd) =
          3 * (3 * qa * qc + qa + qc - 3 * qb * qd) + 1 := by ring
      rw [h]; omega
    · have h : (3 * qa + 1) * (3 * qd) + 3 * qb * (3 * qc + 1) - 3 * qb * (3 * qd) =
          3 * ((3 * qa + 1) * qd + qb * (3 * qc + 1) - 3 * qb * qd) := by ring
      rw [h]; omega
    · have h : (3 * qa + 1) * (3 * qc + 2) - 3 * qb * (3 * qd) =
          3 * (3 * qa * qc + 2 * qa + qc - 3 * qb * qd) + 2 := by ring
      rw [h]; omega
    · have h : (3 * qa + 1) * (3 * qd) + 3 * qb * (3 * qc + 2) - 3 * qb * (3 * qd) =
          3 * ((3 * qa + 1) * qd + qb * (3 * qc + 2) - 3 * qb * qd) := by ring
      rw [h]; omega
    · have h : (3 * qa + 2) * (3 * qc + 1) - 3 * qb * (3 * qd) =
          3 * (3 * qa * qc + qa + 2 * qc - 3 * qb * qd) + 2 := by ring
      rw [h]; omega
    · have h : (3 * qa + 2) * (3 * qd) + 3 * qb * (3 * qc + 1) - 3 * qb * (3 * qd) =
          3 * ((3 * qa + 2) * qd + qb * (3 * qc + 1) - 3 * qb * qd) := by ring
      rw [h]; omega
    · have h : (3 * qa + 2) * (3 * qc + 2) - 3 * qb * (3 * qd) =
          3 * (3 * qa * qc + 2 * qa + 2 * qc - 3 * qb * qd + 1) + 1 := by ring
      rw [h]; omega
    · have h : (3 * qa + 2) * (3 * qd) + 3 * qb * (3 * qc + 2) - 3 * qb * (3 * qd) =
          3 * ((3 * qa + 2) * qd + qb * (3 * qc + 2) - 3 * qb * qd) := by ring
      rw [h]; omega
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    unfold isPrimary eConj; dsimp only; constructor <;> omega

end B31H_1

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B59E_1

def d7Mul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def d7Norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.1 * z.2 + 2 * z.2 ^ 2
def d7IsUnit (z : ℤ × ℤ) : Prop := d7Norm z = 1
def d7Irred (z : ℤ × ℤ) : Prop := 1 < d7Norm z ∧ ∀ x y : ℤ × ℤ, z = d7Mul x y → d7IsUnit x ∨ d7IsUnit y

def d7Prod : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (1, 0)
  | q :: qs => d7Mul q (d7Prod qs)

private theorem d7Mul_assoc (x y z : ℤ × ℤ) : d7Mul (d7Mul x y) z = d7Mul x (d7Mul y z) := by
  unfold d7Mul; apply Prod.ext <;> ring

private theorem d7One_mul (z : ℤ × ℤ) : d7Mul (1, 0) z = z := by
  rcases z with ⟨a, b⟩; unfold d7Mul; apply Prod.ext <;> ring

private theorem d7Norm_mul (x y : ℤ × ℤ) : d7Norm (d7Mul x y) = d7Norm x * d7Norm y := by
  unfold d7Norm d7Mul; ring

private theorem d7Norm_nonneg (z : ℤ × ℤ) : 0 ≤ d7Norm z := by
  unfold d7Norm; nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2]

private theorem d7Prod_append (L1 L2 : List (ℤ × ℤ)) :
    d7Prod (L1 ++ L2) = d7Mul (d7Prod L1) (d7Prod L2) := by
  induction L1 with
  | nil => simp [d7Prod, d7One_mul]
  | cons q qs ih => simp only [List.cons_append, d7Prod, ih, d7Mul_assoc]

private theorem d7Norm_d7Prod (L : List (ℤ × ℤ)) :
    d7Norm (d7Prod L) = (L.map d7Norm).prod := by
  induction L with
  | nil => unfold d7Prod d7Norm; simp
  | cons q qs ih => simp only [d7Prod, List.map_cons, List.prod_cons, d7Norm_mul, ih]

/-- Heegner `D = -7` (`j = -3375`) CM Ring `ℤ[(1+√-7)/2]` Complete Irreducible Factorization Existence &
    Norm-Product Conservation Theorem (via `Nat.strongRecOn`). -/
theorem heegner_d7_irreducible_factorization_existence :
    (∀ L : List (ℤ × ℤ), d7Norm (d7Prod L) = (L.map d7Norm).prod) ∧
    (∀ z : ℤ × ℤ, Nat.Prime (d7Norm z).toNat → d7Irred z) ∧
    (∀ z : ℤ × ℤ, 1 < d7Norm z →
      ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, d7Irred q) ∧ z = d7Prod L ∧ d7Norm z = (L.map d7Norm).prod) := by
  refine ⟨d7Norm_d7Prod, ?_, ?_⟩
  · intro z hp
    have hnn := d7Norm_nonneg z
    have hgt1 : 1 < d7Norm z := by
      have hp1 : 1 < (d7Norm z).toNat := hp.one_lt
      omega
    refine ⟨hgt1, fun x y hxy => ?_⟩
    have hnx := d7Norm_nonneg x
    have hny := d7Norm_nonneg y
    have hprod : d7Norm z = d7Norm x * d7Norm y := by rw [hxy, d7Norm_mul]
    have hnat : (d7Norm z).toNat = (d7Norm x).toNat * (d7Norm y).toNat := by
      have hx : ((d7Norm x).toNat : ℤ) = d7Norm x := Int.toNat_of_nonneg hnx
      have hy : ((d7Norm y).toNat : ℤ) = d7Norm y := Int.toNat_of_nonneg hny
      have hz : ((d7Norm z).toNat : ℤ) = d7Norm z := Int.toNat_of_nonneg hnn
      have hcast : ((d7Norm z).toNat : ℤ) = (((d7Norm x).toNat * (d7Norm y).toNat : ℕ) : ℤ) := by
        push_cast; rw [hx, hy, hz]; exact hprod
      exact Int.ofNat.inj hcast
    have hdvd : (d7Norm x).toNat ∣ (d7Norm z).toNat := ⟨(d7Norm y).toNat, hnat⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with hx1 | hxz
    · left; unfold d7IsUnit; omega
    · right
      have hy1 : (d7Norm y).toNat = 1 := by
        have hpos : 0 < (d7Norm z).toNat := hp.pos
        rw [hxz] at hnat
        exact Nat.eq_of_mul_eq_mul_left hpos (by omega)
      unfold d7IsUnit; omega
  · have haux : ∀ m : ℕ, ∀ z : ℤ × ℤ, (d7Norm z).toNat = m → 1 < d7Norm z →
        ∃ L : List (ℤ × ℤ), L ≠ [] ∧ (∀ q ∈ L, d7Irred q) ∧ z = d7Prod L ∧ d7Norm z = (L.map d7Norm).prod := by
      intro m
      refine Nat.strongRecOn m (fun m ih z hm hgt1 => ?_)
      by_cases hir : d7Irred z
      · refine ⟨[z], by simp, ?_, ?_, ?_⟩
        · intro q hq; simp at hq; rw [hq]; exact hir
        · rcases z with ⟨a, b⟩; simp [d7Prod, d7Mul]
        · simp
      · have hcomp : ∃ x y : ℤ × ℤ, z = d7Mul x y ∧ ¬ d7IsUnit x ∧ ¬ d7IsUnit y := by
          by_contra hno
          apply hir
          refine ⟨hgt1, fun x y hxy => ?_⟩
          by_contra hnot
          exact hno ⟨x, y, hxy, fun hx => hnot (Or.inl hx), fun hy => hnot (Or.inr hy)⟩
        obtain ⟨x, y, hxy, hxnu, hynu⟩ := hcomp
        have hprod : d7Norm z = d7Norm x * d7Norm y := by rw [hxy, d7Norm_mul]
        have hnx := d7Norm_nonneg x
        have hny := d7Norm_nonneg y
        have hx0 : d7Norm x ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; omega
        have hy0 : d7Norm y ≠ 0 := by intro h0; rw [h0, mul_zero] at hprod; omega
        unfold d7IsUnit at hxnu hynu
        have hxgt : 1 < d7Norm x := by omega
        have hygt : 1 < d7Norm y := by omega
        have hxlt_z : d7Norm x < d7Norm z := by nlinarith
        have hylt_z : d7Norm y < d7Norm z := by nlinarith
        have hxlt : (d7Norm x).toNat < m := by omega
        have hylt : (d7Norm y).toNat < m := by omega
        obtain ⟨Lx, hLxne, hLxir, hLxprod, _⟩ := ih (d7Norm x).toNat hxlt x rfl hxgt
        obtain ⟨Ly, _, hLyir, hLyprod, _⟩ := ih (d7Norm y).toNat hylt y rfl hygt
        have hprod_eq : z = d7Prod (Lx ++ Ly) := by rw [d7Prod_append, ← hLxprod, ← hLyprod, hxy]
        refine ⟨Lx ++ Ly, ?_, ?_, hprod_eq, ?_⟩
        · intro hnil; exact hLxne (List.append_eq_nil_iff.mp hnil).1
        · intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hLxir q h1
          · exact hLyir q h2
        · rw [hprod_eq, d7Norm_d7Prod]
    intro z hgt1
    exact haux (d7Norm z).toNat z rfl hgt1

end B59E_1

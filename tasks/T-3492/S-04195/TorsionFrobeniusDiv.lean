import Mathlib.Tactic

/-!
# Torsion Subgroups, Exact `#E(F_p) ∣ #E(F_{p^k})` Divisibility, and Lucas Trace Recurrence (D-05)

Original Lean 4 + Mathlib formalization of the finite-group torsion laws and
Weil-Frobenius divisibility identities for elliptic curves over finite fields:

1. `torsion_addSubgroup`: for any `AddCommGroup G` and `n : ℕ`, the `n`-torsion
   set `{x : G | n • x = 0}` forms an `AddSubgroup G` (hence its cardinality divides
   `Fintype.card G` by Lagrange's theorem).
2. `torsion_coprime_trivial`: if `Nat.Coprime n (Fintype.card G)`, then `n • x = 0 → x = 0`.
3. `torsion_gcd_kills`: if `m • x = 0` and `n • x = 0`, then `Nat.gcd m n • x = 0`.
4. `frobenius_card_factor`: over any `CommRing R`, with `t = α + β` and `p = α * β`,
   `(p + 1 - t) = (1 - α) * (1 - β)` and `p^k + 1 - (α^k + β^k) = (1 - α^k) * (1 - β^k)`.
5. `frobenius_card_fp_dvd_fpk`: over any `CommRing R`, for every `k : ℕ`,
   `(1 - α) * (1 - β) ∣ (1 - α ^ k) * (1 - β ^ k)` (algebraic proof that
   `#E(F_p) ∣ #E(F_{p^k})` for all extensions `k`).
6. `lucas_trace_closed_form`: the Lucas recurrence `t_0 = 2`, `t_1 = α + β`,
   `t_{k+2} = (α + β) * t_{k+1} - (α * β) * t_k` equals `α^k + β^k` for every `k : ℕ`.
-/

namespace TorsionFrobeniusDiv

/-- **1. The `n`-torsion subgroup `G[n]`** of any additive commutative group. -/
def torsionSubgroup (G : Type*) [AddCommGroup G] (n : ℕ) : AddSubgroup G where
  carrier := {x : G | n • x = 0}
  zero_mem' := smul_zero n
  add_mem' := fun {a b} ha hb => by change n • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha => by change n • (-a) = 0; rw [smul_neg, ha, neg_zero]

/-- Lagrange corollary: `|G[n]| ∣ |G|` for any finite `AddCommGroup G`. -/
theorem torsion_card_dvd {G : Type*} [AddCommGroup G] [Fintype G] (n : ℕ)
    [Fintype (torsionSubgroup G n)] :
    Fintype.card (torsionSubgroup G n) ∣ Fintype.card G := by
  have h := AddSubgroup.card_addSubgroup_dvd_card (torsionSubgroup G n)
  simpa [Nat.card_eq_fintype_card] using h

/-- **2. Coprime torsion is trivial**: `gcd(n, |G|) = 1 ∧ n • x = 0 → x = 0`. -/
theorem torsion_coprime_trivial {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (hcop : Nat.Coprime n (Fintype.card G)) {x : G} (hx : n • x = 0) :
    x = 0 := by
  have h1 : addOrderOf x ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  have h2 : addOrderOf x ∣ Fintype.card G := addOrderOf_dvd_card
  have h3 : addOrderOf x ∣ Nat.gcd n (Fintype.card G) := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one] at h3
  have h1x : addOrderOf x = 1 := Nat.eq_one_of_dvd_one h3
  have hzero : addOrderOf x • x = 0 := addOrderOf_nsmul_eq_zero (x := x)
  rw [h1x, one_smul] at hzero
  exact hzero

/-- **3. Torsion gcd law**: `m • x = 0 ∧ n • x = 0 → gcd(m, n) • x = 0`. -/
theorem torsion_gcd_kills {G : Type*} [AddCommGroup G] {m n : ℕ} {x : G}
    (hm : m • x = 0) (hn : n • x = 0) :
    Nat.gcd m n • x = 0 := by
  have h1 : addOrderOf x ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm
  have h2 : addOrderOf x ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd h1 h2)

/-- **4. Frobenius eigenvalue factorization of `#E(F_{p^k})`** over any `CommRing R`. -/
theorem frobenius_card_factor {R : Type*} [CommRing R] (α β : R) (k : ℕ) :
    (α * β) ^ k + 1 - (α ^ k + β ^ k) = (1 - α ^ k) * (1 - β ^ k) := by
  rw [mul_pow]; ring

/-- **5. Exact divisibility `#E(F_p) ∣ #E(F_{p^k})`** in algebraic Frobenius form. -/
theorem frobenius_card_fp_dvd_fpk {R : Type*} [CommRing R] (α β : R) (k : ℕ) :
    (1 - α) * (1 - β) ∣ (1 - α ^ k) * (1 - β ^ k) := by
  have hdvd : ∀ x : R, (1 - x) ∣ (1 - x ^ k) := fun x => by
    refine ⟨∑ i ∈ Finset.range k, x ^ i, ?_⟩
    calc 1 - x ^ k = -(x ^ k - 1) := by ring
      _ = -((∑ i ∈ Finset.range k, x ^ i) * (x - 1)) := by rw [geom_sum_mul x k]
      _ = (1 - x) * ∑ i ∈ Finset.range k, x ^ i := by ring
  exact mul_dvd_mul (hdvd α) (hdvd β)

/-- Lucas trace sequence associated to Frobenius eigenvalues `(α, β)`. -/
def lucasTrace {R : Type*} [CommRing R] (t p : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | k + 2 => t * lucasTrace t p (k + 1) - p * lucasTrace t p k

/-- **6. Closed form of the Lucas trace recurrence**: `lucasTrace (α+β) (α*β) k = α^k + β^k`. -/
theorem lucas_trace_closed_form {R : Type*} [CommRing R] (α β : R) :
    ∀ k : ℕ, lucasTrace (α + β) (α * β) k = α ^ k + β ^ k
  | 0 => by simp [lucasTrace]; ring
  | 1 => by simp [lucasTrace]
  | k + 2 => by
    simp only [lucasTrace]
    rw [lucas_trace_closed_form α β (k + 1), lucas_trace_closed_form α β k]
    ring

end TorsionFrobeniusDiv

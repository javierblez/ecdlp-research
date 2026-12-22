import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
j = 1728 torsion facts for the inert prime 191.
A Gaussian endomorphism satisfies phi^2 = -1. Because 191 ≡ 3 mod 4,
the norm a^2 + b^2 is zero-free, so E[191] is irreducible over Z[i].
-/

lemma prime_191 : Nat.Prime 191 := by
  norm_num

instance : Fact (Nat.Prime 191) := ⟨prime_191⟩

/-- `-1` is not a square in `ZMod 191`, because `191 ≡ 3 mod 4`. -/
lemma neg_one_not_square_191 : ∀ x : ZMod 191, x ^ 2 ≠ -1 := by
  intro x hx
  have hmod : 191 % 4 = 3 := by norm_num
  have hiff := ZMod.exists_sq_eq_neg_one_iff (p := 191)
  have hs : IsSquare (-1 : ZMod 191) := ⟨x, by rw [← hx, pow_two]⟩
  exact (hiff.mp hs) hmod

/-- A sum of two squares vanishes in `ZMod 191` only when both summands vanish. -/
lemma sum_sq_eq_zero_191 (a b : ZMod 191) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ^ 2 = 0 := by simpa using h
    exact ⟨eq_zero_of_pow_eq_zero ha, rfl⟩
  · have hsq : (a * b⁻¹) ^ 2 = -1 := by
      have : a ^ 2 = -b ^ 2 := eq_neg_of_add_eq_zero_left h
      calc
        (a * b⁻¹) ^ 2 = a ^ 2 * (b⁻¹) ^ 2 := by ring
        _ = (-b ^ 2) * (b⁻¹) ^ 2 := by rw [this]
        _ = -((b * b⁻¹) ^ 2) := by ring
        _ = -1 := by simp [mul_inv_cancel₀ hb]
    exact (neg_one_not_square_191 (a * b⁻¹) hsq).elim

/-- Integer form of the zero-free norm: `191 ∣ a^2 + b^2` forces `191 ∣ a` and `191 ∣ b`. -/
lemma j1728_norm_zero_free_191 (a b : ℤ) (h : (191 : ℤ) ∣ a ^ 2 + b ^ 2) :
    (191 : ℤ) ∣ a ∧ (191 : ℤ) ∣ b := by
  have hz : (a : ZMod 191) ^ 2 + (b : ZMod 191) ^ 2 = 0 := by
    have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 191) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 191).2 h
    simpa using hcast
  have hab := sum_sq_eq_zero_191 (a : ZMod 191) (b : ZMod 191) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 191).1 hab.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 191).1 hab.2⟩

/-- A nonzero point killed by the prime 191 has order exactly 191. -/
lemma order_191_of_torsion {G : Type*} [AddCommGroup G] (P : G)
    (hP : P ≠ 0) (htors : (191 : ℤ) • P = 0) (k : ℤ) :
    k • P = 0 ↔ (191 : ℤ) ∣ k := by
  constructor
  · intro hk
    by_contra hnd
    have hgcd : Int.gcd k 191 = 1 := by
      have hdivZ : ((Int.gcd k 191 : ℕ) : ℤ) ∣ (191 : ℤ) := Int.gcd_dvd_right k 191
      have hdiv : Int.gcd k 191 ∣ 191 := Int.natCast_dvd_natCast.mp hdivZ
      have hcases : Int.gcd k 191 = 1 ∨ Int.gcd k 191 = 191 :=
        (Nat.dvd_prime prime_191).1 hdiv
      cases hcases with
      | inl h1 => exact h1
      | inr h191 =>
        have : (191 : ℤ) ∣ k := by
          have hkdiv : ((Int.gcd k 191 : ℕ) : ℤ) ∣ k := Int.gcd_dvd_left k 191
          simpa [h191] using hkdiv
        exact (hnd this).elim
    have hbez := Int.gcd_eq_gcd_ab k 191
    have hP1 : (1 : ℤ) • P = 0 := by
      have hsum : (k * Int.gcdA k 191 + (191 : ℤ) * Int.gcdB k 191) • P = 0 := by
        have hk' : Int.gcdA k 191 • (k • P) = 0 := by rw [hk, smul_zero]
        have ht' : Int.gcdB k 191 • ((191 : ℤ) • P) = 0 := by rw [htors, smul_zero]
        calc
          (k * Int.gcdA k 191 + (191 : ℤ) * Int.gcdB k 191) • P
              = (k * Int.gcdA k 191) • P + ((191 : ℤ) * Int.gcdB k 191) • P := by
                rw [add_smul]
          _ = Int.gcdA k 191 • (k • P) + Int.gcdB k 191 • ((191 : ℤ) • P) := by
                rw [mul_comm k, mul_smul, mul_comm (191 : ℤ), mul_smul]
          _ = 0 := by rw [hk', ht', add_zero]
      have hgcd1 : ((Int.gcd k 191 : ℕ) : ℤ) = 1 := by simp [hgcd]
      rw [← hgcd1, hbez]
      exact hsum
    exact hP (by simpa using hP1)
  · intro hdvd
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, mul_comm, mul_smul, htors, smul_zero]

/-- `Z[i]`-irreducibility of a nonzero 191-torsion point under `phi^2 = -1`. -/
theorem j1728_zi_irreducible_191 {G : Type*} [AddCommGroup G]
    (phi : G → G)
    (hphi_add : ∀ X Y : G, phi (X + Y) = phi X + phi Y)
    (hphi_smul : ∀ (n : ℤ) (X : G), phi (n • X) = n • phi X)
    (hphi_sq : ∀ X : G, phi (phi X) = -X)
    (htors : ∀ X : G, (191 : ℤ) • X = 0)
    (P : G) (hP : P ≠ 0) (a b : ℤ) :
    a • P + b • phi P = 0 ↔ (191 : ℤ) ∣ a ∧ (191 : ℤ) ∣ b := by
  constructor
  · intro hrel
    have hphi0 : phi 0 = 0 := by
      have h := hphi_add 0 0
      simpa using h
    have hphi_rel : a • phi P + b • (-P) = 0 := by
      have h := congrArg phi hrel
      rw [hphi_add, hphi_smul, hphi_smul, hphi_sq, hphi0] at h
      simpa using h
    have hcomb : (a ^ 2 + b ^ 2) • P = 0 := by
      have h1 : a • (a • P + b • phi P) = 0 := by rw [hrel]; simp
      have h2 : b • (b • P - a • phi P) = 0 := by
        have hneg : b • P - a • phi P = 0 := by
          have hnegated := congrArg Neg.neg hphi_rel
          -- hphi_rel says a • phi P - b • P = 0, so the negation is b • P - a • phi P = 0.
          have hrew : -(a • phi P + b • (-P)) = b • P - a • phi P := by
            simp [sub_eq_add_neg]
          rw [← hrew]
          simpa using hnegated
        rw [hneg]
        simp
      have hsum :
          a • (a • P + b • phi P) + b • (b • P - a • phi P) = 0 := by
        rw [h1, h2]
        simp
      have hcross : (a * b) • phi P + (-(b * a)) • phi P = 0 := by
        rw [mul_comm b a, ← add_smul]
        simp
      have hexpand :
          a • (a • P + b • phi P) + b • (b • P - a • phi P) =
            (a ^ 2 + b ^ 2) • P := by
        calc
          a • (a • P + b • phi P) + b • (b • P - a • phi P)
              = (a • (a • P) + a • (b • phi P)) +
                  (b • (b • P) + b • (-(a • phi P))) := by
                rw [smul_add, sub_eq_add_neg, smul_add, smul_neg]
          _ = ((a * a) • P + (a * b) • phi P) +
                  ((b * b) • P + (-(b * a)) • phi P) := by
                simp [mul_smul, smul_neg]
          _ = ((a * a) • P + (b * b) • P) +
                  ((a * b) • phi P + (-(b * a)) • phi P) := by
                abel
          _ = (a * a + b * b) • P := by
                rw [hcross, add_zero, ← add_smul]
          _ = (a ^ 2 + b ^ 2) • P := by
                simp [pow_two]
      rw [← hexpand]
      exact hsum
    have hdvd : (191 : ℤ) ∣ a ^ 2 + b ^ 2 :=
      (order_191_of_torsion P hP (htors P) (a ^ 2 + b ^ 2)).1 hcomb
    exact j1728_norm_zero_free_191 a b hdvd
  · intro ⟨ha, hb⟩
    have ha0 : a • P = 0 := (order_191_of_torsion P hP (htors P) a).2 ha
    have hphiP : phi P ≠ 0 := by
      intro hz
      have hphi0 : phi 0 = 0 := by
        have h := hphi_add 0 0
        simpa using h
      have : -P = 0 := by
        rw [← hphi_sq P, hz, hphi0]
      exact hP (neg_eq_zero.mp this)
    have hb0 : b • phi P = 0 :=
      (order_191_of_torsion (phi P) hphiP (htors (phi P)) b).2 hb
    rw [ha0, hb0]
    simp

/-- No nonzero 191-torsion point is an eigenvector of `phi`. -/
theorem j1728_no_phi_eigenvector_191 {G : Type*} [AddCommGroup G]
    (phi : G → G)
    (hphi_add : ∀ X Y : G, phi (X + Y) = phi X + phi Y)
    (hphi_smul : ∀ (n : ℤ) (X : G), phi (n • X) = n • phi X)
    (hphi_sq : ∀ X : G, phi (phi X) = -X)
    (htors : ∀ X : G, (191 : ℤ) • X = 0)
    (P : G) (hP : P ≠ 0) :
    ¬ ∃ lam : ℤ, phi P = lam • P := by
  intro ⟨lam, hlam⟩
  have hrel : (-lam) • P + (1 : ℤ) • phi P = 0 := by
    rw [hlam]
    simp
  have hdvd := (j1728_zi_irreducible_191 phi hphi_add hphi_smul hphi_sq htors P hP
    (-lam) 1).1 (by simpa using hrel)
  have : (191 : ℤ) ∣ 1 := hdvd.2
  norm_num at this

/-- The four points `P`, `phi P`, `-P`, and `-phi P` are pairwise distinct. -/
theorem j1728_g4_orbit_free_191 {G : Type*} [AddCommGroup G]
    (phi : G → G)
    (hphi_add : ∀ X Y : G, phi (X + Y) = phi X + phi Y)
    (hphi_smul : ∀ (n : ℤ) (X : G), phi (n • X) = n • phi X)
    (hphi_sq : ∀ X : G, phi (phi X) = -X)
    (htors : ∀ X : G, (191 : ℤ) • X = 0)
    (P : G) (hP : P ≠ 0) :
    P ≠ phi P ∧ P ≠ -P ∧ P ≠ -phi P ∧
      phi P ≠ -P ∧ phi P ≠ -phi P ∧ -P ≠ -phi P := by
  have hno := j1728_no_phi_eigenvector_191 phi hphi_add hphi_smul hphi_sq htors P hP
  have hne_neg : P ≠ -P := by
    intro h
    have h2 : (2 : ℤ) • P = 0 := by
      have hsum : P + P = 0 := by
        calc
          P + P = P + -P := by rw [← h]
          _ = 0 := by simp
      simpa [two_zsmul] using hsum
    have : (191 : ℤ) ∣ 2 := (order_191_of_torsion P hP (htors P) 2).1 h2
    norm_num at this
  have hphiP : phi P ≠ 0 := by
    intro hz
    have hphi0 : phi 0 = 0 := by
      have := hphi_add 0 0
      simpa using this
    have : -P = 0 := by rw [← hphi_sq P, hz, hphi0]
    exact hP (neg_eq_zero.mp this)
  have hne_phi : P ≠ phi P := by
    intro h
    exact hno ⟨1, by simpa using h.symm⟩
  have hne_neg_phi : P ≠ -phi P := by
    intro h
    have : phi P = (-1 : ℤ) • P := by
      have := congrArg Neg.neg h
      -- h : P = -phi P, so -P = phi P
      simpa using this.symm
    exact hno ⟨-1, this⟩
  have hphi_ne_neg : phi P ≠ -P := by
    intro h
    have : phi P = (-1 : ℤ) • P := by simpa using h
    exact hno ⟨-1, this⟩
  have hphi_ne_neg_phi : phi P ≠ -phi P := by
    intro h
    have : phi P ≠ -phi P := by
      intro heq
      have h2 : (2 : ℤ) • phi P = 0 := by
        have hsum : phi P + phi P = 0 := by
          calc
            phi P + phi P = phi P + -phi P := by rw [← heq]
            _ = 0 := by simp
        simpa [two_zsmul] using hsum
      have : (191 : ℤ) ∣ 2 :=
        (order_191_of_torsion (phi P) hphiP (htors (phi P)) 2).1 h2
      norm_num at this
    exact this h
  have hneg_ne : -P ≠ -phi P := by
    intro h
    have : P = phi P := neg_injective h
    exact hne_phi this
  exact ⟨hne_phi, hne_neg, hne_neg_phi, hphi_ne_neg, hphi_ne_neg_phi, hneg_ne⟩

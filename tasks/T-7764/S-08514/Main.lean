import Mathlib

open scoped Function

namespace ECDLP.R983

/-- Cofactor projection order: if `addOrderOf P = N` and `m > 0` divides `N`,
then projecting by `N / m` gives an element of exact order `m`. -/
theorem cofactor_projection_order {G : Type*} [AddCommGroup G] {N m : ℕ}
    (P : G) (hP : addOrderOf P = N) (_hm : 0 < m) (hdvd : m ∣ N) (hN : 0 < N) :
    addOrderOf ((N / m) • P) = m := by
  let c := N / m
  have hmc : m * c = N := Nat.mul_div_cancel' hdvd
  have hcpos : 0 < c := Nat.pos_of_ne_zero (by
    intro hc0
    rw [hc0, Nat.mul_zero] at hmc
    omega)
  have hS_zero : m • ((N / m) • P) = 0 := by
    change m • (c • P) = 0
    rw [smul_smul, hmc, ← hP, addOrderOf_nsmul_eq_zero]
  have hdvd1 : addOrderOf ((N / m) • P) ∣ m :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr hS_zero
  have hm_dvd : m ∣ addOrderOf ((N / m) • P) := by
    let d := addOrderOf ((N / m) • P)
    have hd_zero : d • (c • P) = 0 := by
      dsimp [d, c]
      exact addOrderOf_nsmul_eq_zero _
    have hd_zero' : (d * c) • P = 0 := by
      rwa [smul_smul] at hd_zero
    have hdiv : N ∣ d * c := by
      have := (addOrderOf_dvd_iff_nsmul_eq_zero (x := P)).mpr hd_zero'
      rwa [hP] at this
    have hdiv' : m * c ∣ d * c := by
      simpa [hmc] using hdiv
    exact Nat.dvd_of_mul_dvd_mul_right hcpos hdiv'
  exact Nat.dvd_antisymm hdvd1 hm_dvd

/-- Exact projection formula:
`(N/m) • (k•P) = (k % m) • ((N/m)•P)`. -/
theorem cofactor_projection_mod {G : Type*} [AddCommGroup G] {N m : ℕ}
    (P : G) (hP : addOrderOf P = N) (_hm : 0 < m) (hdvd : m ∣ N)
    (_hN : 0 < N) (k : ℕ) :
    (N / m) • (k • P) = (k % m) • ((N / m) • P) := by
  let c := N / m
  have hmc : m * c = N := Nat.mul_div_cancel' hdvd
  have hk : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  have hcoeff : c * k = N * (k / m) + c * (k % m) := by
    conv_lhs => rw [hk]
    have hcm : c * m = N := by rw [Nat.mul_comm, hmc]
    calc
      c * (m * (k / m) + k % m)
          = (c * m) * (k / m) + c * (k % m) := by ring
      _ = N * (k / m) + c * (k % m) := by rw [hcm]
  calc
    c • (k • P) = (c * k) • P := by rw [smul_smul]
    _ = (N * (k / m) + c * (k % m)) • P := by rw [hcoeff]
    _ = (N * (k / m)) • P + (c * (k % m)) • P := by rw [add_nsmul]
    _ = 0 + (k % m) • (c • P) := by
          have hzero : (N * (k / m)) • P = 0 := by
            calc
              (N * (k / m)) • P = N • ((k / m) • P) :=
                (smul_smul N (k / m) P).symm
              _ = (k / m) • (N • P) := by
                    rw [smul_smul, Nat.mul_comm, ← smul_smul]
              _ = 0 := by
                    have hNP : N • P = 0 := by
                      rw [← hP, addOrderOf_nsmul_eq_zero]
                    rw [hNP, smul_zero]
          have hsecond : (c * (k % m)) • P = (k % m) • (c • P) := by
            rw [Nat.mul_comm, ← smul_smul]
          rw [hzero, hsecond]
    _ = (k % m) • ((N / m) • P) := by rw [zero_add]

/-- Pairwise-coprime CRT amplification in `ℕ`: congruence modulo each modulus
in a finite family implies congruence modulo their product. -/
lemma modEq_mul_of_coprime {m n a b : ℕ} (hcop : Nat.Coprime m n)
    (h1 : a ≡ b [MOD m]) (h2 : a ≡ b [MOD n]) :
    a ≡ b [MOD m * n] := by
  have hd1 : (m : ℤ) ∣ (b : ℤ) - (a : ℤ) := Nat.modEq_iff_dvd.mp h1
  have hd2 : (n : ℤ) ∣ (b : ℤ) - (a : ℤ) := Nat.modEq_iff_dvd.mp h2
  have hcopI : IsCoprime (m : ℤ) (n : ℤ) := hcop.isCoprime
  have hdvd : ((m : ℤ) * (n : ℤ)) ∣ (b : ℤ) - (a : ℤ) :=
    hcopI.mul_dvd hd1 hd2
  have hcast : ((m * n : ℕ) : ℤ) = (m : ℤ) * (n : ℤ) := by push_cast; ring
  exact Nat.modEq_iff_dvd.mpr (by rwa [hcast])

lemma crt_unique_finset {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j))
    {a b : ℕ} (h : ∀ i ∈ s, a ≡ b [MOD m i]) :
    a ≡ b [MOD ∏ i ∈ s, m i] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      unfold Nat.ModEq
      rw [Nat.mod_one, Nat.mod_one]
  | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      have hcop_xs : Nat.Coprime (m x) (∏ i ∈ s, m i) := by
        apply Nat.Coprime.prod_right
        intro i hi
        exact hcop x (Finset.mem_insert_self x s) i
          (Finset.mem_insert_of_mem hi) (by
            intro hxi
            exact hx (hxi ▸ hi))
      have hxs : a ≡ b [MOD m x] := h x (Finset.mem_insert_self x s)
      have hs : a ≡ b [MOD ∏ i ∈ s, m i] := by
        apply ih
        · intro i hi j hj hij
          exact hcop i (Finset.mem_insert_of_mem hi) j
            (Finset.mem_insert_of_mem hj) hij
        · intro i hi
          exact h i (Finset.mem_insert_of_mem hi)
      exact modEq_mul_of_coprime hcop_xs hxs hs

/-- CRT uniqueness for a finite family of pairwise coprime moduli. -/
theorem crt_unique {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on m)) {a b : ℕ}
    (h : ∀ i : ι, a ≡ b [MOD m i]) :
    a ≡ b [MOD ∏ i, m i] := by
  classical
  have h' := crt_unique_finset (Finset.univ : Finset ι) m (by
    intro i _ j _ hij
    exact hcop hij) (by intro i _; exact h i)
  simpa using h'

/-- Exact CRT reconstruction in `ZMod (∏ i, m i)`: the canonical ring
equivalence with the product of the coordinate rings, giving existence and
uniqueness of the reconstructed residue. -/
noncomputable def crtZModEquiv {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on m)) :
    ZMod (∏ i, m i) ≃+* (∀ i, ZMod (m i)) :=
  ZMod.prodEquivPi m hcop

theorem crt_reconstruction {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hcop : Pairwise (Nat.Coprime on m)) (r : ∀ i, ZMod (m i)) :
    ∃! x : ZMod (∏ i, m i), crtZModEquiv m hcop x = r := by
  refine ⟨(crtZModEquiv m hcop).symm r, ?_, ?_⟩
  · simp
  · intro y hy
    have := congrArg (crtZModEquiv m hcop).symm hy
    simpa using this

/-- Prime-order degeneration barrier: a prime order admits no nontrivial
product decomposition, so Pohlig–Hellman has no nontrivial subgroup split on a
prime-order curve. -/
theorem prime_order_degeneration {r a b : ℕ} (hr : r.Prime) (heq : r = a * b) :
    a = 1 ∨ b = 1 := by
  have ha : a ∣ r := ⟨b, heq⟩
  rcases hr.eq_one_or_self_of_dvd a ha with ha1 | har
  · exact Or.inl ha1
  · right
    have heq' : r = r * b := by
      rw [har] at heq
      exact heq
    have h1b : r * 1 = r * b := by
      rw [Nat.mul_one]
      exact heq'
    exact (Nat.mul_left_cancel hr.pos h1b).symm

/-- Packaged ECDLP.R983.H2. -/
theorem H2 {G : Type*} [AddCommGroup G] {N : ℕ} (P : G)
    (hP : addOrderOf P = N) (hN : 0 < N) :
    (∀ {m : ℕ}, 0 < m → m ∣ N →
      addOrderOf ((N / m) • P) = m ∧
        ∀ k : ℕ, (N / m) • (k • P) = (k % m) • ((N / m) • P)) ∧
    (∀ {ι : Type*} [Fintype ι] (m : ι → ℕ)
      (_hcop : Pairwise (Nat.Coprime on m)) {a b : ℕ},
      (∀ i : ι, a ≡ b [MOD m i]) → a ≡ b [MOD ∏ i, m i]) ∧
    (∀ {ι : Type*} [Fintype ι] (m : ι → ℕ)
      (hcop : Pairwise (Nat.Coprime on m)),
      ∀ r : (∀ i, ZMod (m i)),
        ∃! x : ZMod (∏ i, m i), crtZModEquiv m hcop x = r) ∧
    (∀ {r a b : ℕ}, r.Prime → r = a * b → a = 1 ∨ b = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm hdvd
    exact ⟨cofactor_projection_order P hP hm hdvd hN,
      cofactor_projection_mod P hP hm hdvd hN⟩
  · intro ι _ m hcop a b h
    exact crt_unique m hcop h
  · intro ι _ m hcop r
    exact crt_reconstruction m hcop r
  · intro r a b hr heq
    exact prime_order_degeneration hr heq

end ECDLP.R983

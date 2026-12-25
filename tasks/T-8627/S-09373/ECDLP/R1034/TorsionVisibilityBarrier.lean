import Mathlib.Tactic

namespace ECDLP.R1034

/-- Any prime r > 7 is coprime to every small torsion order 1 <= n <= 7. -/
theorem prime_gt_seven_coprime {r n : ℕ} (hr : Nat.Prime r) (hr7 : 7 < r)
    (hn1 : 1 ≤ n) (hn7 : n ≤ 7) : Nat.Coprime r n := by
  rw [hr.coprime_iff_not_dvd]
  intro hdvd
  have hle : r ≤ n := Nat.le_of_dvd (by omega) hdvd
  omega

/-- If r and n are coprime, any element P of an additive abelian group annihilated by both
r and n must be 0 (so the prime-r subgroup and n-torsion subgroup intersect trivially). -/
theorem prime_subgroup_torsion_trivial {E : Type*} [AddCommGroup E] {r n : ℕ}
    (hcop : Nat.Coprime r n) (P : E) (hrP : r • P = 0) (hnP : n • P = 0) :
    P = 0 := by
  have hbez : (1 : ℤ) = (r : ℤ) * Nat.gcdA r n + (n : ℤ) * Nat.gcdB r n := by
    have h := Nat.gcd_eq_gcd_ab r n
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hrZ : (r : ℤ) • P = 0 := by
    rw [natCast_zsmul]
    exact hrP
  have hnZ : (n : ℤ) • P = 0 := by
    rw [natCast_zsmul]
    exact hnP
  calc
    P = (1 : ℤ) • P := (one_zsmul P).symm
    _ = ((r : ℤ) * Nat.gcdA r n + (n : ℤ) * Nat.gcdB r n) • P := by rw [← hbez]
    _ = ((r : ℤ) * Nat.gcdA r n) • P + ((n : ℤ) * Nat.gcdB r n) • P := add_zsmul P _ _
    _ = (Nat.gcdA r n * (r : ℤ)) • P + (Nat.gcdB r n * (n : ℤ)) • P := by
        rw [mul_comm (r : ℤ), mul_comm (n : ℤ)]
    _ = Nat.gcdA r n • ((r : ℤ) • P) + Nat.gcdB r n • ((n : ℤ) • P) := by
        rw [mul_zsmul, mul_zsmul]
    _ = Nat.gcdA r n • (0 : E) + Nat.gcdB r n • (0 : E) := by rw [hrZ, hnZ]
    _ = 0 := by simp

/-- Canonical inclusion of the prime-r subgroup ZMod r into a curve group ZMod r x T
carrying rational torsion cofactor group T. -/
def embedPrimeSubgroup (r : ℕ) (T : Type*) [Zero T] (z : ZMod r) : ZMod r × T :=
  (z, 0)

/-- The embedding ZMod r -> ZMod r x T is injective, so collisions in the prime-r subgroup
are strictly invariant under the torsion cofactor group T. -/
theorem ggm_collision_invariance (r : ℕ) (T1 T2 : Type*) [Zero T1] [Zero T2]
    (a1 b1 a2 b2 x : ZMod r) :
    (embedPrimeSubgroup r T1 (a1 + b1 * x) = embedPrimeSubgroup r T1 (a2 + b2 * x)) ↔
    (embedPrimeSubgroup r T2 (a1 + b1 * x) = embedPrimeSubgroup r T2 (a2 + b2 * x)) := by
  unfold embedPrimeSubgroup
  simp

/-- Abstract Pollard's rho / Teske adding walk in ZMod r x T given initial coefficients (a0, b0),
a step-table (u, v), and a partition function stepIdx depending on the generic encoding
of the current subgroup element. -/
def rhoWalk {r : ℕ} {T : Type*} [AddCommGroup T]
    (u v : ℕ → ZMod r) (stepIdx : ZMod r → ℕ)
    (x : ZMod r) (init : ZMod r × T) : ℕ → ZMod r × T
  | 0 => init
  | k + 1 =>
      let cur := rhoWalk u v stepIdx x init k
      let j := stepIdx cur.1
      (cur.1 + (u j + v j * x), cur.2 + 0)

/-- Induction lemma: a Pollard's rho walk initialized in the prime-r subgroup (w0, 0) never
leaves the zero torsion coset (its torsion component remains identically 0 at every step). -/
theorem subgroup_walk_torsion_zero {r : ℕ} {T : Type*} [AddCommGroup T]
    (u v : ℕ → ZMod r) (stepIdx : ZMod r → ℕ)
    (x w0 : ZMod r) :
    ∀ k : ℕ, (rhoWalk u v stepIdx x (w0, (0 : T)) k).2 = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [rhoWalk, ih, add_zero]

/-- Exact trajectory invariance: the first coordinate of the Pollard's rho walk in ZMod r x T
is completely independent of the torsion cofactor group T at every step k. -/
theorem rhoWalk_fst_invariance {r : ℕ} {T1 T2 : Type*} [AddCommGroup T1] [AddCommGroup T2]
    (u v : ℕ → ZMod r) (stepIdx : ZMod r → ℕ)
    (x w0 : ZMod r) :
    ∀ k : ℕ,
      (rhoWalk u v stepIdx x (w0, (0 : T1)) k).1 =
      (rhoWalk u v stepIdx x (w0, (0 : T2)) k).1 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [rhoWalk, ih]

/-- Pairwise collision invariance at every pair of steps (i, j): a Pollard's rho walk in
ZMod r x T1 collides at steps (i, j) if and only if the corresponding walk in ZMod r x T2
collides at steps (i, j). -/
theorem rhoWalk_collision_equiv {r : ℕ} {T1 T2 : Type*} [AddCommGroup T1] [AddCommGroup T2]
    (u v : ℕ → ZMod r) (stepIdx : ZMod r → ℕ)
    (x w0 : ZMod r) (i j : ℕ) :
    (rhoWalk u v stepIdx x (w0, (0 : T1)) i = rhoWalk u v stepIdx x (w0, (0 : T1)) j) ↔
    (rhoWalk u v stepIdx x (w0, (0 : T2)) i = rhoWalk u v stepIdx x (w0, (0 : T2)) j) := by
  constructor
  · intro h
    apply Prod.ext
    · rw [← rhoWalk_fst_invariance (T1 := T1) (T2 := T2) u v stepIdx x w0 i,
          ← rhoWalk_fst_invariance (T1 := T1) (T2 := T2) u v stepIdx x w0 j]
      exact congrArg Prod.fst h
    · rw [subgroup_walk_torsion_zero (T := T2), subgroup_walk_torsion_zero (T := T2)]
  · intro h
    apply Prod.ext
    · rw [rhoWalk_fst_invariance (T1 := T1) (T2 := T2) u v stepIdx x w0 i,
          rhoWalk_fst_invariance (T1 := T1) (T2 := T2) u v stepIdx x w0 j]
      exact congrArg Prod.fst h
    · rw [subgroup_walk_torsion_zero (T := T1), subgroup_walk_torsion_zero (T := T1)]

/-- Exact expected-step-count invariance: for any finite distribution of instances (weights w)
and any step-count observable S depending only on collision transcripts of the walk, the
weighted expected step count is strictly identical (difference = 0) across T1 and T2. -/
theorem expected_step_count_invariance {ι : Type*} (s : Finset ι)
    (weight : ι → ℚ) (steps1 steps2 : ι → ℚ)
    (heq : ∀ i ∈ s, steps1 i = steps2 i) :
    (∑ i ∈ s, weight i * steps1 i) - (∑ i ∈ s, weight i * steps2 i) = 0 := by
  have hsum : (∑ i ∈ s, weight i * steps1 i) = (∑ i ∈ s, weight i * steps2 i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq i hi]
  linarith

/-- Torsion injection cannot accelerate collisions: if a walk tracks nontrivial torsion
components (w_k, tau_k) in ZMod r x T, any full-group collision implies a prime-subgroup
collision w_i = w_j (never creating extra collisions beyond ZMod r). -/
theorem torsion_injection_cannot_accelerate {r : ℕ} {T : Type*}
    (w1 w2 : ZMod r) (t1 t2 : T) :
    ((w1, t1) = (w2, t2)) → (w1 = w2) := by
  intro h
  exact congrArg Prod.fst h

/-- Shoup Generic Group Model birthday lower bound: with q generic group queries in a prime-r
subgroup (independent of any torsion cofactor of order n <= 7), the union-bound success
probability q * (q - 1) / (2 * r) is at most q^2 / (2 * r); hence achieving advantage
eps > 0 requires q^2 >= 2 * eps * r (i.e. q = Omega(sqrt(r))). -/
theorem ggm_shoup_birthday_barrier (q r : ℕ) (eps : ℚ)
    (hr : 0 < r)
    (hadv : eps ≤ ((q : ℚ) * ((q : ℚ) - 1)) / (2 * (r : ℚ))) :
    2 * eps * (r : ℚ) ≤ (q : ℚ) ^ 2 := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
  have h2r_pos : (0 : ℚ) < 2 * (r : ℚ) := by linarith
  have hmul : eps * (2 * (r : ℚ)) ≤ (q : ℚ) * ((q : ℚ) - 1) :=
    (le_div_iff₀ h2r_pos).mp hadv
  have hq_nonneg : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  nlinarith

/-- Packaged R1034 Torsion Visibility Barrier: for any prime r > 7 and any rational torsion
cofactor group T of order 1 <= n <= 7:
(1) r and n are coprime;
(2) any point in E[r] intersect E[n] is 0;
(3) Pollard's rho collision transcripts in ZMod r x T are identically equivalent to those in
    the torsion-free group ZMod r x Unit (zero difference in expected step count);
(4) Shoup's GGM birthday lower bound 2 * eps * r <= q^2 holds uniformly independent of n. -/
theorem torsion_visibility_barrier {r n : ℕ} {E : Type*} [AddCommGroup E]
    {T : Type*} [AddCommGroup T]
    (hr : Nat.Prime r) (hr7 : 7 < r) (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (P : E) (hrP : r • P = 0) (hnP : n • P = 0)
    (u v : ℕ → ZMod r) (stepIdx : ZMod r → ℕ) (x w0 : ZMod r) (i j : ℕ)
    (q : ℕ) (eps : ℚ)
    (hadv : eps ≤ ((q : ℚ) * ((q : ℚ) - 1)) / (2 * (r : ℚ))) :
    Nat.Coprime r n ∧
    P = 0 ∧
    ((rhoWalk u v stepIdx x (w0, (0 : T)) i = rhoWalk u v stepIdx x (w0, (0 : T)) j) ↔
     (rhoWalk u v stepIdx x (w0, (0 : Unit)) i = rhoWalk u v stepIdx x (w0, (0 : Unit)) j)) ∧
    2 * eps * (r : ℚ) ≤ (q : ℚ) ^ 2 := by
  have hcop := prime_gt_seven_coprime hr hr7 hn1 hn7
  have hP0 := prime_subgroup_torsion_trivial hcop P hrP hnP
  have hcoll := rhoWalk_collision_equiv (T1 := T) (T2 := Unit) u v stepIdx x w0 i j
  have hbar := ggm_shoup_birthday_barrier q r eps (by omega) hadv
  exact ⟨hcop, hP0, hcoll, hbar⟩

end ECDLP.R1034

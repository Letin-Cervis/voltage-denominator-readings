import Mathlib

namespace VoltageDenominator

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Module.Finite F V]

def AnisotropicOn {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] (q : V → F) (U : Submodule F V) : Prop :=
  ∀ x ∈ U, q x = 0 → x = 0

theorem local_lower (q : V → F) (a k : ℕ)
    (bound : ∀ U : Submodule F V, AnisotropicOn q U → Module.finrank F U ≤ a)
    (f : V →ₗ[F] (Fin k → F)) (hf : AnisotropicOn q (LinearMap.ker f)) :
    Module.finrank F V - a ≤ k := by
  have hr : Module.finrank F f.range ≤ k := by
    simpa using (Submodule.finrank_le f.range)
  have h := f.ker.finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq f.quotKerEquivRange] at h
  have ha := bound f.ker hf
  omega

theorem local_upper (q : V → F) (U : Submodule F V)
    (hU : AnisotropicOn q U) :
    ∃ f : V →ₗ[F] (Fin (Module.finrank F V - Module.finrank F U) → F),
      LinearMap.ker f = U ∧ AnisotropicOn q (LinearMap.ker f) := by
  have hd : Module.finrank F (V ⧸ U) = Module.finrank F V - Module.finrank F U := by
    have h := U.finrank_quotient_add_finrank
    omega
  let e := (Module.finBasis F (V ⧸ U)).equivFun
  have he : ∃ f : V →ₗ[F] (Fin (Module.finrank F (V ⧸ U)) → F),
      LinearMap.ker f = U := by
    refine ⟨e.toLinearMap.comp U.mkQ, ?_⟩
    ext x
    change e (U.mkQ x) = 0 ↔ x ∈ U
    rw [← e.map_zero, e.injective.eq_iff]
    exact Submodule.Quotient.mk_eq_zero U
  rw [hd] at he
  obtain ⟨f,hf⟩ := he
  exact ⟨f,hf,by simpa only [hf] using hU⟩

theorem local_optimal (q : V → F) (U : Submodule F V)
    (hU : AnisotropicOn q U)
    (maximal : ∀ W : Submodule F V, AnisotropicOn q W →
      Module.finrank F W ≤ Module.finrank F U) :
    IsLeast {k : ℕ | ∃ f : V →ₗ[F] (Fin k → F), AnisotropicOn q f.ker}
      (Module.finrank F V - Module.finrank F U) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, _, hf⟩ := local_upper q U hU
    exact ⟨f, hf⟩
  · intro k hk
    obtain ⟨f, hf⟩ := hk
    exact local_lower q _ k maximal f hf

#print axioms local_optimal


/-- Extend arbitrary linear readings on a subspace to integer-compatible coordinate rows. -/
theorem lift_linear_rows {d k : ℕ} {F : Type*} [Field F]
    (K : Submodule F (Fin d → F)) (f : K →ₗ[F] (Fin k → F)) :
    ∃ a : Fin k → Fin d → F, ∀ x : K, ∀ j, f x j = ∑ i, a j i * (x : Fin d → F) i := by
  classical
  obtain ⟨s, hs⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let g := f.comp s
  let B := Pi.basisFun F (Fin d)
  refine ⟨fun j i => g (B i) j, ?_⟩
  intro x j
  have hx : s (K.subtype x) = x := by
    exact LinearMap.congr_fun hs x
  have hsum : (∑ i, (x : Fin d → F) i • B i) = (x : Fin d → F) := by
    simpa [B] using B.sum_repr (x : Fin d → F)
  calc
    f x j = g (x : Fin d → F) j := by
      change f x j = f (s (K.subtype x)) j
      rw [hx]
    _ = g (∑ i, (x : Fin d → F) i • B i) j := by rw [hsum]
    _ = ∑ i, g (B i) j * (x : Fin d → F) i := by
      simp [mul_comm]

/-- Pad the minimum-length set of local readings with zero rows. -/
theorem local_at_least {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (q : V → F) (U : Submodule F V)
    (hU : AnisotropicOn q U) (k : ℕ)
    (hk : Module.finrank F V - Module.finrank F U ≤ k) :
    ∃ g : V →ₗ[F] (Fin k → F), AnisotropicOn q g.ker := by
  classical
  let a := Module.finrank F V - Module.finrank F U
  obtain ⟨f, _, hf⟩ := local_upper q U hU
  let g : V →ₗ[F] (Fin k → F) := LinearMap.pi (fun j =>
    if h : j.val < a then (LinearMap.proj ⟨j.val,h⟩).comp f else 0)
  refine ⟨g, ?_⟩
  intro x hx hqx
  apply hf x _ hqx
  have hzero : g x = 0 := LinearMap.mem_ker.mp hx
  apply LinearMap.mem_ker.mpr
  ext j
  have hd : j.val < a := j.isLt
  have hr := congrFun hzero (Fin.castLE hk j)
  simpa [g, hd] using hr

#print axioms lift_linear_rows
#print axioms local_at_least

open scoped Function

/-- Simultaneous selection of one integer row from rows over the residue fields. -/
theorem lift_coefficients (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (J : Type*) (a : ∀ p : ℕ, J → ZMod p) :
    ∃ b : J → ℤ, ∀ p ∈ P, ∀ j, (b j : ZMod p) = a p j := by
  classical
  have hc : Set.Pairwise (P : Set ℕ) (Nat.Coprime on (id : ℕ → ℕ)) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq
  have hn : ∀ p ∈ P, (id : ℕ → ℕ) p ≠ 0 := fun p hp => (hP p hp).ne_zero
  let c (j : J) := Nat.chineseRemainderOfFinset (fun p => (a p j).val) id P hn hc
  refine ⟨fun j => (c j).val, ?_⟩
  intro p hp j
  letI : NeZero p := ⟨(hP p hp).ne_zero⟩
  rw [Int.cast_natCast, ← ZMod.natCast_zmod_val (a p j)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((c j).property p hp)

#print axioms lift_coefficients


structure LocalModel (p d : ℕ) where
  prime : p.Prime
  K : Submodule (ZMod p) (Fin d → ZMod p)
  q : K → ZMod p

def LocalModel.good {p d k : ℕ} (M : LocalModel p d) (A : Fin k → Fin d → ℤ) : Prop :=
  ∀ x : M.K, M.q x = 0 →
    (∀ j, ∑ i, (A j i : ZMod p) * (x : Fin d → ZMod p) i = 0) → x = 0

noncomputable def LocalModel.alpha {p d : ℕ} (M : LocalModel p d) : ℕ := by
  classical
  let P (n : ℕ) : Prop := ∃ U : Submodule (ZMod p) M.K,
    AnisotropicOn M.q U ∧ Module.finrank (ZMod p) U = n
  exact @Nat.findGreatest P (Classical.decPred P) (Module.finrank (ZMod p) M.K)

theorem LocalModel.alpha_spec {p d : ℕ} (M : LocalModel p d) :
    ∃ U : Submodule (ZMod p) M.K, AnisotropicOn M.q U ∧
    Module.finrank (ZMod p) U = M.alpha := by
  classical
  letI : Fact p.Prime := ⟨M.prime⟩
  have hbot : ∃ U : Submodule (ZMod p) M.K, AnisotropicOn M.q U ∧
      Module.finrank (ZMod p) U = 0 := by
    refine ⟨⊥, ?_, by simp⟩
    intro x hx _
    simpa using hx
  unfold LocalModel.alpha
  exact @Nat.findGreatest_spec 0 (fun n => ∃ U : Submodule (ZMod p) M.K, AnisotropicOn M.q U ∧ Module.finrank (ZMod p) U = n) (Classical.decPred _) (Module.finrank (ZMod p) M.K) (Nat.zero_le _) hbot

theorem LocalModel.le_alpha {p d : ℕ} (M : LocalModel p d)
    (U : Submodule (ZMod p) M.K) (hU : AnisotropicOn M.q U) :
    Module.finrank (ZMod p) U ≤ M.alpha := by
  classical
  letI : Fact p.Prime := ⟨M.prime⟩
  exact @Nat.le_findGreatest (Module.finrank (ZMod p) U) (fun n => ∃ W : Submodule (ZMod p) M.K, AnisotropicOn M.q W ∧ Module.finrank (ZMod p) W = n) (Classical.decPred _) (Module.finrank (ZMod p) M.K) (Submodule.finrank_le U) ⟨U, hU, rfl⟩

noncomputable def LocalModel.deficit {p d : ℕ} (M : LocalModel p d) : ℕ :=
  Module.finrank (ZMod p) M.K - M.alpha

theorem LocalModel.lower {p d k : ℕ} (M : LocalModel p d)
    (A : Fin k → Fin d → ℤ) (h : M.good A) : M.deficit ≤ k := by
  classical
  letI : Fact p.Prime := ⟨M.prime⟩
  let f : M.K →ₗ[ZMod p] (Fin k → ZMod p) := LinearMap.pi (fun j =>
    ∑ i, (A j i : ZMod p) • ((LinearMap.proj i).comp M.K.subtype))
  apply local_lower M.q _ k M.le_alpha f
  intro x hx hqx
  apply h x hqx
  intro j
  simpa [f] using congrFun (LinearMap.mem_ker.mp hx) j

theorem LocalModel.upper {p d k : ℕ} (M : LocalModel p d) (hk : M.deficit ≤ k) :
    ∃ A : Fin k → Fin d → ZMod p, ∀ x : M.K, M.q x = 0 →
      (∀ j, ∑ i, A j i * (x : Fin d → ZMod p) i = 0) → x = 0 := by
  classical
  letI : Fact p.Prime := ⟨M.prime⟩
  obtain ⟨U, hU, ha⟩ := M.alpha_spec
  obtain ⟨f, hf⟩ := local_at_least M.q U hU k (by simpa [ha, LocalModel.deficit] using hk)
  obtain ⟨A, hA⟩ := lift_linear_rows M.K f
  refine ⟨A, ?_⟩
  intro x hqx hx
  apply hf x _ hqx
  apply LinearMap.mem_ker.mpr
  ext j
  simpa [hA x j] using hx j

/-- Exact simultaneous optimum in the prime-local model, with actual integer rows. -/
theorem optimal_integer_rows {d : ℕ} (P : Finset ℕ) (M : ∀ p ∈ P, LocalModel p d)
    (r : ℕ → ℕ) (hr : ∀ p (hp : p ∈ P), r p = (M p hp).deficit) :
    IsLeast {k : ℕ | ∃ A : Fin k → Fin d → ℤ, ∀ p (hp : p ∈ P), (M p hp).good A}
      (P.sup r) := by
  classical
  refine ⟨?_, ?_⟩
  · have hex := fun p (hp : p ∈ P) => (M p hp).upper
        (k := P.sup r) (by rw [← hr p hp]; exact Finset.le_sup hp)
    choose a ha using hex
    let b (p : ℕ) (ij : Fin (P.sup r) × Fin d) : ZMod p :=
      if hp : p ∈ P then a p hp ij.1 ij.2 else 0
    obtain ⟨c, hc⟩ := lift_coefficients P (fun p hp => (M p hp).prime) _ b
    refine ⟨fun j i => c (j,i), ?_⟩
    intro p hp x hqx hread
    apply ha p hp x hqx
    intro j
    simpa [hc p hp, b, hp] using hread j
  · intro v hv
    obtain ⟨A,hA⟩ := hv
    apply Finset.sup_le
    intro p hp
    rw [hr p hp]
    exact (M p hp).lower A (hA p hp)

#print axioms optimal_integer_rows

open scoped BigOperators

abbrev IVec (d : ℕ) := Fin d → ℤ
def dotI {d : ℕ} (x y : IVec d) : ℤ := ∑ i, x i * y i
def mulI {d : ℕ} (L : Fin d → IVec d) (x : IVec d) : IVec d :=
  fun i => dotI (L i) x

theorem dotI_add_right {d : ℕ} (x y z : IVec d) :
    dotI x (y + z) = dotI x y + dotI x z := by
  simp [dotI, mul_add, Finset.sum_add_distrib]

theorem dotI_add_left {d : ℕ} (x y z : IVec d) :
    dotI (x + y) z = dotI x z + dotI y z := by
  simp [dotI, add_mul, Finset.sum_add_distrib]

theorem dotI_smul_right {d : ℕ} (x y : IVec d) (p : ℤ) :
    dotI x (p • y) = p * dotI x y := by
  simp [dotI, Finset.mul_sum, mul_left_comm]

theorem dotI_smul_left {d : ℕ} (x y : IVec d) (p : ℤ) :
    dotI (p • x) y = p * dotI x y := by
  simp [dotI, Finset.mul_sum, mul_assoc]

theorem mulI_add {d : ℕ} (L : Fin d → IVec d) (x z : IVec d) :
    mulI L (x + z) = mulI L x + mulI L z := by
  ext i
  exact dotI_add_right (L i) x z

theorem mulI_smul {d : ℕ} (L : Fin d → IVec d) (x : IVec d) (p : ℤ) :
    mulI L (p • x) = p • mulI L x := by
  ext i
  exact dotI_smul_right (L i) x p

theorem dotI_mulI_swap {d : ℕ} (L : Fin d → IVec d) (sym : ∀ i j, L i j = L j i)
    (x z : IVec d) : dotI x (mulI L z) = dotI z (mulI L x) := by
  simp only [dotI, mulI, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [sym j i]
  ring

/-- A denominator D is primitive for the integer numerator x precisely
when no prime divisor of D divides all of x. -/
def Primitive {d : ℕ} (D : ℕ) (x : IVec d) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ D → ∃ i, ¬(p : ℤ) ∣ x i

/-- Exact integer divisibility form of the LCM-of-denominators test.
The voltage is x / D, and L x = D b. -/
def Recovers {d k : ℕ} (T : ℕ) (L : Fin d → IVec d) (A : Fin k → IVec d) : Prop :=
  ∀ (D : ℕ) (_ : 0 < D) (_ : D ∣ T) (x b : IVec d), mulI L x = (D : ℤ) • b →
    Primitive D x → ∀ m : ℕ, m ∣ D →
    (D : ℤ) ∣ (m : ℤ) * dotI x b →
    (∀ j, (D : ℤ) ∣ (m : ℤ) * dotI (A j) x) → D ∣ m

def PrimePass {d k : ℕ} (p : ℕ) (L : Fin d → IVec d) (A : Fin k → IVec d) : Prop :=
  ∀ x b : IVec d, mulI L x = (p : ℤ) • b →
    (p : ℤ) ∣ dotI x b → (∀ j, (p : ℤ) ∣ dotI (A j) x) → ∀ i, (p : ℤ) ∣ x i

theorem recovers_iff_primePass {d k : ℕ} (T : ℕ) (L : Fin d → IVec d)
    (A : Fin k → IVec d) :
    Recovers T L A ↔ ∀ p : ℕ, p.Prime → p ∣ T → PrimePass p L A := by
  constructor
  · intro h p hp hpT x b hl he hr i
    by_contra hi
    have hprim : Primitive p x := by
      intro q hq hqp
      have h : q = p := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
      subst q
      exact ⟨i,hi⟩
    have hbad := h p hp.pos hpT x b hl hprim 1 (one_dvd _) (by simpa using he)
      (fun j => by simpa using hr j)
    exact hp.ne_one (Nat.dvd_one.mp hbad)
  · intro h D hd hDT x b hl hprim m hmd he hr
    by_contra hbad
    obtain ⟨r, hDr⟩ := hmd
    have hr1 : r ≠ 1 := by
      intro hr1
      apply hbad
      rw [hDr, hr1, mul_one]
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
    obtain ⟨s, hrs⟩ := hpr
    let n := m * s
    have hD : D = p * n := by rw [hDr, hrs]; dsimp [n]; ac_rfl
    have hpD : p ∣ D := ⟨n, hD⟩
    have hm0 : (m : ℤ) ≠ 0 := by
      intro hm0
      have hh : m = 0 := by exact_mod_cast hm0
      simp [hh] at hDr
      omega
    have canc (w : ℤ) (hw : (D : ℤ) ∣ (m : ℤ) * w) : (p : ℤ) ∣ w := by
      obtain ⟨z, hz⟩ := hw
      refine ⟨(s : ℤ) * z, ?_⟩
      apply mul_left_cancel₀ hm0
      rw [hz, hD]
      simp [n, mul_assoc, mul_left_comm, mul_comm]
    have hl' : mulI L x = (p : ℤ) • ((n : ℤ) • b) := by
      rw [hl, hD, Nat.cast_mul, mul_smul]
    have he' : (p : ℤ) ∣ dotI x ((n : ℤ) • b) := by
      rw [dotI_smul_right]
      exact dvd_mul_of_dvd_right (canc _ he) _
    obtain ⟨i, hi⟩ := hprim p hp hpD
    exact hi (h p hp (hpD.trans hDT) x ((n : ℤ) • b) hl' he' (fun j => canc _ (hr j)) i)

#print axioms recovers_iff_primePass


abbrev PVec (p d : ℕ) := Fin d → ZMod p

def castV {d : ℕ} (p : ℕ) (x : IVec d) : PVec p d := fun i => x i

def liftV {p d : ℕ} (x : PVec p d) : IVec d := fun i => (x i).val

theorem cast_liftV {p d : ℕ} [NeZero p] (x : PVec p d) :
    castV p (liftV x) = x := by
  ext i
  simp [castV, liftV, ZMod.natCast_zmod_val]

def mulP {d : ℕ} (p : ℕ) (L : Fin d → IVec d) :
    PVec p d →ₗ[ZMod p] PVec p d :=
  LinearMap.pi fun j => ∑ i, (L j i : ZMod p) • LinearMap.proj i

@[simp] theorem mulP_apply {d : ℕ} (p : ℕ) (L : Fin d → IVec d) (x : PVec p d) (j : Fin d) :
    (mulP p L x) j = ∑ i, (L j i : ZMod p) * x i := by
  simp [mulP]

theorem cast_mulI {d : ℕ} (p : ℕ) (L : Fin d → IVec d) (x : IVec d) :
    castV p (mulI L x) = mulP p L (castV p x) := by
  ext i
  simp [castV, mulI, dotI]

def quotientAt {d : ℕ} (p : ℕ) (L : Fin d → IVec d) (x : PVec p d) : IVec d :=
  fun i => mulI L (liftV x) i / (p : ℤ)

theorem quotientAt_exact {d : ℕ} {p : ℕ} [NeZero p] (L : Fin d → IVec d)
    (x : (mulP p L).ker) :
    mulI L (liftV (x : PVec p d)) = (p : ℤ) • quotientAt p L x := by
  have hx := LinearMap.mem_ker.mp x.property
  have hc := cast_mulI p L (liftV (x : PVec p d))
  rw [cast_liftV, hx] at hc
  ext i
  have hz : (mulI L (liftV (x : PVec p d)) i : ZMod p) = 0 := congrFun hc i
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  change mulI L (liftV (x : PVec p d)) i =
    (p : ℤ) * (mulI L (liftV (x : PVec p d)) i / (p : ℤ))
  rw [mul_comm, Int.ediv_mul_cancel hdvd]

def modelOf {p d : ℕ} (hp : p.Prime) (L : Fin d → IVec d) : LocalModel p d :=
  ⟨hp, (mulP p L).ker, fun x => dotI (liftV (x : PVec p d)) (quotientAt p L x)⟩

/-- The local quadratic energy is independent of the lift of the mod-p input. -/
theorem local_energy_of_lift {p d : ℕ} (hp : p.Prime) (L : Fin d → IVec d)
    (sym : ∀ i j, L i j = L j i) (x : (mulP p L).ker) (y b : IVec d)
    (hc : castV p y = x) (hb : mulI L y = (p : ℤ) • b) :
    (dotI y b : ZMod p) = (modelOf hp L).q x := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let y₀ := liftV (x : PVec p d)
  let b₀ := quotientAt p L x
  have hb₀ : mulI L y₀ = (p : ℤ) • b₀ := quotientAt_exact L x
  have hc₀ : castV p y₀ = x := cast_liftV (x : PVec p d)
  have hdiff (i : Fin d) : (p : ℤ) ∣ y i - y₀ i := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub (y₀ i) (y i) p).mp
    exact congrFun (hc₀.trans hc.symm) i
  choose z hz using hdiff
  have hy : y = y₀ + (p : ℤ) • z := by
    ext i
    have hh := hz i
    change y i = y₀ i + (p : ℤ) * z i
    omega
  have hparts : b = b₀ + mulI L z := by
    have hh := hb
    rw [hy, mulI_add, hb₀, mulI_smul, ← smul_add] at hh
    ext i
    have hpi : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hpi
    exact (congrFun hh i).symm
  change (dotI y b : ZMod p) = (dotI y₀ b₀ : ZMod p)
  conv_lhs => rw [hy, hparts, dotI_add_left, dotI_smul_left, dotI_add_right,
    dotI_mulI_swap L sym y₀ z, hb₀, dotI_smul_right]
  simp

theorem primePass_iff_good {d k p : ℕ} (hp : p.Prime) (L : Fin d → IVec d)
    (sym : ∀ i j, L i j = L j i) (A : Fin k → IVec d) :
    PrimePass p L A ↔ (modelOf hp L).good A := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro h x hq hA
    let y := liftV (x : PVec p d)
    let b := quotientAt p L x
    have he : (p : ℤ) ∣ dotI y b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hq
    have hr : ∀ j, (p : ℤ) ∣ dotI (A j) y := by
      intro j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have hc := cast_liftV (x : PVec p d)
      simpa only [dotI, Int.cast_sum, Int.cast_mul, ← show ∀ i, (y i : ZMod p) = x.val i from congrFun hc] using hA j
    have hall := h y b (quotientAt_exact L x) he hr
    apply Subtype.ext
    ext i
    have hc := congrFun (cast_liftV (x : PVec p d)) i
    exact hc.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hall i))
  · intro h y b hL he hr i
    have hx : castV p y ∈ (mulP p L).ker := by
      apply LinearMap.mem_ker.mpr
      rw [← cast_mulI, hL]
      ext j
      simp [castV]
    let x : (modelOf hp L).K := ⟨castV p y, hx⟩
    have hq : (modelOf hp L).q x = 0 :=
      (local_energy_of_lift hp L sym x y b rfl hL).symm.trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he)
    have hA : ∀ j, ∑ i, (A j i : ZMod p) * (x : PVec p d) i = 0 := by
      intro j
      simpa [x, castV, dotI] using (ZMod.intCast_zmod_eq_zero_iff_dvd (dotI (A j) y) p).mpr (hr j)
    have hz := h x hq hA
    have hi := congrFun (congrArg Subtype.val hz) i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi

#print axioms local_energy_of_lift
#print axioms primePass_iff_good


/-- The exact A4 formula for integral symmetric systems whose primitive
voltage denominators divide T.  A grounded graph takes T to be the determinant
of its reduced Laplacian.  The observations use the LCM rule, not general decoding. -/
noncomputable def matrixDeficit {d : ℕ} (T : ℕ) (L : Fin d → IVec d) (p : ℕ) : ℕ :=
  if hp : p ∈ T.primeFactors then (modelOf (Nat.mem_primeFactors.mp hp).1 L).deficit else 0

theorem a4_scaled {d : ℕ} (T : ℕ) (hT : T ≠ 0) (L : Fin d → IVec d)
    (sym : ∀ i j, L i j = L j i) :
    IsLeast {k : ℕ | ∃ A : Fin k → IVec d, Recovers T L A}
      (T.primeFactors.sup (matrixDeficit T L)) := by
  have h := optimal_integer_rows T.primeFactors
    (fun p hp => modelOf (Nat.mem_primeFactors.mp hp).1 L) (matrixDeficit T L)
    (by intro p hp; simp [matrixDeficit, hp])
  convert h using 1
  ext k
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro A
  rw [recovers_iff_primePass]
  constructor
  · intro ha p hp
    have hh := Nat.mem_primeFactors.mp hp
    exact (primePass_iff_good hh.1 L sym A).mp (ha p hh.1 hh.2.1)
  · intro ha p hp hpT
    have hh : p ∈ T.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpT,hT⟩
    exact (primePass_iff_good hp L sym A).mpr (ha p hh)

#print axioms a4_scaled


abbrev QVec (d : ℕ) := Fin d → ℚ
def dotQ {d : ℕ} (x y : QVec d) : ℚ := ∑ i, x i * y i
def castQ {d : ℕ} (x : IVec d) : QVec d := fun i => x i
def volts {d : ℕ} (D : ℕ) (x : IVec d) : QVec d := fun i => (x i : ℚ) / D
def evalQ {d : ℕ} (L : Fin d → IVec d) (v : QVec d) : QVec d :=
  fun i => dotQ (castQ (L i)) v
def lcd {d : ℕ} (v : QVec d) : ℕ := Finset.univ.lcm fun i => (v i).den

theorem den_mul_nat_eq_one_iff (m : ℕ) (q : ℚ) : ((m : ℚ) * q).den = 1 ↔ q.den ∣ m := by
  have haux : (m : ℚ) * q = ↑((m : ℤ) * q.num) / (q.den : ℤ) := by
    conv_lhs => rw [← q.num_div_den]
    push_cast
    rw [mul_div_assoc]
  rw [haux, Rat.den_div_intCast_eq_one_iff _ _ (by exact_mod_cast q.den_ne_zero)]
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact ⟨fun h => q.reduced.symm.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

theorem den_div_dvd_iff (m D : ℕ) (hn : D ≠ 0) (a : ℤ) :
    (((a : ℚ) / D).den ∣ m) ↔ (D : ℤ) ∣ (m : ℤ) * a := by
  rw [← den_mul_nat_eq_one_iff, ← mul_div_assoc]
  exact_mod_cast Rat.den_div_intCast_eq_one_iff ((m : ℤ) * a) (D : ℤ) (by exact_mod_cast hn)

theorem lcd_dvd_iff {d : ℕ} (v : QVec d) (m : ℕ) :
    lcd v ∣ m ↔ ∀ i, ((m : ℚ) * v i).den = 1 := by
  simp [lcd, Finset.lcm_dvd_iff, den_mul_nat_eq_one_iff]

theorem lcd_pos {d : ℕ} (v : QVec d) : 0 < lcd v := by
  apply Nat.pos_of_ne_zero
  simp [lcd]

theorem lcd_volts_eq {d : ℕ} (D : ℕ) (hd : 0 < D) (x : IVec d)
    (hx : Primitive D x) : lcd (volts D x) = D := by
  let m := lcd (volts D x)
  have hmD : m ∣ D := by
    change (Finset.univ.lcm fun i => (volts D x i).den) ∣ D
    apply Finset.lcm_dvd
    intro i _
    apply (den_div_dvd_iff D D hd.ne' (x i)).2
    exact dvd_mul_right _ _
  by_contra hn
  obtain ⟨r, hDr⟩ := hmD
  have hr1 : r ≠ 1 := by
    intro hr1
    apply hn
    change m = D
    simpa [hr1] using hDr.symm
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
  obtain ⟨s, hrs⟩ := hpr
  have hpD : p ∣ D := ⟨m*s, by rw [hDr, hrs]; ac_rfl⟩
  obtain ⟨i, hi⟩ := hx p hp hpD
  have hiD : (D : ℤ) ∣ (m : ℤ) * x i :=
    (den_div_dvd_iff m D hd.ne' (x i)).1 (Finset.dvd_lcm (Finset.mem_univ i))
  obtain ⟨z, hz⟩ := hiD
  apply hi
  refine ⟨(s : ℤ) * z, ?_⟩
  apply mul_left_cancel₀ (a := (m : ℤ)) (by exact_mod_cast (lcd_pos (volts D x)).ne')
  rw [hz, hDr, hrs]
  push_cast
  ring

theorem primitive_exists {d : ℕ} (v : QVec d) :
    ∃ x : IVec d, Primitive (lcd v) x ∧ volts (lcd v) x = v := by
  let D := lcd v
  let x (i : Fin d) := ((D : ℚ) * v i).num
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast (lcd_pos v).ne'
  have hx (i : Fin d) : (x i : ℚ) = (D : ℚ) * v i :=
    Rat.coe_int_num_of_den_eq_one ((lcd_dvd_iff v D).1 (dvd_refl _) i)
  have hv : volts D x = v := by
    ext i
    simp only [volts, hx]
    field_simp
  refine ⟨x, ?_, hv⟩
  intro p hp hpD
  by_contra! hn
  obtain ⟨m, hDm⟩ := hpD
  change D = p * m at hDm
  have hmD : D ∣ m := by
    apply (lcd_dvd_iff v m).2
    intro i
    rw [← hv]
    apply (den_mul_nat_eq_one_iff _ _).2
    apply (den_div_dvd_iff m D (lcd_pos v).ne' (x i)).2
    obtain ⟨z, hz⟩ := hn i
    refine ⟨z, ?_⟩
    rw [hz, hDm]
    push_cast
    ring
  have hm : 0 < m := by
    have hpos := lcd_pos v
    change 0 < D at hpos
    by_contra! hn
    have : m = 0 := by omega
    rw [this, mul_zero] at hDm
    omega
  have hh := Nat.le_of_dvd hm hmD
  rw [hDm] at hh
  have := Nat.mul_le_mul_right m hp.two_le
  omega

theorem evalQ_volts {d : ℕ} (L : Fin d → IVec d) (D : ℕ) (x : IVec d) :
    evalQ L (volts D x) = volts D (mulI L x) := by
  ext j
  simp [evalQ, volts, dotQ, castQ, mulI, dotI, Finset.sum_div, mul_div_assoc]

theorem scaled_system_iff {d : ℕ} (L : Fin d → IVec d) (D : ℕ) (hD : D ≠ 0)
    (x b : IVec d) : evalQ L (volts D x) = castQ b ↔ mulI L x = (D : ℤ) • b := by
  rw [evalQ_volts]
  constructor
  · intro h
    ext i
    have hh := congrFun h i
    change (mulI L x i : ℚ) / D = (b i : ℚ) at hh
    have hh' := (div_eq_iff (by exact_mod_cast hD : (D : ℚ) ≠ 0)).mp hh
    change mulI L x i = (D : ℤ) * b i
    exact_mod_cast hh'.trans (mul_comm _ _)
  · intro h
    rw [h]
    ext i
    change (((D : ℤ) * b i : ℤ) : ℚ) / D = b i
    push_cast
    field_simp

theorem dotQ_voltage {d : ℕ} (a x : IVec d) (D : ℕ) :
    dotQ (castQ a) (volts D x) = (dotI a x : ℚ) / D := by
  simp [dotQ, castQ, volts, dotI, Finset.sum_div, mul_div_assoc]

/-- Original rational voltages with their exact common denominator. The bound on
denominators is supplied by the determinant (or any integer clearing the inverse). -/
def RecoversRational {d k : ℕ} (L : Fin d → IVec d) (A : Fin k → IVec d) : Prop :=
  ∀ v : QVec d, ∀ b : IVec d, evalQ L v = castQ b →
    lcd v = (dotQ (castQ b) v).den.lcm (Finset.univ.lcm fun j => (dotQ (castQ (A j)) v).den)

theorem recovers_iff_rational {d k : ℕ} (T : ℕ) (L : Fin d → IVec d)
    (A : Fin k → IVec d) (hbound : ∀ v b, evalQ L v = castQ b → lcd v ∣ T) :
    Recovers T L A ↔ RecoversRational L A := by
  constructor
  · intro h v b hb
    obtain ⟨x, hx, hv⟩ := primitive_exists v
    let D := lcd v
    have hd : 0 < D := lcd_pos v
    have hxb := (scaled_system_iff L D hd.ne' x b).1 (hv ▸ hb)
    let O := (dotQ (castQ b) v).den.lcm (Finset.univ.lcm fun j => (dotQ (castQ (A j)) v).den)
    have dot_dvd (a : IVec d) : (dotQ (castQ a) v).den ∣ D := by
      rw [← hv, dotQ_voltage]
      exact (den_div_dvd_iff D D hd.ne' _).2 (dvd_mul_right _ _)
    have hOD : O ∣ D := Nat.lcm_dvd (dot_dvd b) (Finset.lcm_dvd fun j _ => dot_dvd (A j))
    have hdiv (a : IVec d) (ha : (dotQ (castQ a) v).den ∣ O) :
        (D : ℤ) ∣ (O : ℤ) * dotI a x := by
      rw [← hv, dotQ_voltage] at ha
      exact (den_div_dvd_iff O D hd.ne' _).1 ha
    have he : (D : ℤ) ∣ (O : ℤ) * dotI x b := by
      have hc : dotI b x = dotI x b := by simp [dotI, mul_comm]
      exact hc ▸ hdiv b (Nat.dvd_lcm_left _ _)
    have hr (j : Fin k) : (D : ℤ) ∣ (O : ℤ) * dotI (A j) x :=
      hdiv (A j) ((Finset.dvd_lcm (Finset.mem_univ j)).trans (Nat.dvd_lcm_right _ _))
    exact Nat.dvd_antisymm (h D hd (hbound v b hb) x b hxb hx O hOD he hr) hOD
  · intro h D hd hDT x b hl hx m hmd he hr
    have hv := h (volts D x) b ((scaled_system_iff L _ hd.ne' _ _).2 hl)
    rw [lcd_volts_eq D hd x hx] at hv
    rw [hv, Nat.lcm_dvd_iff, Finset.lcm_dvd_iff]
    constructor
    · rw [dotQ_voltage, den_div_dvd_iff m D hd.ne']
      simpa [dotI, mul_comm] using he
    · intro j hj
      rw [dotQ_voltage, den_div_dvd_iff m D hd.ne']
      exact hr j

#print axioms recovers_iff_rational


theorem determinant_clears_voltage {d : ℕ} (L : Matrix (Fin d) (Fin d) ℤ)
    (hdet : 0 < L.det) (v : QVec d) (b : IVec d) (h : evalQ L v = castQ b) :
    lcd v ∣ L.det.toNat := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hprod : L.adjugate.map f * L.map f = (L.det : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) := by
    rw [← Matrix.map_mul, Matrix.adjugate_mul]
    ext i j
    change f ((L.det • (1 : Matrix (Fin d) (Fin d) ℤ)) i j) =
      ((L.det : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ)) i j
    rw [Matrix.smul_apply, Matrix.smul_apply]
    have hZ : L.det • (1 : Matrix (Fin d) (Fin d) ℤ) i j =
        L.det * (1 : Matrix (Fin d) (Fin d) ℤ) i j := by
      exact zsmul_eq_mul _ _
    rw [hZ, map_mul, smul_eq_mul]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, f]
  have h' : (L.map f).mulVec v = castQ b := by
    change evalQ L v = _
    exact h
  have hden : (L.adjugate.map f).mulVec (castQ b) = (L.det : ℚ) • v := by
    rw [← h', Matrix.mulVec_mulVec, hprod, Matrix.smul_mulVec, Matrix.one_mulVec]
  apply (lcd_dvd_iff v L.det.toNat).2
  intro i
  have hi : (dotI (L.adjugate i) b : ℚ) = (L.det : ℚ) * v i := by
    have hcoord := congrFun hden i
    simpa [Matrix.mulVec, dotProduct, dotI, castQ, f, Pi.smul_apply, smul_eq_mul] using hcoord
  have hcast : (L.det.toNat : ℚ) = (L.det : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hdet.le
  rw [hcast, ← hi, Rat.den_intCast]

/-- Exact minimum number of fixed signed-integer linear voltage readings,
in addition to total energy, for every integer current.  This applies to the
reduced Laplacian of a connected graph (a symmetric integer matrix of
positive determinant), with no bounded-size hypothesis. -/
theorem a4_voltage_denominator {d : ℕ} (L : Matrix (Fin d) (Fin d) ℤ)
    (hdet : 0 < L.det) (sym : ∀ i j, L i j = L j i) :
    IsLeast {k : ℕ | ∃ A : Fin k → IVec d, RecoversRational L A}
      (L.det.toNat.primeFactors.sup (matrixDeficit L.det.toNat L)) := by
  have hT : L.det.toNat ≠ 0 := by omega
  have h := a4_scaled L.det.toNat hT L sym
  convert h using 1
  ext k
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro A
  exact (recovers_iff_rational L.det.toNat L A (determinant_clears_voltage L hdet)).symm

#print axioms a4_voltage_denominator

end VoltageDenominator

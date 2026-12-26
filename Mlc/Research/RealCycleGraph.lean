import Mlc.Research.RealRaySystem

/-!
# The puzzle of all rays at finitely many real cycles, for a real parameter

Let `x ∈ M` be real with all cycles repelling, and let `P` be a finite set of real periodic points with `f(P) ⊆ P` that does not contain the fixed point at which the
ray `0` lands. The periodic rays that land at `P` form a `RealSystem`; nothing has to be known on their angles. So Lemma T follows from the order of the critical
orbit and `P` on the line.

* `rq x`: the map `t ↦ t² + x` on the real line.
* `Lands.nonneg_of_zero`: if the ray `0` lands at a real point, this point is not negative.
* **`exists_realSystem`**: the system of all rays of a common period that land at `P`.
* `RealSystem.not_mem_piece`: a real point that falls on `P` after `n` steps cuts the pieces of depth `n`. So the pull-backs of the rays are used at every depth, and not
  only the letters of the orbit with respect to `±P`.
* **`parameterRealization_of_real_cycles`**: Lemma T from the order of the points on the line.

Step E1 of section 9 of `docs/plans/preperiodic_rays.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {x : ℝ}

/-- The quadratic map on the real line. -/
def rq (x t : ℝ) : ℝ := t ^ 2 + x

lemma continuous_rq (x : ℝ) : Continuous (rq x) := by unfold rq; fun_prop

lemma rq_neg (x t : ℝ) : rq x (-t) = rq x t := by simp only [rq, neg_sq]

lemma fc_ofReal (x t : ℝ) : fc (x : ℂ) (t : ℂ) = (rq x t : ℂ) := by rw [fc_eq, rq]; push_cast; ring

lemma iterate_fc_ofReal (x : ℝ) (n : ℕ) (t : ℝ) : (fc (x : ℂ))^[n] (t : ℂ) = ((rq x)^[n] t : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, fc_ofReal, Function.iterate_succ_apply']

lemma rorb_eq_iterate (x : ℝ) (n : ℕ) : rorb x n = (rq x)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-! ## The ray `0` -/

/-- **The ray `0` does not land at a negative number**: it is real and goes to `+∞`, and it does not meet `0`. -/
lemma Lands.nonneg_of_zero (hM : (x : ℂ) ∈ MandelbrotSet) {t : ℝ} (h : Lands (x : ℂ) 0 t) : 0 ≤ t := by
  by_contra ht
  have hG : eG (x : ℂ) = 1 := exp_green_zero_of_mem hM
  have hcont : ContinuousOn (fun s : ℝ => (dynRay (x : ℂ) 0 s).re) (Ioi 1) :=
    Complex.continuous_re.comp_continuousOn (hG ▸ continuousOn_dynRay_level (x : ℂ) 0)
  have hre : Tendsto (fun s : ℝ => (dynRay (x : ℂ) 0 s).re) (𝓝[>] 1) (𝓝 t) := by
    have := (Complex.continuous_re.tendsto (t : ℂ)).comp h
    rwa [Complex.ofReal_re] at this
  obtain ⟨s₀, h3, h4⟩ := ((hre.eventually (gt_mem_nhds (not_le.1 ht))).and self_mem_nhdsWithin).exists
  obtain ⟨s₁, h5, h6, -⟩ := exists_far hM 0
  obtain ⟨s, hs, h0⟩ := (isPreconnected_Ioi.image _ hcont).Icc_subset ⟨s₀, h4, rfl⟩ ⟨s₁, h5, rfl⟩ (⟨h3.le, h6.le⟩ : (0 : ℝ) ∈ Icc _ _)
  have h7 : dynRay (x : ℂ) 0 s = 0 := Complex.ext h0 (dynRay_zero_im hM hs)
  have h8 := green_dynRay (c := (x : ℂ)) (ξ := 0) (s := s) (by rw [exp_green_zero_of_mem hM]; exact hs)
  rw [h7, (green_function_eq_zero_iff_mem_K _ 0).2 (zero_mem_K hM)] at h8
  exact (Real.log_pos hs).ne h8

lemma Lands.rq_real (hM : (x : ℂ) ∈ MandelbrotSet) {φ t : ℝ} (h : Lands (x : ℂ) φ t) : Lands (x : ℂ) (2 * φ) (rq x t : ℝ) := by
  have := h.iterate hM 1
  rwa [pow_one, Function.iterate_one, fc_ofReal] at this

/-! ## The system -/

/-- A finite forward invariant set of real periodic points, without the landing point of the ray `0`. -/
structure RealCycles (x : ℝ) (P : Set ℝ) : Prop where
  fin : P.Finite
  maps : ∀ t ∈ P, rq x t ∈ P
  per : ∀ t ∈ P, ∃ n, 1 ≤ n ∧ (rq x)^[n] t = t
  beta : ∀ t ∈ P, rq x t = t → t < 0

lemma RealCycles.union {P Q : Set ℝ} (hP : RealCycles x P) (hQ : RealCycles x Q) : RealCycles x (P ∪ Q) where
  fin := hP.fin.union hQ.fin
  maps t ht := ht.imp (hP.maps t) (hQ.maps t)
  per t ht := ht.elim (hP.per t) (hQ.per t)
  beta t ht := ht.elim (hP.beta t) (hQ.beta t)

/-- `P` and `-P` are disjoint, if `0 ∉ P`. -/
lemma RealCycles.neg_not_mem {P : Set ℝ} (hP : RealCycles x P) (h0 : (0 : ℝ) ∉ P) {t : ℝ} (ht : t ∈ P) : -t ∉ P := by
  intro ht'
  obtain ⟨n, hn, e⟩ := hP.per t ht
  obtain ⟨m, hm, e'⟩ := hP.per _ ht'
  have e1 : (rq x)^[n * m] t = t := (show Function.IsPeriodicPt (rq x) n t from e).mul_const m
  have e2 : (rq x)^[n * m] (-t) = -t := (show Function.IsPeriodicPt (rq x) m (-t) from e').const_mul n
  obtain ⟨k, hk⟩ : ∃ k, n * m = k + 1 := ⟨n * m - 1, by have := Nat.mul_pos hn hm; omega⟩
  rw [hk, Function.iterate_succ_apply] at e1 e2
  rw [rq_neg, e1] at e2
  exact h0 (by rwa [show (0 : ℝ) = t by linarith])

/-- No ray `0` lands at `P`. -/
lemma RealCycles.not_lands_zero {P : Set ℝ} (hP : RealCycles x P) (hM : (x : ℂ) ∈ MandelbrotSet) {t : ℝ} (ht : t ∈ P) : ¬ Lands (x : ℂ) 0 t := by
  intro h
  have h1 := h.rq_real hM
  rw [mul_zero] at h1
  exact absurd (h.nonneg_of_zero hM) (not_le.2 (hP.beta t ht (Complex.ofReal_injective (tendsto_nhds_unique h1 h))))

lemma pow_mul_period {φ : ℝ} {m : ℕ} (h : ∃ j : ℤ, (2 : ℝ) ^ m * φ = φ + j) (k : ℕ) : ∃ j : ℤ, (2 : ℝ) ^ (m * k) * φ = φ + j := by
  obtain ⟨j, hj⟩ := h
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨j + 2 ^ m * l, by rw [Nat.mul_succ, pow_add]; push_cast; linear_combination 2 ^ m * hl + hj⟩

/-- A common period of a ray at every point of `P`. -/
lemma RealCycles.exists_period {P : Set ℝ} (hP : RealCycles x P) (hM : (x : ℂ) ∈ MandelbrotSet) (hrep : AllCyclesRepelling (x : ℂ)) :
    ∃ N, 1 ≤ N ∧ ∀ t ∈ P, ∃ φ : ℝ, (∃ j : ℤ, (2 : ℝ) ^ N * φ = φ + j) ∧ Lands (x : ℂ) φ t := by
  have h1 : ∀ t ∈ P, ∃ (φ : ℝ) (m : ℕ), 1 ≤ m ∧ (∃ j : ℤ, (2 : ℝ) ^ m * φ = φ + j) ∧ Lands (x : ℂ) φ t := fun t ht => by
    obtain ⟨n, hn, e⟩ := hP.per t ht
    have hz : (fc (x : ℂ))^[n] (t : ℂ) = t := by rw [iterate_fc_ofReal, e]
    exact exists_ray_lands_of_repelling hM hz (hrep n hn _ hz)
  choose! φ m hm hj hl using h1
  refine ⟨∏ t ∈ hP.fin.toFinset, m t, Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun t ht => by have := hm t (hP.fin.mem_toFinset.1 ht); omega), fun t ht => ⟨φ t, ?_, hl t ht⟩⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (hP.fin.mem_toFinset.2 ht)
  rw [hk]
  exact pow_mul_period (hj t ht) k

/-- The angles in `[0, 1)` of the period `N` whose rays land at `P`. -/
def cycleIdx (x : ℝ) (P : Set ℝ) (N : ℕ) : Set ℝ :=
  {φ | 0 ≤ φ ∧ φ < 1 ∧ (∃ j : ℤ, (2 : ℝ) ^ N * φ = φ + j) ∧ ∃ t ∈ P, Lands (x : ℂ) φ t}

lemma finite_cycleIdx (x : ℝ) (P : Set ℝ) {N : ℕ} (hN : 1 ≤ N) : (cycleIdx x P N).Finite := by
  have h1 : (1 : ℝ) < 2 ^ N := one_lt_pow₀ (by norm_num) (by omega)
  refine ((finite_Icc (0 : ℤ) (2 ^ N)).image fun j : ℤ => (j : ℝ) / (2 ^ N - 1)).subset ?_
  rintro φ ⟨h0, h2, ⟨j, hj⟩, -⟩
  refine ⟨j, ⟨?_, ?_⟩, ?_⟩
  · have : (0 : ℝ) ≤ j := by nlinarith
    exact_mod_cast this
  · have : (j : ℝ) ≤ 2 ^ N := by nlinarith
    exact_mod_cast this
  · show (j : ℝ) / (2 ^ N - 1) = φ
    rw [div_eq_iff (by linarith)]; linarith

/-- The angle modulo `1`. -/
lemma fract_mem_cycleIdx {P : Set ℝ} {N : ℕ} {φ t : ℝ} (hj : ∃ j : ℤ, (2 : ℝ) ^ N * φ = φ + j) (ht : t ∈ P) (hl : Lands (x : ℂ) φ t) :
    Int.fract φ ∈ cycleIdx x P N := by
  obtain ⟨j, hj⟩ := hj
  have e : Int.fract φ = φ + ((-⌊φ⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  refine ⟨Int.fract_nonneg _, Int.fract_lt_one _, ⟨j - 2 ^ N * ⌊φ⌋ + ⌊φ⌋, ?_⟩, t, ht, by rw [e]; exact hl.add_int _⟩
  rw [e]; push_cast; linear_combination hj

/-- **The system of the rays at finitely many real cycles.** Every point of `P` is the landing point of a ray of the system, and every landing point is in `P`. -/
theorem exists_realSystem {P : Set ℝ} (hP : RealCycles x P) (hM : (x : ℂ) ∈ MandelbrotSet) (hrep : AllCyclesRepelling (x : ℂ)) :
    ∃ (I : Type) (_ : Finite I) (σ : I → I) (θ : I → ℝ) (a : I → ℝ) (N : ℕ), RealSystem x σ θ a N ∧ range a = P := by
  obtain ⟨N, hN, hφ⟩ := hP.exists_period hM hrep
  have hfin : Finite (cycleIdx x P N) := (finite_cycleIdx x P hN).to_subtype
  have hdbl : ∀ φ ∈ cycleIdx x P N, Int.fract (2 * φ) ∈ cycleIdx x P N := by
    rintro φ ⟨-, -, ⟨j, hj⟩, t, ht, hl⟩
    exact fract_mem_cycleIdx ⟨2 * j, by push_cast; linear_combination 2 * hj⟩ (hP.maps t ht) (hl.rq_real hM)
  choose a ha hla using fun φ : cycleIdx x P N => φ.2.2.2.2
  set σ : cycleIdx x P N → cycleIdx x P N := fun φ => ⟨Int.fract (2 * φ), hdbl _ φ.2⟩ with hσ
  have hit : ∀ n (φ : cycleIdx x P N), ((σ^[n] φ : cycleIdx x P N) : ℝ) = Int.fract (2 ^ n * (φ : ℝ)) := fun n φ => by
    induction n with
    | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]; exact (Int.fract_eq_self.2 ⟨φ.2.1, φ.2.2.1⟩).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      show Int.fract (2 * ((σ^[n] φ : cycleIdx x P N) : ℝ)) = _
      rw [ih, Int.fract_eq_fract]
      exact ⟨-(2 * ⌊2 ^ n * (φ : ℝ)⌋), by rw [Int.fract, pow_succ]; push_cast; ring⟩
  have hun : ∀ (φ : cycleIdx x P N) (ψ t : ℝ), (∃ k : ℤ, ψ = φ + k) → Lands (x : ℂ) ψ t → a φ = t := by
    rintro φ ψ t ⟨k, rfl⟩ h
    exact Complex.ofReal_injective (tendsto_nhds_unique ((hla φ).add_int k) h)
  refine ⟨cycleIdx x P N, hfin, σ, (↑), a, N, ⟨hM, fun φ => ⟨-⌊2 * (φ : ℝ)⌋, ?_⟩, hN, fun φ => Subtype.ext ?_, hla, fun φ => ?_, fun φ => ?_⟩, ?_⟩
  · show Int.fract (2 * (φ : ℝ)) = _
    rw [Int.fract]; push_cast; ring
  · obtain ⟨j, hj⟩ := φ.2.2.2.1
    rw [hit, hj, Int.fract_add_intCast]
    exact Int.fract_eq_self.2 ⟨φ.2.1, φ.2.2.1⟩
  · obtain ⟨j, hj⟩ := φ.2.2.2.1
    exact hrep N hN _ (iterate_fixed_of_landing hM hj (hla φ))
  · -- the pair of rays
    obtain ⟨φ, h0, h1, ⟨j, hj⟩, t, ht, hl⟩ := φ
    have hat := hun ⟨φ, h0, h1, ⟨j, hj⟩, t, ht, hl⟩ φ t ⟨0, by simp⟩ hl
    have n0 : φ ≠ 0 := fun e => hP.not_lands_zero hM ht (by rwa [e] at hl)
    have n1 : φ ≠ 1 / 2 := fun e => by
      have h2 := (hl.rq_real hM).add_int (-1)
      rw [e, show (2 : ℝ) * (1 / 2) + ((-1 : ℤ) : ℝ) = 0 by push_cast; norm_num] at h2
      exact hP.not_lands_zero hM (hP.maps t ht) h2
    have hl' : Lands (x : ℂ) (1 - φ) t := by
      have := (hl.conj_real hM).add_int 1
      rwa [show -φ + ((1 : ℤ) : ℝ) = 1 - φ by push_cast; ring] at this
    have hm : 1 - φ ∈ cycleIdx x P N :=
      ⟨by linarith, by linarith [lt_of_le_of_ne h0 n0.symm], ⟨2 ^ N - 1 - j, by push_cast; linear_combination -hj⟩, t, ht, hl'⟩
    have hat' := hun ⟨1 - φ, hm⟩ (1 - φ) t ⟨0, by simp⟩ hl'
    rcases lt_or_gt_of_ne n1 with h2 | h2
    · exact ⟨φ, lt_of_le_of_ne h0 n0.symm, h2, ⟨_, 0, by simp, rfl⟩, ⟨⟨1 - φ, hm⟩, -1, by push_cast; ring, hat'.trans hat.symm⟩, 0, Or.inl (by simp)⟩
    · exact ⟨1 - φ, by linarith, by linarith, ⟨⟨1 - φ, hm⟩, 0, by simp, hat'.trans hat.symm⟩, ⟨_, -1, by push_cast; ring, rfl⟩, 1,
        Or.inr (by push_cast; ring)⟩
  · refine Subset.antisymm (range_subset_iff.2 ha) fun t ht => ?_
    obtain ⟨φ, hj, hl⟩ := hφ t ht
    exact ⟨⟨_, fract_mem_cycleIdx hj ht hl⟩, hun _ φ t ⟨⌊φ⌋, (Int.fract_add_floor φ).symm⟩ hl⟩

/-! ## The cuts of every depth -/

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {a : I → ℝ} {p : ℕ}

/-- The pair of rays at a real point that falls on a landing point after `n` steps. -/
lemma RealSystem.exists_pair (h : RealSystem x σ θ a p) {n : ℕ} {t : ℝ} {i : I} (ht : (rq x)^[n] t = a i) :
    ∃ φ, 0 < φ ∧ φ < 1 / 2 ∧ Lands (x : ℂ) φ t ∧ ∀ z ∈ pairSet x φ t, (fc (x : ℂ))^[n] z ∈ sysGraph σ θ (x : ℂ) := by
  obtain ⟨φ₀, h0, h1, ⟨j, k, e, hj⟩, ⟨j', k', e', hj'⟩, -⟩ := h.half i
  have hl0 : Lands (x : ℂ) φ₀ (a i) := by rw [e, ← hj]; exact (h.lands j).add_int k
  have hG : ∀ {s : ℝ}, 1 < s → Real.exp (green_function (x : ℂ) 0) < s := fun hs => by rw [exp_green_zero_of_mem h.mem]; exact hs
  -- `φ₀` is periodic
  have hper : ∃ m : ℤ, (2 : ℝ) ^ p * φ₀ = φ₀ + m := by
    have h2 : ∀ n, ∃ m : ℤ, θ (σ^[n] j) = 2 ^ n * θ j + m := fun n => by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨m', hm'⟩ := h.angle (σ^[n] j)
        exact ⟨2 * m + m', by rw [Function.iterate_succ_apply', hm', hm, pow_succ]; push_cast; ring⟩
    obtain ⟨m, hm⟩ := h2 p
    rw [h.per] at hm
    exact ⟨2 ^ p * k - m - k, by rw [e]; push_cast; linear_combination -hm⟩
  obtain ⟨m, hm⟩ := hper
  obtain ⟨ψ, ⟨l, hψ⟩, hlψ⟩ := exists_lands_of_iterate h.mem h.one_le hm n (t : ℂ) (by rw [iterate_fc_ofReal, ht]; exact hl0)
  -- the images of the rays `±ψ`
  have himg : ∀ s : ℝ, 1 < s → (fc (x : ℂ))^[n] (dynRay (x : ℂ) ψ s) ∈ sysGraph σ θ (x : ℂ) ∧ (fc (x : ℂ))^[n] (dynRay (x : ℂ) (-ψ) s) ∈ sysGraph σ θ (x : ℂ) := by
    intro s hs
    have hs' : (1 : ℝ) < s ^ 2 ^ n := one_lt_pow₀ hs (pow_ne_zero _ two_ne_zero)
    have hs0 : (0 : ℝ) < s ^ 2 ^ n := by linarith
    rw [iterate_dynRay _ _ _ _ (hG hs), iterate_dynRay _ _ _ _ (hG hs), h.system.graph_eq]
    constructor
    · refine ⟨j, Or.inr ⟨_, hs', ?_⟩⟩
      rw [hψ, e, show θ j + (k : ℝ) + (l : ℝ) = θ j + ((k + l : ℤ) : ℝ) by push_cast; ring]
      exact dynRay_add_int _ _ _ hs0
    · refine ⟨j', Or.inr ⟨_, hs', ?_⟩⟩
      rw [show (2 : ℝ) ^ n * -ψ = θ j' + ((k' - l : ℤ) : ℝ) by push_cast; linear_combination -hψ + e']
      exact dynRay_add_int _ _ _ hs0
  have ht' : (fc (x : ℂ))^[n] (t : ℂ) ∈ sysGraph σ θ (x : ℂ) := by
    rw [iterate_fc_ofReal, ht, h.system.graph_eq]; exact ⟨i, Or.inl rfl⟩
  -- the angle is not in `½ℤ`
  have hsin : ∀ m : ℤ, 2 * ψ ≠ m := by
    intro m hm'
    have h2 : ∀ q : ℤ, 2 * φ₀ ≠ q := fun q hq => by
      have h3 : (0 : ℝ) < q := by linarith
      have h4 : (q : ℝ) < 1 := by linarith
      have h5 : (0 : ℤ) < q := by exact_mod_cast h3
      have h6 : q < (1 : ℤ) := by exact_mod_cast h4
      omega
    exact h2 (2 ^ n * m - 2 * l) (by push_cast; rw [← hm']; linear_combination -2 * hψ)
  -- the angle modulo `1` and the sign
  have hflo := Int.fract_nonneg ψ
  have hfl1 := Int.fract_lt_one ψ
  have hfe : ψ = Int.fract ψ + (⌊ψ⌋ : ℝ) := (Int.fract_add_floor ψ).symm
  have hfl : Int.fract ψ = ψ + ((-⌊ψ⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hnf0 : Int.fract ψ ≠ 0 := fun e0 => hsin (2 * ⌊ψ⌋) (by push_cast; linarith)
  have hnf1 : Int.fract ψ ≠ 1 / 2 := fun e0 => hsin (1 + 2 * ⌊ψ⌋) (by push_cast; linarith)
  have hlf : Lands (x : ℂ) (Int.fract ψ) t := by rw [hfl]; exact hlψ.add_int _
  have hE : ∀ s : ℝ, 1 < s → dynRay (x : ℂ) (Int.fract ψ) s = dynRay (x : ℂ) ψ s ∧ dynRay (x : ℂ) (-Int.fract ψ) s = dynRay (x : ℂ) (-ψ) s := fun s hs => by
    have hs0 : (0 : ℝ) < s := by linarith
    refine ⟨by rw [hfl]; exact dynRay_add_int _ _ _ hs0, ?_⟩
    rw [show -Int.fract ψ = -ψ + (⌊ψ⌋ : ℝ) by linarith]; exact dynRay_add_int _ _ _ hs0
  rcases lt_or_gt_of_ne hnf1 with h2 | h2
  · refine ⟨Int.fract ψ, lt_of_le_of_ne hflo hnf0.symm, h2, hlf, ?_⟩
    rintro z (rfl | ⟨s, hs, rfl | rfl⟩)
    · exact ht'
    · rw [(hE s hs).1]; exact (himg s hs).1
    · rw [(hE s hs).2]; exact (himg s hs).2
  · have hs1 : ∀ s : ℝ, 1 < s → dynRay (x : ℂ) (1 - Int.fract ψ) s = dynRay (x : ℂ) (-ψ) s ∧ dynRay (x : ℂ) (-(1 - Int.fract ψ)) s = dynRay (x : ℂ) ψ s := fun s hs => by
      have hs0 : (0 : ℝ) < s := by linarith
      rw [← (hE s hs).1, ← (hE s hs).2]
      constructor
      · rw [show 1 - Int.fract ψ = -Int.fract ψ + ((1 : ℤ) : ℝ) by push_cast; ring]; exact dynRay_add_int _ _ _ hs0
      · rw [show -(1 - Int.fract ψ) = Int.fract ψ + ((-1 : ℤ) : ℝ) by push_cast; ring]; exact dynRay_add_int _ _ _ hs0
    refine ⟨1 - Int.fract ψ, by linarith, by linarith, ?_, ?_⟩
    · have := (hlf.conj_real h.mem).add_int 1
      rwa [show -Int.fract ψ + ((1 : ℤ) : ℝ) = 1 - Int.fract ψ by push_cast; ring] at this
    rintro z (rfl | ⟨s, hs, rfl | rfl⟩)
    · exact ht'
    · rw [(hs1 s hs).1]; exact (himg s hs).2
    · rw [(hs1 s hs).2]; exact (himg s hs).1

/-- **A real point that falls on a landing point after `n` steps cuts the pieces of depth `n`.** -/
theorem RealSystem.not_mem_piece [Finite I] (h : RealSystem x σ θ a p) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {b : ℝ} {i : I} (hb : (rq x)^[n] b = a i) {t u : ℝ}
    (hbt : Btw b t u) : (u : ℂ) ∉ (h.system.base hρ).piece n t := by
  intro hm
  obtain ⟨φ, h0, h1, hl, hsub⟩ := h.exists_pair hb
  have hJ : JoinedIn (pairSet x φ b)ᶜ (t : ℂ) u := by
    have hpc : IsPathConnected ((h.system.base hρ).piece n t) :=
      ((h.system.base hρ).isOpen_domain n).connectedComponentIn.isConnected_iff_isPathConnected.1 ⟨⟨_, hm⟩, isPreconnected_connectedComponentIn⟩
    refine (hpc.joinedIn _ ((h.system.base hρ).mem_piece_self (connectedComponentIn_nonempty_iff.1 ⟨_, hm⟩)) _ hm).mono fun y hy hp => ?_
    exact ((h.system.base hρ).piece_subset_domain n _ hy).2 (hsub y hp)
  rcases hbt with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact real_pair_separation h.mem h0 h1 hl h2 h3 hJ
  · exact real_pair_separation h.mem h0 h1 hl h2 h3 hJ.symm

/-! ## Lemma T -/

/-- **Lemma T from the order on the line, for the rays at finitely many real cycles.** Let `x ∈ M` be real with all cycles repelling. Let the critical orbit miss
the cycles `P`; for every `j ≥ 1` let some point between `0` and `z_j` fall on `P`; and for two points `u < v` of `P` such that no point of `P` is in `(-v, -u)`, let the critical
orbit be infinitely often in `(-v, -u)`. -/
theorem parameterRealization_of_real_cycles {P : Set ℝ} (hP : RealCycles x P) (hM : (x : ℂ) ∈ MandelbrotSet) (hrep : AllCyclesRepelling (x : ℂ))
    (h0 : ∀ n, (rq x)^[n] 0 ∉ P) (hf : ∀ j, 1 ≤ j → ∃ s n, Btw s 0 ((rq x)^[j] 0) ∧ (rq x)^[n] s ∈ P) {u v : ℝ} (hu : u ∈ P) (hv : v ∈ P)
    (hgap : ∀ t ∈ P, t ∉ Ioo (-v) (-u)) (hB : ∃ᶠ n in atTop, (rq x)^[n] 0 ∈ Ioo (-v) (-u)) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud) := by
  obtain ⟨I, hI, σ, θ, a, N, h, hr⟩ := exists_realSystem hP hM hrep
  have haP : ∀ i, a i ∈ P := fun i => hr ▸ mem_range_self i
  have hPa : ∀ t ∈ P, ∃ i, a i = t := fun t ht => by rw [← hr] at ht; exact ht
  have : Nonempty I := ⟨(hPa u hu).choose⟩
  have hy : ∀ N, (0 : ℂ) ∈ (h.system.base one_pos).domain N := fun N => by
    refine PuzzleBase.mem_domain_of_mem_K _ (zero_mem_K h.mem) fun hm => ?_
    rw [iterate_eq_rorb] at hm
    obtain ⟨i, hi⟩ := h.real_mem_graph hm
    exact h0 N (by rw [← rorb_eq_iterate, hi]; exact haP i)
  have htwo : ∀ i, ∃ j, (a j : ℂ) = a i ∧ ∀ l : ℤ, θ j ≠ θ i + l := h.two
  have hfin : ∀ j, 1 ≤ j → ∃ n, (fc (x : ℂ))^[j] 0 ∉ (h.system.base one_pos).piece n 0 := fun j hj => by
    obtain ⟨s, n, hs, hn⟩ := hf j hj
    obtain ⟨i, hi⟩ := hPa _ hn
    refine ⟨n, ?_⟩
    have := h.not_mem_piece one_pos hi.symm hs
    rwa [← rorb_eq_iterate, ← iterate_eq_rorb, Complex.ofReal_zero] at this
  have hgood : ¬ CriticalTrapped (h.system.base one_pos) := by
    rw [not_criticalTrapped_iff]
    intro X
    obtain ⟨n, hn, h1, h2⟩ := frequently_atTop.1 hB X
    refine ⟨n, hn, ?_⟩
    rw [iterate_eq_rorb, rorb_eq_iterate]
    refine h.closure_piece_disjoint one_pos fun i => ?_
    have h00 : (0 : ℝ) ∉ P := h0 0
    have hne : ∀ w ∈ P, -a i ≠ w := fun w hw e => hP.neg_not_mem h00 (haP i) (e ▸ hw)
    rcases lt_or_gt_of_ne (hne u hu) with h3 | h3
    · obtain ⟨k, hk⟩ := hPa u hu
      exact ⟨k, Or.inr ⟨by rw [hk]; exact h3, by rw [hk]; linarith⟩⟩
    · rcases lt_or_gt_of_ne (hne v hv) with h4 | h4
      · exact absurd ⟨by linarith, by linarith⟩ (hgap _ (haP i))
      · obtain ⟨k, hk⟩ := hPa v hv
        exact ⟨k, Or.inl ⟨by rw [hk]; linarith, by rw [hk]; exact h4⟩⟩
  exact nonempty_parameterRealization_of_rays h.mem h.angle h.one_le h.per h.lands h.rep htwo one_pos hy hfin hgood bud

end

end MLC.Quadratic

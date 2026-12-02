import Mathlib

/-!
# The wandering-set inequality of the hyperbolic-area method

Ye (arXiv:2609.23834), Buff and Petersen (arXiv:2610.33328, Lemma 1) prove that a wandering
compact set of a polynomial or rational map has zero area by comparing three hyperbolic area
measures: `σ` (the area of the hyperbolic metric of `ℂ ∖ Y`), `ρ` (the area of `ℂ ∖ X`, with
`X ⊂ Y` and `Y ∖ X` a single point) and the pull-back `f^* σ`. This module proves the measure
theoretic core of that argument, with no hyperbolic geometry in it.

* `wandering_core`: let `K` be measurable with the orbit `K' = ⋃_{j ≥ 1} f^j(K)` measurable and
  disjoint from `K`. If `ρ ≤ f^* σ` on `K ∪ K'` (in the form `ρ E ≤ σ (f '' E)`), the defect
  `σ - ρ` is a measure `ν` (`σ E ≤ ρ E + ν E`) and `ρ K' < ∞`, then `ρ K ≤ ν K'`.
* `wandering_window`: the same estimate when only the first `N` images of `K` are used
  (partial invariance: the orbit is followed for `N` returns). The estimate acquires the tail term
  `σ (f^{N+1} K)`, and this term is the reason why the argument does not apply to partially
  invariant hulls.
* `measure_eq_zero_of_large_density`, `measure_eq_zero_of_wandering_densities`: if for every `n`
  the areas have densities `r_n²` that tend to infinity on `K`, and the defects have total mass at
  most `M`, then `K` is null. This is the conclusion of Petersen's Theorem 1 once the hyperbolic
  metrics of `ℂ ∖ X_n` are available: `ν_n = σ_n - ρ_n` has mass `2π` (Gauss–Bonnet), and the
  density of `ρ_n` tends to infinity on the Julia set (density of repelling periodic points).
* Two small models show that the hypotheses are met and sharp (`wandering_core_sharp`), and that
  the finiteness of `ρ K'` cannot be dropped (`not_wandering_core_without_finiteness`).

What is not proved: that the hyperbolic metrics of `ℂ ∖ X` for finite `X` exist, their Gauss–Bonnet
area `2π (|X| - 1)`, the monotonicity `ρ ≤ σ` and `ρ ≤ f^* σ` (Schwarz–Pick for an inclusion and
for a covering), and the dynamics (density of repelling cycles, wandering of the nested intersection
`K_∞`). Mathlib has no hyperbolic metric of a punctured plane.
-/

namespace MLC.Research.WV2

open MeasureTheory Set ENNReal

noncomputable section

section Orbits

variable {α : Type*}

/-- The forward images of `K` after the first step: `K' = ⋃_{j ≥ 1} f^j (K)`. -/
def tail (f : α → α) (K : Set α) : Set α := ⋃ j : ℕ, f^[j + 1] '' K

/-- The first `N` forward images of `K` after the first step: `⋃_{1 ≤ j ≤ N} f^j (K)`. -/
def tailN (f : α → α) (K : Set α) (N : ℕ) : Set α := ⋃ j ∈ Finset.range N, f^[j + 1] '' K

/-- `f` maps `K ∪ K'` onto `K'`. -/
lemma image_union_tail (f : α → α) (K : Set α) : f '' (K ∪ tail f K) = tail f K := by
  ext y
  simp only [tail, mem_image, mem_union, mem_iUnion]
  constructor
  · rintro ⟨x, hx | ⟨j, z, hz, rfl⟩, rfl⟩
    · exact ⟨0, x, hx, rfl⟩
    · exact ⟨j + 1, z, hz, Function.iterate_succ_apply' f (j + 1) z⟩
  · rintro ⟨j, z, hz, rfl⟩
    cases j with
    | zero => exact ⟨z, Or.inl hz, rfl⟩
    | succ j =>
      exact ⟨f^[j + 1] z, Or.inr ⟨j, z, hz, rfl⟩, (Function.iterate_succ_apply' f (j + 1) z).symm⟩

/-- With a window of `N` images, `f` maps `K ∪ K'_N` into `K'_N ∪ f^{N+1} (K)`. -/
lemma image_union_tailN_subset (f : α → α) (K : Set α) (N : ℕ) :
    f '' (K ∪ tailN f K N) ⊆ tailN f K N ∪ f^[N + 1] '' K := by
  rintro _ ⟨x, hx | hx, rfl⟩
  · by_cases hN : 0 < N
    · left
      simp only [tailN, mem_iUnion, Finset.mem_range]
      exact ⟨0, hN, x, hx, rfl⟩
    · right
      obtain rfl : N = 0 := by omega
      exact ⟨x, hx, rfl⟩
  · simp only [tailN, mem_iUnion, Finset.mem_range] at hx
    obtain ⟨j, hj, z, hz, rfl⟩ := hx
    by_cases h : j + 1 < N
    · left
      simp only [tailN, mem_iUnion, Finset.mem_range]
      exact ⟨j + 1, h, z, hz, Function.iterate_succ_apply' f (j + 1) z⟩
    · right
      obtain rfl : N = j + 1 := by omega
      exact ⟨z, hz, Function.iterate_succ_apply' f (j + 1) z⟩

end Orbits

section Core

variable {α : Type*} [MeasurableSpace α]

/-- **The wandering-set inequality** (Ye, Buff, Petersen). Let `K` be measurable, with measurable
orbit `K' = ⋃_{j ≥ 1} f^j (K)` disjoint from `K`. Assume `ρ ≤ f^* σ` on `K ∪ K'` (in the form
`ρ E ≤ σ (f '' E)`), that the defect `σ - ρ` is dominated by a measure `ν`, and that `ρ K' < ∞`.
Then `ρ K ≤ ν K'`. -/
theorem wandering_core {ρ σ ν : Measure α} {f : α → α} {K : Set α} (hK : MeasurableSet K)
    (hK' : MeasurableSet (tail f K)) (hdisj : Disjoint K (tail f K))
    (hdom : ∀ E, E ⊆ K ∪ tail f K → MeasurableSet E → ρ E ≤ σ (f '' E))
    (hdef : ∀ E, MeasurableSet E → σ E ≤ ρ E + ν E) (hfin : ρ (tail f K) ≠ ∞) :
    ρ K ≤ ν (tail f K) := by
  have h1 : ρ (K ∪ tail f K) = ρ K + ρ (tail f K) := measure_union hdisj hK'
  have h2 : ρ (K ∪ tail f K) ≤ σ (tail f K) := by
    have := hdom (K ∪ tail f K) subset_rfl (hK.union hK')
    rwa [image_union_tail] at this
  have h3 : σ (tail f K) ≤ ρ (tail f K) + ν (tail f K) := hdef _ hK'
  have h4 : ρ K + ρ (tail f K) ≤ ν (tail f K) + ρ (tail f K) :=
    calc ρ K + ρ (tail f K) = ρ (K ∪ tail f K) := h1.symm
      _ ≤ σ (tail f K) := h2
      _ ≤ ρ (tail f K) + ν (tail f K) := h3
      _ = ν (tail f K) + ρ (tail f K) := add_comm _ _
  exact (ENNReal.add_le_add_iff_right hfin).1 h4

/-- The wandering-set inequality with the total mass of the defect: `ρ K ≤ M`. -/
theorem wandering_core_le {ρ σ ν : Measure α} {f : α → α} {K : Set α} {M : ℝ≥0∞}
    (hK : MeasurableSet K) (hK' : MeasurableSet (tail f K)) (hdisj : Disjoint K (tail f K))
    (hdom : ∀ E, E ⊆ K ∪ tail f K → MeasurableSet E → ρ E ≤ σ (f '' E))
    (hdef : ∀ E, MeasurableSet E → σ E ≤ ρ E + ν E) (hfin : ρ (tail f K) ≠ ∞)
    (hν : ν univ ≤ M) : ρ K ≤ M :=
  (wandering_core hK hK' hdisj hdom hdef hfin).trans
    ((measure_mono (subset_univ _)).trans hν)

/-- **Partial invariance: the estimate with a window of `N` images.** Only `K, f K, …, f^N K` are
used, `K` is disjoint from `f K ∪ ⋯ ∪ f^N K`, and the inequality `ρ ≤ f^* σ` is assumed on
`K ∪ ⋯ ∪ f^N K`. The conclusion has the tail term `σ (f^{N+1} K)`, which the wandering of the whole
orbit makes disappear: for a hull that is invariant only up to `N` returns it is the obstruction. -/
theorem wandering_window {ρ σ ν : Measure α} {f : α → α} {K : Set α} {N : ℕ}
    (hK : MeasurableSet K) (hKN : MeasurableSet (tailN f K N))
    (hdisj : Disjoint K (tailN f K N))
    (hdom : ∀ E, E ⊆ K ∪ tailN f K N → MeasurableSet E → ρ E ≤ σ (f '' E))
    (hdef : ∀ E, MeasurableSet E → σ E ≤ ρ E + ν E) (hfin : ρ (tailN f K N) ≠ ∞) :
    ρ K ≤ ν (tailN f K N) + σ (f^[N + 1] '' K) := by
  have h1 : ρ (K ∪ tailN f K N) = ρ K + ρ (tailN f K N) := measure_union hdisj hKN
  have h2 : ρ (K ∪ tailN f K N) ≤ σ (tailN f K N ∪ f^[N + 1] '' K) :=
    (hdom (K ∪ tailN f K N) subset_rfl (hK.union hKN)).trans
      (measure_mono (image_union_tailN_subset f K N))
  have h3 : σ (tailN f K N ∪ f^[N + 1] '' K) ≤ σ (tailN f K N) + σ (f^[N + 1] '' K) :=
    measure_union_le _ _
  have h4 : σ (tailN f K N) ≤ ρ (tailN f K N) + ν (tailN f K N) := hdef _ hKN
  have h5 : ρ K + ρ (tailN f K N) ≤
      (ν (tailN f K N) + σ (f^[N + 1] '' K)) + ρ (tailN f K N) :=
    calc ρ K + ρ (tailN f K N) = ρ (K ∪ tailN f K N) := h1.symm
      _ ≤ σ (tailN f K N) + σ (f^[N + 1] '' K) := h2.trans h3
      _ ≤ (ρ (tailN f K N) + ν (tailN f K N)) + σ (f^[N + 1] '' K) := by gcongr
      _ = (ν (tailN f K N) + σ (f^[N + 1] '' K)) + ρ (tailN f K N) := by ring
  exact (ENNReal.add_le_add_iff_right hfin).1 h5

/-- **A measure that is not contracted by `f` has no wandering set of finite orbit measure**
(the case `ν = 0`, `σ = ρ`: Poincaré recurrence for a subinvariant measure). -/
theorem wandering_null_of_subinvariant {ρ : Measure α} {f : α → α} {K : Set α}
    (hK : MeasurableSet K) (hK' : MeasurableSet (tail f K)) (hdisj : Disjoint K (tail f K))
    (hdom : ∀ E, E ⊆ K ∪ tail f K → MeasurableSet E → ρ E ≤ ρ (f '' E))
    (hfin : ρ (tail f K) ≠ ∞) : ρ K = 0 := by
  have := wandering_core (ν := 0) hK hK' hdisj hdom
    (fun E _ => by simp) hfin
  simpa using this

end Core

section Area

variable {α : Type*} [MeasurableSpace α]

/-- **Densities that tend to infinity on `K`, with bounded area, force `K` to be null.** If the
areas `∫_K r_n²` are bounded by `B < ∞` and for every `L < ∞` some `r_n` is at least `L` on all of
`K`, then `m K = 0`. -/
theorem measure_eq_zero_of_large_density {m : Measure α} {K : Set α} (hK : MeasurableSet K)
    {r : ℕ → α → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hbound : ∀ n, ∫⁻ z in K, r n z ^ 2 ∂m ≤ B)
    (hdiv : ∀ L : ℝ≥0∞, L ≠ ∞ → ∃ n, ∀ z ∈ K, L ≤ r n z) : m K = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hne hB
  obtain ⟨n, hn⟩ := hdiv ((k : ℝ≥0∞) + 1) (by simp)
  have h1 : ((k : ℝ≥0∞) + 1) ^ 2 * m K ≤ ∫⁻ z in K, r n z ^ 2 ∂m := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hK fun z hz => by gcongr; exact hn z hz
  have h2 : (k : ℝ≥0∞) ≤ ((k : ℝ≥0∞) + 1) ^ 2 := by
    exact_mod_cast (by nlinarith : k ≤ (k + 1) ^ 2)
  have h3 : (k : ℝ≥0∞) * m K ≤ ∫⁻ z in K, r n z ^ 2 ∂m :=
    le_trans (by gcongr) h1
  exact absurd (hk.trans_le (h3.trans (hbound n))) (lt_irrefl _)

/-- **Petersen's Theorem 1, abstractly.** Let the densities `r_n` define area measures
`ρ_n = r_n² m`, and suppose that for every `n` there are a measure `σ_n` and a defect `ν_n` of mass
at most `M < ∞` with `ρ_n ≤ f^* σ_n` on `K ∪ K'`, `σ_n ≤ ρ_n + ν_n` and `ρ_n K' < ∞`, for a
wandering measurable set `K`. If the densities tend to infinity on `K`, then `m K = 0`. -/
theorem measure_eq_zero_of_wandering_densities {m : Measure α} {f : α → α} {K : Set α}
    (hK : MeasurableSet K) (hK' : MeasurableSet (tail f K)) (hdisj : Disjoint K (tail f K))
    {r : ℕ → α → ℝ≥0∞} (σ ν : ℕ → Measure α) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hdom : ∀ n E, E ⊆ K ∪ tail f K → MeasurableSet E →
      ∫⁻ z in E, r n z ^ 2 ∂m ≤ σ n (f '' E))
    (hdef : ∀ n E, MeasurableSet E → σ n E ≤ ∫⁻ z in E, r n z ^ 2 ∂m + ν n E)
    (hfin : ∀ n, ∫⁻ z in tail f K, r n z ^ 2 ∂m ≠ ∞) (hν : ∀ n, ν n univ ≤ M)
    (hdiv : ∀ L : ℝ≥0∞, L ≠ ∞ → ∃ n, ∀ z ∈ K, L ≤ r n z) : m K = 0 := by
  refine measure_eq_zero_of_large_density hK hM (fun n => ?_) hdiv
  have key := wandering_core_le (ρ := m.withDensity fun z => r n z ^ 2) (σ := σ n) (ν := ν n)
    hK hK' hdisj
    (fun E hE hEm => by rw [withDensity_apply _ hEm]; exact hdom n E hE hEm)
    (fun E hEm => by rw [withDensity_apply _ hEm]; exact hdef n E hEm)
    (by rw [withDensity_apply _ hK']; exact hfin n) (hν n)
  rwa [withDensity_apply _ hK] at key

end Area

/-! ### Two small models -/

section Models

lemma succ_iterate (j m : ℕ) : Nat.succ^[j] m = m + j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply, ih]; simp only [Nat.succ_eq_add_one]; omega

/-- The orbit of `0` under the successor after the first step is `[1, ∞)`. -/
lemma tail_succ_zero : tail Nat.succ ({0} : Set ℕ) = Ici 1 := by
  ext n
  simp only [tail, mem_iUnion, mem_image, mem_singleton_iff, mem_Ici]
  constructor
  · rintro ⟨j, z, rfl, rfl⟩
    show 1 ≤ Nat.succ^[j + 1] 0
    rw [succ_iterate]
    omega
  · intro hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact ⟨j, 0, rfl, by show Nat.succ^[j + 1] 0 = j + 1; rw [succ_iterate]; omega⟩

/-- **The estimate is sharp.** On `ℕ` with `f = succ` and `K = {0}`, the Dirac masses
`ρ = δ₀`, `σ = δ₁` and `ν = δ₁` satisfy all hypotheses of `wandering_core`, and `ρ K = ν K' = 1`. -/
theorem wandering_core_sharp :
    ∃ (ρ σ ν : Measure ℕ), MeasurableSet ({0} : Set ℕ) ∧
      MeasurableSet (tail Nat.succ ({0} : Set ℕ)) ∧
      Disjoint ({0} : Set ℕ) (tail Nat.succ {0}) ∧
      (∀ E, E ⊆ {0} ∪ tail Nat.succ {0} → MeasurableSet E → ρ E ≤ σ (Nat.succ '' E)) ∧
      (∀ E, MeasurableSet E → σ E ≤ ρ E + ν E) ∧ ρ (tail Nat.succ {0}) ≠ ∞ ∧
      ρ {0} = ν (tail Nat.succ {0}) := by
  have htail := tail_succ_zero
  refine ⟨Measure.dirac 0, Measure.dirac 1, Measure.dirac 1, MeasurableSet.of_discrete,
    by rw [htail]; exact MeasurableSet.of_discrete, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htail]
    simp
  · intro E _ _
    rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete), Measure.dirac_apply' _
      (MeasurableSet.of_discrete)]
    by_cases h0 : 0 ∈ E
    · have : 1 ∈ Nat.succ '' E := ⟨0, h0, rfl⟩
      simp [h0, this]
    · simp [h0]
  · intro E hE
    simp only [Measure.dirac_apply' _ hE]
    by_cases h1 : 1 ∈ E <;> simp [h1]
  · rw [htail, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp
  · rw [htail, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp

/-- **The finiteness of `ρ K'` cannot be dropped.** On `ℕ` with `f = succ` and `K = {0}`, the
counting measure `ρ = σ` with `ν = 0` satisfies all hypotheses of `wandering_core` except
`ρ K' < ∞`, and `ρ K = 1 > 0 = ν K'`. -/
theorem not_wandering_core_without_finiteness :
    ∃ (ρ σ ν : Measure ℕ), MeasurableSet ({0} : Set ℕ) ∧
      MeasurableSet (tail Nat.succ ({0} : Set ℕ)) ∧
      Disjoint ({0} : Set ℕ) (tail Nat.succ {0}) ∧
      (∀ E, E ⊆ {0} ∪ tail Nat.succ {0} → MeasurableSet E → ρ E ≤ σ (Nat.succ '' E)) ∧
      (∀ E, MeasurableSet E → σ E ≤ ρ E + ν E) ∧ ρ (tail Nat.succ {0}) = ∞ ∧
      ¬ ρ {0} ≤ ν (tail Nat.succ {0}) := by
  have htail := tail_succ_zero
  refine ⟨Measure.count, Measure.count, 0, MeasurableSet.of_discrete,
    by rw [htail]; exact MeasurableSet.of_discrete, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htail]
    simp
  · intro E _ _
    rw [Measure.count_injective_image Nat.succ_injective]
  · intro E _
    simp
  · rw [htail]
    exact Measure.count_apply_infinite (Set.Ici_infinite 1)
  · rw [htail, Measure.count_singleton]
    simp


/-- The cyclic shift of `ℤ/(N+2)`: the orbit of `0` has `N + 2` points, so the first `N + 1` images of
`K = {0}` are pairwise disjoint and the next one returns to `K`. -/
theorem iterate_add_one_zmod {m : ℕ} (j : ℕ) (x : ZMod m) : (fun y : ZMod m => y + 1)^[j] x = x + j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    push_cast
    ring

/-- **The tail term of the window estimate is necessary and sharp.** On `ℤ/(N+2)` with the shift
`f`, `K = {0}`, `ρ = σ` the counting measure and `ν = 0`, all hypotheses of `wandering_window` hold
(`K, f K, …, f^N K` are pairwise disjoint, `ρ ≤ f^* σ` with equality, `σ ≤ ρ + 0`, finite orbit), the
conclusion `ρ K ≤ ν K'_N + σ (f^{N+1} K)` is the equality `1 = 0 + 1`, and the estimate without the
tail, `ρ K ≤ ν K'_N`, is false. A wandering behaviour for finitely many steps does not give
`ρ K ≤ ν K'_N`: the periodic orbit closes up at the step `N + 2`. -/
theorem wandering_window_sharp (N : ℕ) :
    ∃ (ρ σ ν : Measure (ZMod (N + 2))),
      MeasurableSet ({0} : Set (ZMod (N + 2))) ∧
      MeasurableSet (tailN (fun y : ZMod (N + 2) => y + 1) {0} N) ∧
      Disjoint ({0} : Set (ZMod (N + 2))) (tailN (fun y : ZMod (N + 2) => y + 1) {0} N) ∧
      (∀ E, E ⊆ {0} ∪ tailN (fun y : ZMod (N + 2) => y + 1) {0} N → MeasurableSet E →
        ρ E ≤ σ ((fun y : ZMod (N + 2) => y + 1) '' E)) ∧
      (∀ E, MeasurableSet E → σ E ≤ ρ E + ν E) ∧
      ρ (tailN (fun y : ZMod (N + 2) => y + 1) {0} N) ≠ ∞ ∧
      ρ {0} = ν (tailN (fun y : ZMod (N + 2) => y + 1) {0} N) +
        σ ((fun y : ZMod (N + 2) => y + 1)^[N + 1] '' {0}) ∧
      ¬ ρ {0} ≤ ν (tailN (fun y : ZMod (N + 2) => y + 1) {0} N) := by
  haveI : Fact (1 < N + 2) := ⟨by omega⟩
  have hshift : (fun y : ZMod (N + 2) => y + 1) '' (Set.univ : Set (ZMod (N + 2))) = Set.univ := by
    ext y; simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨y - 1, by simp⟩
  have hinj : Function.Injective (fun y : ZMod (N + 2) => y + 1) := fun a b h => by simpa using h
  have hfin : (Set.univ : Set (ZMod (N + 2))).Finite := Set.finite_univ
  have hlast : (fun y : ZMod (N + 2) => y + 1)^[N + 1] '' ({0} : Set (ZMod (N + 2))) =
      {((N + 1 : ℕ) : ZMod (N + 2))} := by
    rw [Set.image_singleton, iterate_add_one_zmod]
    simp
  have hnotzero : ∀ j : ℕ, j < N + 1 → ((j + 1 : ℕ) : ZMod (N + 2)) ≠ 0 := by
    intro j hj h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  have htail : Disjoint ({0} : Set (ZMod (N + 2)))
      (tailN (fun y : ZMod (N + 2) => y + 1) {0} N) := by
    rw [Set.disjoint_singleton_left]
    simp only [tailN, mem_iUnion, Finset.mem_range, mem_image, mem_singleton_iff, not_exists,
      not_and]
    intro j hj z hz
    subst hz
    rw [iterate_add_one_zmod]
    simpa using hnotzero j (by omega)
  refine ⟨Measure.count, Measure.count, 0, MeasurableSet.of_discrete, MeasurableSet.of_discrete,
    htail, ?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _
    rw [Measure.count_injective_image hinj]
  · intro E _
    simp
  · rw [Measure.count_apply_finite _ (Set.toFinite _)]
    exact ENNReal.natCast_ne_top _ |>.elim
  · rw [hlast, Measure.count_singleton, Measure.count_singleton]
    simp
  · rw [Measure.count_singleton]
    simp

end Models

end

end MLC.Research.WV2

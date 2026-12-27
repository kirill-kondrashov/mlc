import MlcUnconditional.Frontier

/-!
# Hard nests with long bounded windows shrink

A theorem for satellite nests of bounded periods, for every bound, gives by compactness a theorem for some nests with unbounded periods and for some nests with infinitely many
primitive levels. No estimate of the size of a copy is used.

* `finite_satellite`: there are finitely many satellite types of period `≤ b`.
* **`exists_window`**: for every word `v`, every bound `b` and every `k` there is a length `N` such that the copy of `v` followed by any `N` satellite types of period `≤ b` has
  diameter `< 1/(k+1)`.
* **`shrinks_of_windows`**: so a nest shrinks if it has, for every `k`, a window of satellite types of bounded period that is long enough in terms of the levels before it and of
  `k`. The other levels are arbitrary: primitive, or satellite of any period.
* **`exists_slow_growth`**: there is a function `φ → ∞` such that every nest of satellite copies with periods `≤ φ(n)` at the level `n` shrinks. The rotation numbers `p/q` are
  arbitrary. This is a class of Problem 4.3 of Dudko's survey: the periods may be unbounded. The function comes from compactness and is not explicit.

The proof of `exists_window`. The sequences of the finitely many types form a compact space, the diameters of the first `N` levels are locally constant and decrease to `0`, so they
do so uniformly (Dini, or König's lemma).
-/

open Set Filter Topology Metric

namespace MLC.Necklace

noncomputable section

/-- The satellite types of period `≤ b`. -/
def Sat (b : ℕ) : Set T.P := {i | T.satellite i ∧ T.period i ≤ b}

/-- The nest that begins with the word `v` and goes on with `l`. -/
def glue (v : List T.P) (l : ℕ → T.P) (n : ℕ) : T.P := if h : n < v.length then v[n] else l (n - v.length)

lemma pre_glue (v : List T.P) (l : ℕ → T.P) (N : ℕ) : T.pre (glue v l) (v.length + N) = v ++ T.pre l N := by
  rw [T.pre_add]
  congr 1
  · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp [TuningData.pre, glue, h2]
  · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp [TuningData.pre, glue]

lemma pre_congr {l l' : ℕ → T.P} {N : ℕ} (h : ∀ j < N, l j = l' j) : T.pre l N = T.pre l' N :=
  List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

/-- **There are finitely many satellite types of period `≤ b`.** -/
theorem finite_satellite (b : ℕ) : (Sat b).Finite :=
  ((Set.finite_le_nat b).biUnion fun n _ => finite_period n).subset fun i hi => mem_iUnion₂.2 ⟨T.period i, hi.2, rfl⟩

/-- For one bound, the copies shrink uniformly in the types. -/
theorem exists_window_of_finite (v : List T.P) {b : ℕ} (hfin : (Sat b).Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, 1 ≤ N ∧ ∀ l : ℕ → T.P, (∀ j < N, l j ∈ Sat b) → diam (T.copy (v ++ T.pre l N)) < ε := by
  have : Finite (Sat b) := hfin
  let _ : TopologicalSpace (Sat b) := ⊥
  have : DiscreteTopology (Sat b) := ⟨rfl⟩
  -- the words whose first `N` levels are small
  let U : ℕ → Set (ℕ → Sat b) := fun N => {l | diam (T.copy (v ++ T.pre (fun j => (l j : T.P)) N)) < ε}
  have hU : ∀ N, IsOpen (U N) := fun N => by
    refine isOpen_iff_mem_nhds.2 fun l hl => ?_
    have h1 : {l' : ℕ → Sat b | ∀ j ∈ Finset.range N, l' j = l j} ∈ 𝓝 l := by
      have : {l' : ℕ → Sat b | ∀ j ∈ Finset.range N, l' j = l j} = ⋂ j ∈ Finset.range N, (fun l' : ℕ → Sat b => l' j) ⁻¹' {l j} := by ext; simp
      rw [this]
      exact (Finset.iInter_mem_sets _).2 fun j _ => (continuous_apply j).continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
    filter_upwards [h1] with l' hl'
    show diam _ < ε
    rw [pre_congr fun j hj => congrArg Subtype.val (hl' j (Finset.mem_range.2 hj))]; exact hl
  have hanti : ∀ (l : ℕ → T.P) {m n : ℕ}, m ≤ n → diam (T.copy (v ++ T.pre l n)) ≤ diam (T.copy (v ++ T.pre l m)) := fun l m n h => by
    rw [← pre_glue, ← pre_glue]
    exact diam_mono (antitone_copy _ (Nat.add_le_add_left h _)) (isCompact_copy _).isBounded
  have hmono : Monotone U := fun m n h l hl => (hanti _ h).trans_lt hl
  have hcov : (univ : Set (ℕ → Sat b)) ⊆ ⋃ N, U N := fun l _ => by
    have h1 := shrinks_of_bounded_satellite (l := glue v fun j => (l j : T.P)) (r := v.length) (b := b) fun n hn => by
      have : glue v (fun j => (l j : T.P)) n = l (n - v.length) := by simp [glue, not_lt.2 hn]
      rw [this]; exact (l _).2
    obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine mem_iUnion.2 ⟨N, ?_⟩
    have := hN (v.length + N) (Nat.le_add_left _ _)
    rwa [pre_glue] at this
  obtain ⟨N, hN⟩ := isCompact_univ.elim_directed_cover U hU hcov hmono.directed_le
  refine ⟨N + 1, by omega, fun l hl => ?_⟩
  -- continue the word with its first type
  let l' : ℕ → Sat b := fun j => if h : j < N + 1 then ⟨l j, hl j h⟩ else ⟨l 0, hl 0 (by omega)⟩
  have h1 : diam (T.copy (v ++ T.pre (fun j => (l' j : T.P)) (N + 1))) < ε := hmono (Nat.le_succ N) (hN (mem_univ l'))
  rwa [pre_congr (l' := l) fun j hj => by simp only [l', dite_eq_left hj]] at h1

/-- **A long enough window of satellite types of bounded period makes the copy small**, after any word `v`. -/
theorem exists_window (v : List T.P) (b k : ℕ) : ∃ N, ∀ l : ℕ → T.P, (∀ j < N, l j ∈ Sat b) → diam (T.copy (v ++ T.pre l N)) < 1 / ((k : ℝ) + 1) := by
  obtain ⟨N, -, h⟩ := exists_window_of_finite v (finite_satellite b) (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  exact ⟨N, h⟩

/-- A nest with arbitrarily small copies shrinks. -/
lemma shrinks_of_forall {l : ℕ → T.P} (h : ∀ k : ℕ, ∃ n, diam (T.copy (T.pre l n)) < 1 / ((k : ℝ) + 1)) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := h k
  refine ⟨n, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  exact ((diam_mono (antitone_copy l hm) (isCompact_copy _).isBounded).trans_lt hn).trans hk

/-- **Hard nests with long bounded windows shrink.** There are lengths `N v b k` such that a nest shrinks if for every `k` it has at some level `m` a window of
`N (the first m levels) b k` satellite types of period `≤ b`, for some `b`. The other levels are arbitrary. -/
theorem shrinks_of_windows : ∃ N : List T.P → ℕ → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m b, ∀ j < N (T.pre l m) b k, l (m + j) ∈ Sat b) →
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  choose N hN using exists_window
  refine ⟨N, fun l h => shrinks_of_forall fun k => ?_⟩
  obtain ⟨m, b, hm⟩ := h k
  exact ⟨m + N (T.pre l m) b k, by rw [T.pre_add]; exact hN _ b k _ hm⟩

/-- **Satellite nests whose periods grow slowly shrink**, after any first word `v` and for arbitrary rotation numbers. The periods may be unbounded. -/
theorem exists_slow_growth (v : List T.P) : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ l : ℕ → T.P, (∀ n, T.satellite (l n) ∧ T.period (l n) ≤ φ n) →
    Tendsto (fun n => diam (T.copy (T.pre (glue v l) n))) atTop (𝓝 0) := by
  classical
  choose N hN using fun b => exists_window v b b
  let L : ℕ → ℕ := fun b => b + 1 + (Finset.range (b + 1)).sup N
  have hL : ∀ b, N b ≤ L b := fun b => (Finset.le_sup (f := N) (Finset.self_mem_range_succ b)).trans (Nat.le_add_left _ _)
  have hLm : Monotone L := fun a b h => Nat.add_le_add (by omega) (Finset.sup_mono (Finset.range_mono (by omega)))
  have hex : ∀ n, ∃ b, n < L b := fun n => ⟨n, by simp only [L]; omega⟩
  refine ⟨fun n => Nat.find (hex n), tendsto_atTop_atTop.2 fun B => ⟨L B, fun n hn => ?_⟩, fun l hl => shrinks_of_forall fun b => ⟨v.length + N b, ?_⟩⟩
  · by_contra h
    exact absurd ((Nat.find_spec (hex n)).trans_le (hLm (not_le.1 h).le)) (not_lt.2 hn)
  · rw [pre_glue]
    exact hN b l fun j hj => ⟨(hl j).1, (hl j).2.trans (Nat.find_min' (hex j) (hj.trans_le (hL b)))⟩

/-- **`M` is locally connected at the parameters of these nests.** -/
theorem exists_slow_growth_locallyConnectedAt (v : List T.P) : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ (l : ℕ → T.P) (c : M), (∀ n, T.satellite (l n) ∧ T.period (l n) ≤ φ n) →
    T.Itin c (glue v l) → Research.LocallyConnectedAtSet M c := by
  obtain ⟨φ, h1, h2⟩ := exists_slow_growth v
  exact ⟨φ, h1, fun l c hl hc => locallyConnectedAt_of_shrinks hc (h2 l hl)⟩

end

end MLC.Necklace

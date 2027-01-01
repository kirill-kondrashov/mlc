import MlcUnconditional.LargeCopies
import MlcUnconditional.Windows

/-!
# Compactness: what follows from "only finitely many prime copies are large"

After every word only finitely many types give a copy of diameter `≥ δ` (`finite_large_after`). So the words of the large copies form a tree with finite branching, and König's lemma applies.

* **`statement_iff_finite`**: the necklace statement holds if and only if for every `δ > 0` only finitely many copies, *of all levels*, have diameter `≥ δ`. So the shrinking along every nest is the same as the
  uniform shrinking of all copies.
* **`shrinks_of_level_bound`**: there is one function `B : ℕ → ℕ` such that a nest shrinks if `period (l n) ≥ B n` for infinitely many `n`. In `shrinks_of_fast_levels` the bound depends on the levels before; here
  only on their number.
* **`exists_extremal`**: if the necklace statement fails, there is a nest for which the limit of the diameters (`size`) is positive and the largest among all nests.
* **`shrinks_iff_uniform`**: let `S` be a set of types. All nests with types in `S` shrink if and only if (i) those of bounded periods shrink, and (ii) the copies of the words `w i` are small for a large period of `i`,
  *uniformly in the word `w`* (`Uniform S`).
* **`satellite_iff_uniform`**: for the satellite types (i) is known, by Kurik's rigidity theorem. So the satellite nests shrink if and only if `Uniform` holds for them: Problem 4.3 is, for the necklace statement,
  one uniform estimate.

Compactness does not give `Uniform`. In `CompactnessModel.lean` there is a sequence of embeddings of an interval with all the properties that are used here and for which one nest does not shrink.
-/

open Set Filter Topology Metric

namespace MLC.Necklace

noncomputable section

/-! ## Paths in a tree of words -/

section tree
variable {α : Type*}

/-- The first `n` letters of a sequence. -/
lemma exists_path {P : List α → Prop} (h0 : P []) (h : ∀ v, P v → ∃ i, P (v ++ [i])) : ∃ l : ℕ → α, ∀ n, P ((List.range n).map l) := by
  choose f hf using fun v : {v // P v} => h v.1 v.2
  let L : ℕ → {v // P v} := fun n => Nat.rec ⟨[], h0⟩ (fun _ v => ⟨v.1 ++ [f v], hf v⟩) n
  let l : ℕ → α := fun n => f (L n)
  have hL : ∀ n, (List.range n).map l = (L n).1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, ih]; rfl
  exact ⟨l, fun n => by rw [hL]; exact (L n).2⟩

lemma mem_of_prefix {S : Set (List α)} (hS : ∀ v i, v ++ [i] ∈ S → v ∈ S) {v w : List α} (h : v <+: w) (hw : w ∈ S) : v ∈ S := by
  obtain ⟨u, rfl⟩ := h
  induction u using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton u i ih => exact ih (hS _ i (by rwa [List.append_assoc]))

/-- **König's lemma for words.** -/
theorem exists_path_of_infinite {S : Set (List α)} (hS : ∀ v i, v ++ [i] ∈ S → v ∈ S) (hfin : ∀ v, {i | v ++ [i] ∈ S}.Finite) (hinf : S.Infinite) : ∃ l : ℕ → α, ∀ n, (List.range n).map l ∈ S := by
  obtain ⟨l, hl⟩ := exists_path (P := fun v => {w ∈ S | v <+: w}.Infinite) (by simpa using hinf) fun v hv => by
    by_contra hcon
    push Not at hcon
    refine hv ((((hfin v).biUnion fun i _ => hcon i).union (finite_singleton v)).subset ?_)
    rintro w ⟨hw, u, rfl⟩
    rcases u with _ | ⟨i, u⟩
    · exact Or.inr (by simp)
    · have h1 : v ++ [i] <+: v ++ i :: u := ⟨u, by simp⟩
      exact Or.inl (mem_biUnion (show i ∈ {i | v ++ [i] ∈ S} from mem_of_prefix hS h1 hw) ⟨hw, h1⟩)
  refine ⟨l, fun n => ?_⟩
  obtain ⟨w, hw, h1⟩ := (hl n).nonempty
  exact mem_of_prefix hS h1 hw

end tree

/-! ## The tree of the large copies -/

/-- **After every word only finitely many types give a large copy.** -/
theorem finite_large_after (v : List T.P) {δ : ℝ} (hδ : 0 < δ) : {i : T.P | δ ≤ diam (T.copy (v ++ [i]))}.Finite := by
  obtain ⟨η, hη, h⟩ := exists_small v hδ
  exact (finite_large hη).subset fun i hi => not_lt.1 fun h' => absurd (h i h') (not_lt.2 hi)

lemma diam_append_le (v w : List T.P) : diam (T.copy (v ++ w)) ≤ diam (T.copy v) := diam_mono (T.copy_append_subset v w) (isCompact_copy v).isBounded

lemma not_shrinks_of_le {l : ℕ → T.P} {δ : ℝ} (hδ : 0 < δ) (h : ∀ n, δ ≤ diam (T.copy (T.pre l n))) : ¬ Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := fun h' => by
  obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds hδ)).exists
  exact absurd (h n) (not_le.2 hn)

/-- **Uniform shrinking**, for the nests with types in a set `S`: if every nest shrinks, only finitely many words of `S` have a large copy. -/
theorem finite_words {S : Set T.P} (h : ∀ l : ℕ → T.P, (∀ n, l n ∈ S) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    {w : List T.P | (∀ i ∈ w, i ∈ S) ∧ δ ≤ diam (T.copy w)}.Finite := by
  by_contra hinf
  obtain ⟨l, hl⟩ := exists_path_of_infinite (S := {w : List T.P | (∀ i ∈ w, i ∈ S) ∧ δ ≤ diam (T.copy w)})
    (fun v i hv => ⟨fun j hj => hv.1 j (List.mem_append_left _ hj), hv.2.trans (diam_append_le _ _)⟩) (fun v => (finite_large_after v hδ).subset fun i hi => hi.2) hinf
  exact not_shrinks_of_le hδ (fun n => (hl n).2) (h l fun n => (hl (n + 1)).1 _ (List.mem_map.2 ⟨n, List.mem_range.2 (Nat.lt_succ_self n), rfl⟩))

/-- A nest with arbitrarily small copies along its levels shrinks. -/
lemma shrinks_of_exists {l : ℕ → T.P} (h : ∀ ε > 0, ∃ n, diam (T.copy (T.pre l n)) < ε) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) :=
  shrinks_of_forall fun k => h _ (by positivity)

/-- **The necklace statement is uniform**: it holds if and only if for every `δ > 0` only finitely many copies, of all levels, have diameter `≥ δ`. -/
theorem statement_iff_finite : Statement ↔ ∀ δ > 0, {w : List T.P | δ ≤ diam (T.copy w)}.Finite := by
  refine ⟨fun h δ hδ => (finite_words (S := univ) (fun l _ => h l) hδ).subset fun w hw => ⟨fun _ _ => mem_univ _, hw⟩, fun h l => shrinks_of_exists fun ε hε => ?_⟩
  by_contra hcon
  push Not at hcon
  refine infinite_of_injective_forall_mem (f := fun n => T.pre l n) (fun m n e => ?_) hcon (h ε hε)
  have := congrArg List.length e
  simpa using this

/-- **One bound for each level.** There is a function `B` such that a nest shrinks if the period of its `n`-th level is at least `B n` for infinitely many `n`. The types are arbitrary. -/
theorem shrinks_of_level_bound : ∃ B : ℕ → ℕ, ∀ l : ℕ → T.P, (∀ N, ∃ n, N ≤ n ∧ B n ≤ T.period (l n)) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  -- the large copies of one level
  have hlev : ∀ {δ : ℝ}, 0 < δ → ∀ n, {w : List T.P | w.length = n ∧ δ ≤ diam (T.copy w)}.Finite := fun {δ} hδ n => by
    induction n with
    | zero => exact (finite_singleton []).subset fun w hw => List.length_eq_zero_iff.1 hw.1
    | succ n ih =>
      refine (ih.biUnion fun v _ => (finite_large_after v hδ).image fun i => v ++ [i]).subset ?_
      rintro w ⟨h1, h2⟩
      obtain ⟨v, i, rfl⟩ := List.eq_nil_or_concat w |>.resolve_left (by rintro rfl; simp at h1)
      rw [List.concat_eq_append] at h1 h2 ⊢
      exact mem_biUnion (show v ∈ {w : List T.P | w.length = n ∧ δ ≤ diam (T.copy w)} from ⟨by simpa using h1, h2.trans (diam_append_le _ _)⟩) ⟨i, h2, rfl⟩
  have hb : ∀ k n : ℕ, ∃ b : ℕ, ∀ l : ℕ → T.P, 1 / ((k : ℝ) + 1) ≤ diam (T.copy (T.pre l (n + 1))) → T.period (l n) < b := fun k n => by
    obtain ⟨b, hb⟩ := ((hlev (δ := 1 / ((k : ℝ) + 1)) (by positivity) (n + 1)).image fun w => (w.map T.period).sum).bddAbove
    refine ⟨b + 1, fun l hl => Nat.lt_succ_of_le (le_trans ?_ (hb ⟨T.pre l (n + 1), ⟨by simp, hl⟩, rfl⟩))⟩
    exact List.single_le_sum (by simp) _ (List.mem_map.2 ⟨l n, List.mem_map.2 ⟨n, List.mem_range.2 (Nat.lt_succ_self n), rfl⟩, rfl⟩)
  choose b hb using hb
  refine ⟨fun n => (Finset.range (n + 1)).sup fun k => b k n, fun l hl => shrinks_of_forall fun k => ?_⟩
  obtain ⟨n, hkn, hn⟩ := hl k
  refine ⟨n + 1, not_le.1 fun h => absurd (hb k n l h) (not_lt.2 (le_trans ?_ hn))⟩
  exact Finset.le_sup (f := fun k => b k n) (Finset.mem_range.2 (by omega))

/-! ## The extremal nest -/

/-- The limit of the diameters along a nest. -/
def size (l : ℕ → T.P) : ℝ := ⨅ n, diam (T.copy (T.pre l n))

lemma bddBelow_diam (l : ℕ → T.P) : BddBelow (range fun n => diam (T.copy (T.pre l n))) := ⟨0, by rintro _ ⟨n, rfl⟩; exact diam_nonneg⟩

lemma size_le (l : ℕ → T.P) (n : ℕ) : size l ≤ diam (T.copy (T.pre l n)) := ciInf_le (bddBelow_diam l) n

lemma size_nonneg (l : ℕ → T.P) : 0 ≤ size l := le_ciInf fun _ => diam_nonneg

lemma tendsto_size (l : ℕ → T.P) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 (size l)) :=
  tendsto_atTop_ciInf (fun _ _ h => diam_mono (antitone_copy l h) (isCompact_copy _).isBounded) (bddBelow_diam l)

lemma shrinks_iff_size {l : ℕ → T.P} : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) ↔ size l = 0 := ⟨fun h => tendsto_nhds_unique (tendsto_size l) h, fun h => h ▸ tendsto_size l⟩

/-- The largest limit of the diameters is attained. -/
theorem exists_max_size (i₀ : T.P) : ∃ l : ℕ → T.P, ∀ l' : ℕ → T.P, size l' ≤ size l := by
  have : Nonempty (ℕ → T.P) := ⟨fun _ => i₀⟩
  have hbdd : BddAbove (range size) := ⟨diam (T.copy []), by rintro _ ⟨l, rfl⟩; exact size_le l 0⟩
  set D := ⨆ l, size l with hD
  have hle : ∀ l, size l ≤ D := fun l => le_ciSup hbdd l
  rcases le_or_gt D 0 with h0 | h0
  · exact ⟨fun _ => i₀, fun l' => ((hle l').trans h0).trans (size_nonneg _)⟩
  -- the words that begin nests of a size near `D`
  obtain ⟨l, hl⟩ := exists_path (P := fun v : List T.P => ∀ ε > 0, ∃ l, T.pre l v.length = v ∧ D - ε < size l) (fun ε hε => by
      obtain ⟨l, hl⟩ := exists_lt_of_lt_ciSup (show D - ε < ⨆ l, size l by rw [← hD]; linarith)
      exact ⟨l, rfl, hl⟩) fun v hv => by
    by_contra hcon
    push Not at hcon
    choose e he hle' using hcon
    have hfin := finite_large_after v (half_pos h0)
    obtain ⟨ε, hε, hεD, hεe⟩ : ∃ ε > 0, ε ≤ D / 2 ∧ ∀ i ∈ {i : T.P | D / 2 ≤ diam (T.copy (v ++ [i]))}, ε ≤ e i := by
      by_cases hne : {i : T.P | D / 2 ≤ diam (T.copy (v ++ [i]))}.Nonempty
      · obtain ⟨i, -, hmin⟩ := hfin.exists_minimalFor e _ hne
        exact ⟨min (D / 2) (e i), lt_min (half_pos h0) (he i), min_le_left _ _, fun j hj => (min_le_right _ _).trans ((le_total (e i) (e j)).elim id fun h => hmin hj h)⟩
      · exact ⟨D / 2, half_pos h0, le_rfl, fun i hi => absurd ⟨i, hi⟩ hne⟩
    obtain ⟨l, h1, h2⟩ := hv ε hε
    have h3 : T.pre l (v ++ [l v.length]).length = v ++ [l v.length] := by
      rw [List.length_append, T.pre_add, h1]; simp [TuningData.pre]
    have h4 : D / 2 ≤ diam (T.copy (v ++ [l v.length])) := by
      have := size_le l (v ++ [l v.length]).length
      rw [h3] at this; linarith
    have := hle' _ l h3
    have := hεe _ h4
    linarith
  refine ⟨l, fun l' => (hle l').trans (le_ciInf fun n => le_of_forall_pos_le_add fun ε hε => ?_)⟩
  obtain ⟨l₁, h1, h2⟩ := hl n ε hε
  have := size_le l₁ ((List.range n).map l).length
  rw [h1] at this
  show D ≤ diam (T.copy ((List.range n).map l)) + ε
  linarith

/-- **An extremal nest.** If the necklace statement fails, it fails for a nest whose intersection is the largest among all nests. -/
theorem exists_extremal (h : ¬ Statement) : ∃ l : ℕ → T.P, 0 < size l ∧ ∀ l' : ℕ → T.P, size l' ≤ size l := by
  unfold Statement at h
  push Not at h
  obtain ⟨l₀, h₀⟩ := h
  obtain ⟨l, hl⟩ := exists_max_size (l₀ 0)
  exact ⟨l, ((size_nonneg l₀).lt_of_ne fun e => h₀ (shrinks_iff_size.2 e.symm)).trans_le (hl l₀), hl⟩

/-! ## The uniform estimate -/

/-- **The uniform estimate** for a set of types: the copy of `w i` is small if the period of `i` is large, with one bound for all words `w`. -/
def Uniform (S : Set T.P) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ w : List T.P, (∀ i ∈ w, i ∈ S) → ∀ i ∈ S, N ≤ T.period i → diam (T.copy (w ++ [i])) < ε

/-- **All nests shrink if and only if those of bounded periods do, and the uniform estimate holds.** -/
theorem shrinks_iff_uniform (S : Set T.P) : (∀ l : ℕ → T.P, (∀ n, l n ∈ S) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0)) ↔
    Uniform S ∧ ∀ (b : ℕ) (l : ℕ → T.P), (∀ n, l n ∈ S ∧ T.period (l n) ≤ b) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  constructor
  · refine fun h => ⟨fun ε hε => ?_, fun b l hl => h l fun n => (hl n).1⟩
    obtain ⟨b, hb⟩ := ((finite_words h hε).image fun w => (w.map T.period).sum).bddAbove
    refine ⟨b + 1, fun w hw i hi hN => not_le.1 fun h' => ?_⟩
    have h1 := hb ⟨w ++ [i], ⟨fun j hj => (List.mem_append.1 hj).elim (hw j) fun h => by rw [List.mem_singleton.1 h]; exact hi, h'⟩, rfl⟩
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton] at h1
    omega
  · rintro ⟨hU, hb⟩ l hl
    by_cases hbd : ∃ b, ∀ n, T.period (l n) ≤ b
    · obtain ⟨b, h⟩ := hbd
      exact hb b l fun n => ⟨hl n, h n⟩
    · push Not at hbd
      refine shrinks_of_exists fun ε hε => ?_
      obtain ⟨N, hN⟩ := hU ε hε
      obtain ⟨n, hn⟩ := hbd N
      refine ⟨n + 1, ?_⟩
      rw [T.pre_add]
      exact hN _ (fun i hi => by obtain ⟨m, -, rfl⟩ := List.mem_map.1 hi; exact hl m) _ (hl _) hn.le

/-- **The satellite nests shrink if and only if the uniform estimate holds for the satellite types.** -/
theorem satellite_iff_uniform : (∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0)) ↔ Uniform {i | T.satellite i} :=
  (shrinks_iff_uniform {i | T.satellite i}).trans (and_iff_left fun b _ hl => shrinks_of_bounded_satellite (r := 0) (b := b) fun n _ => hl n)

/-- **The necklace statement is the uniform estimate and the case of bounded periods.** -/
theorem statement_iff_uniform : Statement ↔ Uniform univ ∧ ∀ (b : ℕ) (l : ℕ → T.P), (∀ n, T.period (l n) ≤ b) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  have h := shrinks_iff_uniform (univ : Set T.P)
  simp only [mem_univ, forall_const, true_and] at h
  exact h

end

end MLC.Necklace

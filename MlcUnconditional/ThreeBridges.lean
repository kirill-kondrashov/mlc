import TauCeti.Analysis.Complex.PlaneSeparation.Basic

/-!
# Three bridges between two sets have no common neighbour

For stage 4 of `docs/plans/bounded_satellites.md`, the way by tripods (`docs/plans/literature_gaps.md`). Only Mathlib and Tau Ceti are used.

Let `K₁`, `K₂` be disjoint compact sets, and let `E 0`, `E 1`, `E 2` be compact connected sets that contain `K₁ ∪ K₂` and meet each other only there: three *bridges*. Let `X j` be an open connected set that contains the bridge `E j` off `K₁ ∪ K₂`, does not meet the other two, and contains a point `k`, the same for all `j`.
**`not_three_bridges`**: this is impossible, if the complement of `K₁ ∪ K₂` is connected. For three arcs from `K₁` to `K₂` with arms to a third connected set this says that the graph `K_{3,3}` is not planar.

The proof does not use the Jordan curve theorem. Off each bridge the function `(z - a) / (z - b)`, `a ∈ K₁`, `b ∈ K₂`, has a continuous logarithm `L j`. Normalized at `k`, two of them agree on the third bridge. The set where at least two of the three agree is open and closed, so it is everything, and the value of the majority is a logarithm off `K₁ ∪ K₂` (`hasLog_of_bridges`). This contradicts Borsuk's criterion for a set that separates `K₁` from `K₂`.
Searched on 2026-12-28: neither Mathlib nor Tau Ceti has a statement on `K_{3,3}`.
-/

open Set Filter Topology Metric Bornology

namespace MLC.Plane

open TauCeti

/-- Two pairs in a set of three elements have a common element. -/
lemma fin_three_pairs : ∀ i j i' j' : Fin 3, i ≠ j → i' ≠ j' → i = i' ∨ i = j' ∨ j = i' ∨ j = j' := by decide

/-- For two elements the third one. -/
lemma fin_three_third : ∀ j : Fin 3, ∃ i k : Fin 3, i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide

lemma fin_three_other : ∀ i k : Fin 3, i ≠ k → ∃ j, j ≠ i ∧ j ≠ k := by decide

/-- Two logarithms that agree at a point agree near it. -/
lemma eq_near_of_exp_eq {f g : ℂ → ℂ} {A : Set ℂ} {z : ℂ} (hf : ContinuousOn f A) (hg : ContinuousOn g A) (h : ∀ x ∈ A, Complex.exp (f x) = Complex.exp (g x)) (hz : z ∈ A) (e : f z = g z) : ∀ᶠ x in 𝓝 z, x ∈ A → f x = g x := by
  have h1 : Tendsto (fun x => ‖f x - g x‖) (𝓝[A] z) (𝓝 0) := by
    have := ((hf z hz).sub (hg z hz)).norm
    have e' : ‖(f - g) z‖ = 0 := by simp [e]
    rw [ContinuousWithinAt, e'] at this
    exact this
  have h2 := h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2 * Real.pi))
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h2] with x hx hxA
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h x hxA)
  have h3 := hx hxA
  have h4 : f x - g x = n * (2 * Real.pi * Complex.I) := by rw [hn]; ring
  rw [h4, norm_mul, Complex.norm_intCast] at h3
  have h5 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [h5] at h3
  have h6 : |(n : ℝ)| < 1 := by
    by_contra h7
    nlinarith [not_lt.1 h7, Real.pi_pos]
  have h7 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h6
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h7]; simp

/-- Two logarithms on a connected set that agree at one point are equal. -/
lemma eqOn_of_exp_eq {f g : ℂ → ℂ} {C : Set ℂ} {k : ℂ} (hC : IsPreconnected C) (hk : k ∈ C) (hf : ContinuousOn f C) (hg : ContinuousOn g C) (h : ∀ x ∈ C, Complex.exp (f x) = Complex.exp (g x)) (e : f k = g k) : EqOn f g C := by
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  have hcl : IsClosed {x : C | f x = g x} := isClosed_eq (continuousOn_iff_continuous_domRestrict.1 hf) (continuousOn_iff_continuous_domRestrict.1 hg)
  have hop : IsOpen {x : C | f x = g x} := isOpen_iff_mem_nhds.2 fun x hx => by
    have := continuous_subtype_val.continuousAt.eventually (eq_near_of_exp_eq hf hg h x.2 hx)
    filter_upwards [this] with y hy using hy y.2
  have hu : {x : C | f x = g x} = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨k, hk⟩, e⟩
  exact fun x hx => (hu ▸ mem_univ (⟨x, hx⟩ : C) : (⟨x, hx⟩ : C) ∈ {x : C | f x = g x})

/-- **The logarithm of the majority.** -/
theorem hasLog_of_bridges {K M U : Set ℂ} {a b k : ℂ} {E X : Fin 3 → Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hUK : U ⊆ Kᶜ) (hkU : k ∈ U) (hE : ∀ j, IsCompact (E j)) (hEc : ∀ j, IsPreconnected (E j)) (hKE : ∀ j, K ⊆ E j) (ha : a ∈ K) (hb : b ∈ K)
    (hX : ∀ j, IsOpen (X j)) (hXc : ∀ j, IsPreconnected (X j)) (hkX : ∀ j, k ∈ X j) (hEX : ∀ j, E j \ K ⊆ X j) (hXE : ∀ i j, i ≠ j → Disjoint (X j) (E i)) (hM : IsCompact M) (hMU : M ⊆ U) :
    HasContinuousLogOn (fun z => (z - a) / (z - b)) M := by
  -- a compact connected set that contains `M` and `k`
  obtain ⟨N, hNc, hNp, hMN, hNU⟩ := exists_isCompact_isPreconnected_between (hM.insert k) hU hUc (insert_subset hkU hMU)
  have hNK : N ⊆ Kᶜ := hNU.trans hUK
  have hMN' : insert k M ⊆ N := hMN.trans interior_subset
  have hkN : k ∈ N := hMN' (mem_insert _ _)
  have hEne : ∀ j, (E j).Nonempty := fun j => ⟨a, hKE j ha⟩
  have hd : ∀ j, Continuous fun z => infDist z (E j) := fun j => continuous_infDist_pt _
  -- the part of `N` near each bridge
  have hnear : ∀ j, ∃ δ > 0, ∀ z ∈ N, infDist z (E j) ≤ δ → z ∈ X j := by
    intro j
    have hF : IsCompact (N \ X j) := hNc.diff (hX j)
    rcases (N \ X j).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz _ => by_contra fun h => (he ▸ (⟨hz, h⟩ : z ∈ N \ X j) : z ∈ (∅ : Set ℂ))⟩
    · obtain ⟨x, hx, hmin⟩ := hF.exists_isMinOn hne (hd j).continuousOn
      have hpos : 0 < infDist x (E j) := by
        refine ((hE j).isClosed.notMem_iff_infDist_pos (hEne j)).1 fun h => hx.2 (hEX j ⟨h, hNK hx.1⟩)
      refine ⟨infDist x (E j) / 2, half_pos hpos, fun z hz hle => by_contra fun h => ?_⟩
      have : infDist x (E j) ≤ infDist z (E j) := hmin ⟨hz, h⟩
      linarith
  choose δ' hδ' hδX using hnear
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ j, δ ≤ δ' j := ⟨min (δ' 0) (min (δ' 1) (δ' 2)), by simp [hδ'], fun j => by fin_cases j <;> simp⟩
  -- no point of `N` is near two bridges
  have hsep : ∃ ε > 0, ε ≤ δ ∧ ∀ z ∈ N, ∀ i j, i ≠ j → infDist z (E i) ≤ ε → ε < infDist z (E j) := by
    have hpair : ∀ i j, ∃ ε > 0, i ≠ j → ∀ z ∈ N, infDist z (E i) ≤ ε → ε < infDist z (E j) := by
      intro i j
      by_cases hij : i = j
      · exact ⟨1, one_pos, fun h => absurd hij h⟩
      have hc : Continuous fun z => max (infDist z (E i)) (infDist z (E j)) := (hd i).max (hd j)
      obtain ⟨x, hx, hmin⟩ := hNc.exists_isMinOn ⟨k, hkN⟩ hc.continuousOn
      have hpos : 0 < max (infDist x (E i)) (infDist x (E j)) := by
        by_contra h
        have h1 : infDist x (E i) = 0 := le_antisymm ((le_max_left _ _).trans (not_lt.1 h)) infDist_nonneg
        have h2 : infDist x (E j) = 0 := le_antisymm ((le_max_right _ _).trans (not_lt.1 h)) infDist_nonneg
        have h3 := ((hE i).isClosed.mem_iff_infDist_zero (hEne i)).2 h1
        have h4 := ((hE j).isClosed.mem_iff_infDist_zero (hEne j)).2 h2
        exact disjoint_left.1 (hXE i j hij) (hEX j ⟨h4, hNK hx⟩) h3
      refine ⟨max (infDist x (E i)) (infDist x (E j)) / 2, half_pos hpos, fun _ z hz hle => ?_⟩
      have h5 : max (infDist x (E i)) (infDist x (E j)) ≤ max (infDist z (E i)) (infDist z (E j)) := hmin hz
      rcases le_max_iff.1 h5 with h6 | h6
      · linarith
      · linarith
    choose ε hε hεs using hpair
    have hfin : (Finset.univ : Finset (Fin 3 × Fin 3)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
    set m := Finset.univ.inf' hfin fun p : Fin 3 × Fin 3 => ε p.1 p.2 with hm
    have hmp : 0 < m := (Finset.lt_inf'_iff _).2 fun p _ => hε p.1 p.2
    refine ⟨min δ m, lt_min hδ hmp, min_le_left _ _, fun z hz i j hij hle => ?_⟩
    have h1 : min δ m ≤ ε i j := (min_le_right _ _).trans (Finset.inf'_le (fun p : Fin 3 × Fin 3 => ε p.1 p.2) (Finset.mem_univ (i, j)))
    exact h1.trans_lt (hεs i j hij z hz (hle.trans h1))
  obtain ⟨ε, hε, hεδ, hεs⟩ := hsep
  -- compact connected parts of the neighbourhoods
  have hC : ∀ j, ∃ C : Set ℂ, IsCompact C ∧ IsPreconnected C ∧ k ∈ C ∧ C ⊆ X j ∧ ∀ z ∈ N, infDist z (E j) ≤ ε → z ∈ C := by
    intro j
    have h1 : IsCompact (insert k (N ∩ {z | infDist z (E j) ≤ ε})) := (hNc.inter_right (isClosed_le (hd j) continuous_const)).insert k
    obtain ⟨C, c1, c2, c3, c4⟩ := exists_isCompact_isPreconnected_between h1 (hX j) (hXc j) (insert_subset (hkX j) fun z hz => hδX j z hz.1 ((show infDist z (E j) ≤ ε from hz.2).trans (hεδ.trans (hδle j))))
    have c3' := c3.trans interior_subset
    exact ⟨C, c1, c2, c3' (mem_insert _ _), c4, fun z hz h => c3' (mem_insert_of_mem _ ⟨hz, h⟩)⟩
  choose C hCc hCp hkC hCX hCN using hC
  -- the logarithms off the bridges
  set Z : Fin 3 → Set ℂ := fun j => (N ∩ {z | ε ≤ infDist z (E j)}) ∪ ⋃ i ∈ {i : Fin 3 | i ≠ j}, C i with hZ
  have hZc : ∀ j, IsClosed (Z j) := fun j => (hNc.isClosed.inter (isClosed_le continuous_const (hd j))).union (Set.Finite.isClosed_biUnion (toFinite _) fun i _ => (hCc i).isClosed)
  have hZE : ∀ j, E j ⊆ (Z j)ᶜ := by
    rintro j z hz (⟨-, h⟩ | h)
    · have h1 : infDist z (E j) = 0 := infDist_zero_of_mem hz
      have h2 : ε ≤ infDist z (E j) := h
      linarith
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hXE j i (Ne.symm hi)) (hCX i hzi) hz
  have hCZ : ∀ i j, i ≠ j → C i ⊆ Z j := fun i j hij z hz => .inr (mem_iUnion₂.2 ⟨i, hij, hz⟩)
  have hkZ : ∀ j, k ∈ Z j := fun j => by
    obtain ⟨i, _, _, hi, -⟩ := fin_three_third j
    exact hCZ i j hi (hkC i)
  have hlog : ∀ j, ∃ L : ℂ → ℂ, ContinuousOn L (Z j) ∧ (∀ z ∈ Z j, Complex.exp (L z) = (z - a) / (z - b)) ∧ L k = Complex.log ((k - a) / (k - b)) := by
    intro j
    obtain ⟨L, h1, h2⟩ := hasContinuousLogOn_sub_div_sub (hZc j) ((hEc j).subset_connectedComponentIn (hKE j ha) (hZE j) (hKE j hb))
    have h3 : Complex.exp (Complex.log ((k - a) / (k - b)) - L k) = 1 := by
      have h4 : Complex.exp (L k) = (k - a) / (k - b) := h2 (hkZ j)
      have h5 : (k - a) / (k - b) ≠ 0 := h4 ▸ Complex.exp_ne_zero _
      rw [Complex.exp_sub, Complex.exp_log h5, h4, div_self h5]
    refine ⟨fun z => L z + (Complex.log ((k - a) / (k - b)) - L k), h1.add continuousOn_const, fun z hz => ?_, by ring⟩
    rw [Complex.exp_add, h3, mul_one]; exact h2 hz
  choose L hLc hLe hLk using hlog
  -- two of them agree near the third bridge
  have hagree : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → EqOn (L i) (L l) (C j) := fun i j l hij hjl _ =>
    eqOn_of_exp_eq (hCp j) (hkC j) ((hLc i).mono (hCZ j i hij.symm)) ((hLc l).mono (hCZ j l hjl)) (fun x hx => by rw [hLe i x (hCZ j i hij.symm hx), hLe l x (hCZ j l hjl hx)]) (by rw [hLk, hLk])
  -- where two agree, they agree near
  set F : Set ℂ := {z | ∃ i l, i ≠ l ∧ z ∈ Z i ∧ z ∈ Z l ∧ L i z = L l z} with hF
  have hopen : ∀ z ∈ N, z ∈ F → ∃ i l, i ≠ l ∧ z ∈ Z i ∧ z ∈ Z l ∧ L i z = L l z ∧ ∀ᶠ x in 𝓝 z, x ∈ N → x ∈ Z i ∧ x ∈ Z l ∧ L i x = L l x := by
    intro z hz hzF
    have key : ∀ i l, i ≠ l → z ∈ Z i → z ∈ Z l → L i z = L l z → ε < infDist z (E i) → ε < infDist z (E l) → ∀ᶠ x in 𝓝 z, x ∈ N → x ∈ Z i ∧ x ∈ Z l ∧ L i x = L l x := by
      intro i l _ h1 h2 h3 h4 h5
      have h6 := eq_near_of_exp_eq (A := Z i ∩ Z l) ((hLc i).mono inter_subset_left) ((hLc l).mono inter_subset_right) (fun x hx => by rw [hLe i x hx.1, hLe l x hx.2]) ⟨h1, h2⟩ h3
      filter_upwards [h6, (hd i).continuousAt.eventually (lt_mem_nhds h4), (hd l).continuousAt.eventually (lt_mem_nhds h5)] with x a1 a2 a3 hxN
      have b1 : x ∈ Z i := .inl ⟨hxN, a2.le⟩
      have b2 : x ∈ Z l := .inl ⟨hxN, a3.le⟩
      exact ⟨b1, b2, a1 ⟨b1, b2⟩⟩
    by_cases hc : ∃ j, infDist z (E j) ≤ ε
    · obtain ⟨j, hj⟩ := hc
      obtain ⟨i, l, hil, hij, hlj, -⟩ := fin_three_third j
      have h4 := hεs z hz j i hij.symm hj
      have h5 := hεs z hz j l hlj.symm hj
      have h1 : z ∈ Z i := .inl ⟨hz, h4.le⟩
      have h2 : z ∈ Z l := .inl ⟨hz, h5.le⟩
      have h3 := hagree i j l hij hlj.symm hil (hCN j z hz hj)
      exact ⟨i, l, hil, h1, h2, h3, key i l hil h1 h2 h3 h4 h5⟩
    · push Not at hc
      obtain ⟨i, l, hil, h1, h2, h3⟩ := hzF
      exact ⟨i, l, hil, h1, h2, h3, key i l hil h1 h2 h3 (hc i) (hc l)⟩
  -- so they agree everywhere
  have hall : N ⊆ F := by
    have hFcl : IsClosed F := by
      have e : F = ⋃ p ∈ {p : Fin 3 × Fin 3 | p.1 ≠ p.2}, {z | z ∈ Z p.1 ∩ Z p.2 ∧ L p.1 z = L p.2 z} := by
        ext z
        simp only [hF, mem_ofPred_eq, mem_iUnion, exists_prop, Prod.exists, mem_inter_iff, and_assoc]
      rw [e]
      refine Set.Finite.isClosed_biUnion (toFinite _) fun p _ => ?_
      have h1 : ContinuousOn (fun z => L p.1 z - L p.2 z) (Z p.1 ∩ Z p.2) := ((hLc p.1).mono inter_subset_left).sub ((hLc p.2).mono inter_subset_right)
      have h2 := h1.preimage_isClosed_of_isClosed ((hZc p.1).inter (hZc p.2)) (isClosed_singleton (x := (0 : ℂ)))
      convert h2 using 1
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero]
    have : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 hNp
    have hu : ((↑) ⁻¹' F : Set N) = univ := by
      refine IsClopen.eq_univ ⟨hFcl.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩ ⟨⟨k, hkN⟩, 0, 1, by decide, hkZ 0, hkZ 1, by rw [hLk, hLk]⟩
      obtain ⟨i, l, hil, -, -, -, h⟩ := hopen z z.2 hz
      filter_upwards [continuous_subtype_val.continuousAt.eventually h] with x hx
      obtain ⟨h1, h2, h3⟩ := hx x.2
      exact ⟨i, l, hil, h1, h2, h3⟩
    exact fun z hz => (hu ▸ mem_univ (⟨z, hz⟩ : N) : (⟨z, hz⟩ : N) ∈ ((↑) ⁻¹' F : Set N))
  -- the value of the majority
  have hall' : ∀ z, z ∈ N → ∃ i l, i ≠ l ∧ z ∈ Z i ∧ z ∈ Z l ∧ L i z = L l z := fun z hz => hall hz
  choose! i l hil hi hl hv using hall'
  have huniq : ∀ z ∈ N, ∀ i' l', i' ≠ l' → z ∈ Z i' → z ∈ Z l' → L i' z = L l' z → L (i z) z = L i' z := by
    intro z hz i' l' h1 h2 h3 h4
    rcases fin_three_pairs (i z) (l z) i' l' (hil z hz) h1 with h | h | h | h
    · rw [h]
    · rw [h, h4]
    · rw [hv z hz, h]
    · rw [hv z hz, h, h4]
  suffices h : HasContinuousLogOn (fun z => (z - a) / (z - b)) N from h.mono ((subset_insert k M).trans hMN')
  refine ⟨fun z => L (i z) z, fun z hz => ?_, fun z hz => hLe (i z) z (hi z hz)⟩
  obtain ⟨i', l', hil', h1, h2, h3, h4⟩ := hopen z hz ⟨i z, l z, hil z hz, hi z hz, hl z hz, hv z hz⟩
  have h5 : ContinuousWithinAt (L i') (Z i') z := hLc i' z h1
  have h6 : Tendsto (L i') (𝓝[N] z) (𝓝 (L i' z)) := by
    refine h5.mono_left ?_
    rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
    filter_upwards [h4] with x hx hxN using (hx hxN).1
  change Tendsto (fun z => L (i z) z) (𝓝[N] z) (𝓝 (L (i z) z))
  rw [huniq z hz i' l' hil' h1 h2 h3]
  refine h6.congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [h4] with x hx hxN
  obtain ⟨b1, b2, b3⟩ := hx hxN
  exact (huniq x hxN i' l' hil' b1 b2 b3).symm

/-- **Three bridges between two disjoint compact sets have no common neighbour.** -/
theorem not_three_bridges {K₁ K₂ : Set ℂ} {k : ℂ} {E X : Fin 3 → Set ℂ} (h1 : IsCompact K₁) (h2 : IsCompact K₂) (hdis : Disjoint K₁ K₂) (hne1 : K₁.Nonempty) (hne2 : K₂.Nonempty)
    (hE : ∀ j, IsCompact (E j)) (hEc : ∀ j, IsPreconnected (E j)) (hKE : ∀ j, K₁ ∪ K₂ ⊆ E j) (hX : ∀ j, IsOpen (X j)) (hXc : ∀ j, IsPreconnected (X j)) (hkX : ∀ j, k ∈ X j) (hEX : ∀ j, E j \ (K₁ ∪ K₂) ⊆ X j) (hXE : ∀ i j, i ≠ j → Disjoint (X j) (E i)) : False := by
  obtain ⟨a, ha⟩ := hne1
  obtain ⟨b, hb⟩ := hne2
  -- a level of the distance to `K₁` separates
  obtain ⟨x, hx, hmin⟩ := h2.exists_isMinOn ⟨b, hb⟩ (continuous_infDist_pt K₁).continuousOn
  have hpos : 0 < infDist x K₁ := (h1.isClosed.notMem_iff_infDist_pos ⟨a, ha⟩).1 fun h => disjoint_left.1 hdis h hx
  set d := infDist x K₁ / 2 with hd
  have hd0 : 0 < d := half_pos hpos
  set M : Set ℂ := {z | infDist z K₁ = d} with hM
  have hMcl : IsClosed M := isClosed_eq (continuous_infDist_pt K₁) continuous_const
  have hMb : IsBounded M := (h1.isBounded.thickening (δ := 2 * d)).subset fun z (hz : infDist z K₁ = d) => (mem_thickening_iff_infDist_lt ⟨a, ha⟩).2 (by rw [hz]; linarith)
  have hMc : IsCompact M := isCompact_of_isClosed_isBounded hMcl hMb
  have hbd : ∀ y ∈ K₂, d < infDist y K₁ := fun y hy => by have : infDist x K₁ ≤ infDist y K₁ := hmin hy; linarith
  have hMK : Disjoint M (K₁ ∪ K₂) := disjoint_left.2 fun z hz hzK => by
    have hz' : infDist z K₁ = d := hz
    rcases hzK with h | h
    · rw [infDist_zero_of_mem h] at hz'; linarith
    · linarith [hbd z h]
  -- the bridges are in one component of the complement; the first bridge gives a logarithm in the others
  have hXK : ∀ j, X j ⊆ (K₁ ∪ K₂)ᶜ := fun j z hz hzK => by
    obtain ⟨i, _, _, hi, -⟩ := fin_three_third j
    exact disjoint_left.1 (hXE i j hi) hz (hKE i hzK)
  have hKo : IsOpen (K₁ ∪ K₂)ᶜ := (h1.union h2).isClosed.isOpen_compl
  set U := connectedComponentIn (K₁ ∪ K₂)ᶜ k with hU
  have hUo : IsOpen U := hKo.connectedComponentIn
  have hkU : k ∈ U := mem_connectedComponentIn (hXK 0 (hkX 0))
  have hc1 : IsClosed (M ∩ U) := by
    have e : M ∩ U = M \ ⋃ y ∈ (K₁ ∪ K₂)ᶜ \ U, connectedComponentIn (K₁ ∪ K₂)ᶜ y := by
      ext z
      constructor
      · rintro ⟨hz, hzU⟩
        refine ⟨hz, fun h => ?_⟩
        obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 h
        exact hy.2 (by rw [hU, connectedComponentIn_eq hzU, ← connectedComponentIn_eq hzy]; exact mem_connectedComponentIn hy.1)
      · rintro ⟨hz, hzU⟩
        refine ⟨hz, by_contra fun h => hzU ?_⟩
        have h' : z ∈ (K₁ ∪ K₂)ᶜ := fun h => disjoint_left.1 hMK hz h
        exact mem_iUnion₂.2 ⟨z, ⟨h', h⟩, mem_connectedComponentIn h'⟩
    rw [e]
    exact hMcl.sdiff (isOpen_biUnion fun _ _ => hKo.connectedComponentIn)
  have hc2 : IsClosed (M \ U) := hMcl.sdiff hUo
  have hlog : HasContinuousLogOn (fun z => (z - a) / (z - b)) M := by
    classical
    obtain ⟨L₁, l1, l2⟩ := hasLog_of_bridges hUo isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hkU hE hEc hKE (.inl ha) (.inr hb) hX hXc hkX hEX hXE (hMc.of_isClosed_subset hc1 inter_subset_left) inter_subset_right
    have hE0 : E 0 ⊆ (M \ U)ᶜ := fun z hz hzM => by
      by_cases hzK : z ∈ K₁ ∪ K₂
      · exact disjoint_left.1 hMK hzM.1 hzK
      · exact hzM.2 ((hXc 0).subset_connectedComponentIn (hkX 0) (hXK 0) (hEX 0 ⟨hz, hzK⟩))
    obtain ⟨L₂, l3, l4⟩ := hasContinuousLogOn_sub_div_sub hc2 ((hEc 0).subset_connectedComponentIn (hKE 0 (.inl ha)) hE0 (hKE 0 (.inr hb)))
    have e1 : EqOn (U.piecewise L₁ L₂) L₁ (M ∩ U) := fun z hz => piecewise_eq_of_mem _ _ _ hz.2
    have e2 : EqOn (U.piecewise L₁ L₂) L₂ (M \ U) := fun z hz => piecewise_eq_of_notMem _ _ _ hz.2
    refine ⟨U.piecewise L₁ L₂, ?_, fun z hz => ?_⟩
    · rw [← inter_union_sdiff M U]
      exact (l1.congr e1).union_of_isClosed (l3.congr e2) hc1 hc2
    · by_cases hzU : z ∈ U
      · have := l2 ⟨hz, hzU⟩
        change Complex.exp _ = _
        rw [e1 ⟨hz, hzU⟩]; exact this
      · have := l4 ⟨hz, hzU⟩
        change Complex.exp _ = _
        rw [e2 ⟨hz, hzU⟩]; exact this
  have hcomp := mem_connectedComponentIn_of_hasContinuousLogOn hMcl hMb hlog
  -- but the component of `a` stays where the distance is less than `d`
  have haM : a ∈ Mᶜ := fun h => disjoint_left.1 hMK h (.inl ha)
  have hconn : IsPreconnected (connectedComponentIn Mᶜ a) := isPreconnected_connectedComponentIn
  have himg := (hconn.image (fun z => infDist z K₁) (continuous_infDist_pt K₁).continuousOn).ordConnected.out (mem_image_of_mem _ (mem_connectedComponentIn haM)) (mem_image_of_mem _ hcomp)
  obtain ⟨z, hz, hzd⟩ := himg ⟨by rw [infDist_zero_of_mem ha]; exact hd0.le, (hbd b hb).le⟩
  exact connectedComponentIn_subset _ _ hz hzd

end MLC.Plane

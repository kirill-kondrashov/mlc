import MlcUnconditional.Criterion
import MlcUnconditional.Rigidity

/-!
# What is proved without Jaswal's estimates, and what is left

Nothing in this file uses the estimates of Jaswal on the size of the copies.

* **`shrinks_of_divergent`**: the constant of the fat levels need not be uniform. If `κ_n · diam(K_{n+1})² ≤ area(H_n) + area(H_{n+1})` and `∑ κ_n = ∞`, the nest shrinks. In
  terms of radii: if `diam(K_{n+1}) ≤ C_n · r(H_n)`, it is enough that `∑ 1/C_n² = ∞`, so the constants may grow like `√n`.
* **`rigidity_of_satellite`**, `shrinks_of_bounded_satellite`: a nest that is, from some level on, satellite with bounded periods shrinks. This is the rigidity theorem of
  Kurik's project (on paper: Dudko and Lyubich), freed from the package of the estimates in `Rigidity.lean`.
* `Hard`: the nests that are left have infinitely many primitive levels, or are satellite from some level on with unbounded periods.
* **`locallyConnectedAt_or_hard`**: `M` is locally connected at every parameter that is not in a hard nest.
* `DivergentFat`: the hard nests have constants `κ_n` with a divergent sum. **`locallyConnected_of_divergentFat`**: this one estimate implies MLC. It is open here, and it is
  weaker than the uniform estimates.
-/

open Set Filter Topology MeasureTheory Metric

namespace MLC.Necklace

noncomputable section

/-! ## Divergence is enough -/

/-- The numerical part: `d` decreases, the `v n` have a finite sum, `κ n · d (n + 1) ^ 2 ≤ v n + v (n + 1)`, and `∑ κ n = ∞`; then `d` tends to `0`. -/
lemma tendsto_zero_of_divergent {d κ : ℕ → ℝ} {v : ℕ → ENNReal} (hd : Antitone d) (hd0 : ∀ n, 0 ≤ d n) (hv : ∑' n, v n ≠ ⊤) (hκ : ∀ n, 0 ≤ κ n) (hdiv : ¬ Summable κ)
    (h : ∀ n, ENNReal.ofReal (κ n * d (n + 1) ^ 2) ≤ v n + v (n + 1)) : Tendsto d atTop (𝓝 0) := by
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd0 n⟩
  have hlim := tendsto_atTop_ciInf hd hbdd
  obtain ⟨e, he⟩ : ∃ e, e = ⨅ n, d n := ⟨_, rfl⟩
  rw [← he] at hlim
  have hle : ∀ n, e ≤ d n := fun n => he ▸ ciInf_le hbdd n
  have he0 : 0 ≤ e := he ▸ le_ciInf hd0
  rcases he0.eq_or_lt with h0 | h0
  · rwa [← h0] at hlim
  exfalso
  have h2 : ∑' n, v (n + 1) ≠ ⊤ := ne_top_of_le_ne_top hv (tsum_comp_le_tsum_of_injective (add_left_injective 1) v)
  have h3 : ∑' n, ENNReal.ofReal (κ n * e ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hv, h2⟩) ?_
    rw [← tsum_add]
    exact tsum_le_tsum fun n => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0 (hle _) 2) (hκ n))).trans (h n)
  have h4 : Summable fun n => κ n * e ^ 2 := (ENNReal.summable_toReal h3).congr fun n => ENNReal.toReal_ofReal (mul_nonneg (hκ n) (by positivity))
  exact hdiv ((summable_mul_right_iff (by positivity)).1 h4)

/-- **A nest whose levels are fat with constants of divergent sum shrinks.** A level about which nothing is known has the constant `0`. -/
theorem shrinks_of_divergent {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (hdiv : ¬ Summable κ) {l : ℕ → T.P} (h : ∀ n, Fat (κ n) l n) :
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  choose ψ hψ using tuning.unif
  have hv : ∑' n, volume (T.main (T.pre l n)) ≠ ⊤ := by
    rw [← measure_iUnion (main_disjoint tuning l) fun n => (hψ _).measurable]
    exact ((measure_mono (iUnion_subset fun n => T.main_subset_M _)).trans_lt isCompact_M.isBounded.measure_lt_top).ne
  exact tendsto_zero_of_divergent (fun m n hmn => diam_mono (antitone_copy l hmn) (isCompact_copy _).isBounded) (fun n => diam_nonneg) hv hκ hdiv h

/-! ## Satellite nests with bounded periods -/

/-- **Rigidity** (Kurik; on paper Dudko and Lyubich), without the estimates of the size of the copies. -/
theorem rigidity_of_satellite (b : ℕ) : Rigidity b := fun l hl c c' hc hc' => by
  have S := Tn.sys Tn.dht
  exact Free.Bus.dlfib_of_wave waveBd b c c' (Wr.satFrom_zero S Tn.dht litRen hc fun n => (hl n).1) (T.feigType_of_bounded (level_mem c _ hc) (fun n => (hl n).2) fun m hm => hm.1.le)
    ((Wr.sameCopies_iff S Tn.dht litRen hc).2 hc')

/-- A nest with at most one common point shrinks. -/
lemma shrinks_of_unique {l : ℕ → T.P} (h : ∀ c c', T.Itin c l → T.Itin c' l → c' = c) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) :=
  (Research.Nest.tendsto_diam_zero_iff (fun _ => isCompact_copy _) (antitone_copy l)).2 fun c hc c' hc' => (h c c' (mem_iInter.1 hc) (mem_iInter.1 hc')).symm

/-- **A nest that is satellite with bounded periods from some level on shrinks.** -/
theorem shrinks_of_bounded_satellite {l : ℕ → T.P} {r b : ℕ} (hl : ∀ n, r ≤ n → T.satellite (l n) ∧ T.period (l n) ≤ b) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) :=
  shrinks_of_unique fun c c' hc hc' => by
    obtain ⟨d, rfl, hd⟩ := Wr.shift r hc
    obtain ⟨d', rfl, hd'⟩ := Wr.shift r hc'
    rw [rigidity_of_satellite b _ (fun n => hl _ (by omega)) d d' hd hd']

/-! ## What is left -/

/-- **The hard nests**: infinitely many primitive levels, or satellite from some level on with unbounded periods. The second class is the one of Problem 4.3 of Dudko's survey. -/
def Hard (l : ℕ → T.P) : Prop := (∃ᶠ n in atTop, ¬ T.satellite (l n)) ∨ ((∀ᶠ n in atTop, T.satellite (l n)) ∧ ∀ b, ∃ n, b < T.period (l n))

/-- **Every nest that is not hard shrinks.** -/
theorem shrinks_of_not_hard {l : ℕ → T.P} (h : ¬ Hard l) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  simp only [Hard, not_or, not_frequently, not_not, not_and, not_forall, not_exists, not_lt] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b, hb⟩ := h2 h1
  obtain ⟨r, hr⟩ := eventually_atTop.1 h1
  exact shrinks_of_bounded_satellite (r := r) (b := b) fun n hn => ⟨hr n hn, hb n⟩

/-- `M` is locally connected at a parameter whose nest shrinks. -/
lemma locallyConnectedAt_of_shrinks {c : M} {l : ℕ → T.P} (hl : T.Itin c l) (h : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0)) : Research.LocallyConnectedAtSet M c := by
  have h1 := (Research.Nest.tendsto_diam_zero_iff (fun n => isCompact_copy _) (antitone_copy l)).1 h
  intro U hU
  obtain ⟨V, hV, hVU, hVc⟩ := fiber c l hl (fun c' hc' => h1 (mem_iInter.2 hc') (mem_iInter.2 hl)) U hU
  exact ⟨V, hV, hVc.isPreconnected, hVU⟩

/-- **`M` is locally connected at every parameter that is not in a hard nest.** -/
theorem locallyConnectedAt_or_hard (c : M) : Research.LocallyConnectedAtSet M c ∨ ∃ l, T.Itin c l ∧ Hard l := by
  rcases locallyConnectedAt_or_infRen c with h | h
  · exact Or.inl h
  obtain ⟨l, hl⟩ := h.exists_itin T
  by_cases hh : Hard l
  · exact Or.inr ⟨l, hl, hh⟩
  · exact Or.inl (locallyConnectedAt_of_shrinks hl (shrinks_of_not_hard hh))

/-- **The estimate that is left**: every hard nest has constants with a divergent sum. -/
def DivergentFat : Prop := ∀ l : ℕ → T.P, Hard l → ∃ κ : ℕ → ℝ, (∀ n, 0 ≤ κ n) ∧ ¬ Summable κ ∧ ∀ n, Fat (κ n) l n

/-- **The estimate that is left implies the necklace statement.** -/
theorem statement_of_divergentFat (h : DivergentFat) : Statement := fun l => by
  by_cases hl : Hard l
  · obtain ⟨κ, h1, h2, h3⟩ := h l hl
    exact shrinks_of_divergent h1 h2 h3
  · exact shrinks_of_not_hard hl

/-- **The estimate that is left implies MLC.** -/
theorem locallyConnected_of_divergentFat (h : DivergentFat) : LocallyConnectedSpace M := locallyConnected_of_necklace (statement_of_divergentFat h)

end

end MLC.Necklace

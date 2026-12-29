import MLC.WrA
import MlcUnconditional.Implication

/-!
# A criterion for the necklace statement

Write `K_n` for the copies of a nest and `H_n` for their main hyperbolic components. The level `n` is **fat** if `κ · diam(K_{n+1})² ≤ area(H_n) + area(H_{n+1})`.

1. `tendsto_diam_of_fat`: a nest with infinitely many fat levels shrinks. The `H_n` are disjoint and in a bounded set, so their areas are summable and tend to `0`.
2. `FatLevels p₀`: primitive levels are fat; satellite levels are fat if the period is `≥ p₀` and not smaller than all earlier ones.
3. `FatLevels.shrinks_or`: then a nest that does not shrink is, from some level on, satellite with periods `< p₀`.
4. `Rigidity p₀`: such a nest has only one common point.
5. **`statement_of_fat_of_rigid`**: so NS holds, and by `Implication.lean` MLC.

The two hypotheses are weaker than the estimates in the preprints of Manvir Jaswal, and nothing here uses them.
-/

open Set Filter Topology MeasureTheory Metric

namespace MLC.Necklace

noncomputable section

/-! ## The main components -/

/-- The main components of different copies are disjoint. -/
theorem main_disjoint' {v w : List T.P} (hvw : v ≠ w) : Disjoint (T.main v) (T.main w) := by
  have key : ∀ (v u : List T.P), u ≠ [] → Disjoint (T.main v) (T.main (v ++ u)) := by
    intro v u hu
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, -, rfl⟩, hy⟩
    rw [T.comp_append] at hy
    have h1 := T.comp_injective _ (Subtype.val_injective hy)
    obtain ⟨i, u, rfl⟩ := List.exists_cons_of_ne_nil hu
    refine tuning.card_disj i (T.comp u y) ?_
    change ((T.comp (i :: u) y : M) : ℂ) ∈ Card
    rw [h1]; exact hx
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, e⟩
  have e' := Subtype.val_injective e
  rcases T.prefix_or_prefix (c := T.comp v x) ⟨x, rfl⟩ ⟨y, e'⟩ with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact Set.disjoint_left.1 (key v u (by rintro rfl; simp at hvw)) ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, e⟩
  · exact Set.disjoint_left.1 (key w u (by rintro rfl; simp at hvw)) ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, e.symm⟩

/-! ## Fat levels -/

/-- **Infinitely many fat levels make a nest shrink.** `K` is a decreasing sequence of bounded sets, `H` are disjoint sets in a bounded region. -/
theorem tendsto_diam_of_fat {X : Type*} [PseudoMetricSpace X] {K : ℕ → Set X} (hK : ∀ n, Bornology.IsBounded (K n)) (hanti : Antitone K) {H : ℕ → Set ℂ}
    (hm : ∀ n, MeasurableSet (H n)) (hd : Pairwise (Function.onFun Disjoint H)) {S : Set ℂ} (hS : Bornology.IsBounded S) (hH : ∀ n, H n ⊆ S) {κ : ℝ} (hκ : 0 < κ)
    (hfat : ∃ᶠ n in atTop, ENNReal.ofReal (κ * diam (K (n + 1)) ^ 2) ≤ volume (H n) + volume (H (n + 1))) : Tendsto (fun n => diam (K n)) atTop (𝓝 0) := by
  have h1 : ∑' n, volume (H n) ≠ ⊤ := by
    rw [← measure_iUnion hd hm]
    exact ((measure_mono (iUnion_subset hH)).trans_lt hS.measure_lt_top).ne
  have h2 : Tendsto (fun n => volume (H n)) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h1
  have h3 : Tendsto (fun n => volume (H n) + volume (H (n + 1))) atTop (𝓝 0) := by simpa using h2.add (h2.comp (tendsto_add_atTop_nat 1))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn, hn'⟩ := (hfat.and_eventually (h3.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (show 0 < κ * ε ^ 2 by positivity))))).exists
  have h4 : diam (K (n + 1)) < ε := lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (hn.trans_lt hn')) hκ.le)
  refine ⟨n + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  exact (diam_mono (hanti hm) (hK _)).trans_lt h4

/-- **The level `n` of the nest `l` is fat**: the next copy is not large compared with the main components of the copies `n` and `n + 1`. -/
def Fat (κ : ℝ) (l : ℕ → T.P) (n : ℕ) : Prop :=
  ENNReal.ofReal (κ * diam (T.copy (T.pre l (n + 1))) ^ 2) ≤ volume (T.main (T.pre l n)) + volume (T.main (T.pre l (n + 1)))

/-- **A nest with infinitely many fat levels shrinks.** -/
theorem shrinks_of_fat {κ : ℝ} (hκ : 0 < κ) {l : ℕ → T.P} (h : ∃ᶠ n in atTop, Fat κ l n) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  choose ψ hψ using tuning.unif
  exact tendsto_diam_of_fat (H := fun n => T.main (T.pre l n)) (fun n => (isCompact_copy _).isBounded) (antitone_copy l) (fun n => (hψ _).measurable) (main_disjoint tuning l)
    isCompact_M.isBounded (fun n => T.main_subset_M _) hκ h

/-! ## The criterion -/

/-- A sequence of numbers that is not `< p₀` from some place on has, after finitely many terms are dropped, infinitely many weak records `≥ p₀`. -/
lemma exists_records {q : ℕ → ℕ} {p₀ : ℕ} (h : ∃ᶠ n in atTop, p₀ ≤ q n) : ∃ s, ∃ᶠ n in atTop, 1 ≤ n ∧ p₀ ≤ q (s + n) ∧ ∀ k < n, q (s + k) ≤ q (s + n) := by
  by_cases hb : ∃ b, ∀ n, q n ≤ b
  · obtain ⟨b, hb⟩ := hb
    obtain ⟨Q, s, h1, h2⟩ := Wr.exists_limsup hb
    have hQ : p₀ ≤ Q := by
      obtain ⟨n, hn, hn'⟩ := (h.and_eventually (eventually_ge_atTop s)).exists
      exact hn.trans (h1 n hn')
    refine ⟨s, frequently_atTop.2 fun N => ?_⟩
    obtain ⟨n, hn, hn'⟩ := frequently_atTop.1 h2 (s + (N + 1))
    have e : s + (n - s) = n := by omega
    exact ⟨n - s, by omega, by omega, by rw [e, hn']; exact hQ, fun k _ => by rw [e, hn']; exact h1 _ (by omega)⟩
  · push Not at hb
    refine ⟨0, frequently_atTop.2 fun N => ?_⟩
    obtain ⟨n, h1, h2, h3⟩ := exists_record hb (N + 1) p₀
    exact ⟨n, by omega, by omega, by simpa using h2, fun k hk => by simpa using (h3 k hk).le⟩

/-- **The hypothesis on fat levels**, for the number `p₀`: with a constant that does not depend on the nest, the primitive levels are fat, and so are, in a nest of satellite
copies, the levels at the weak records `≥ p₀` of the period. -/
def FatLevels (p₀ : ℕ) : Prop :=
  (∃ κ > 0, ∀ (l : ℕ → T.P) (n : ℕ), ¬ T.satellite (l n) → Fat κ l n) ∧
    ∃ κ > 0, ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → ∀ n, 1 ≤ n → p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) → Fat κ l n

/-- **The hypothesis of rigidity**, for the number `b`: a nest of satellite copies with periods `≤ b` has at most one common point. -/
def Rigidity (b : ℕ) : Prop := ∀ l : ℕ → T.P, (∀ n, T.satellite (l n) ∧ T.period (l n) ≤ b) → ∀ c c', T.Itin c l → T.Itin c' l → c' = c

/-- **NS away from bounded satellite nests.** If levels are fat, every nest shrinks to a point, except possibly the nests that are, from some level on, satellite with
periods `< p₀`. -/
theorem FatLevels.shrinks_or {p₀ : ℕ} (h : FatLevels p₀) (l : ℕ → T.P) : (∃ r, ∀ n, r ≤ n → T.satellite (l n) ∧ T.period (l n) < p₀) ∨ ∀ c c', T.Itin c l → T.Itin c' l → c' = c := by
  obtain ⟨⟨κ₁, h1, hprim⟩, κ₂, h2, hrec⟩ := h
  -- a nest whose tail has infinitely many fat levels
  have tail : ∀ {κ : ℝ} (_ : 0 < κ) (l : ℕ → T.P) (s : ℕ), (∃ᶠ n in atTop, Fat κ (fun k => l (s + k)) n) → ∀ c c', T.Itin c l → T.Itin c' l → c' = c := fun hκ l s h c c' hc hc' => by
    obtain ⟨d, rfl, hd⟩ := Wr.shift s hc
    obtain ⟨d', rfl, hd'⟩ := Wr.shift s hc'
    rw [(Research.Nest.tendsto_diam_zero_iff (fun n => isCompact_copy _) (antitone_copy _)).1 (shrinks_of_fat hκ h) (mem_iInter.2 hd') (mem_iInter.2 hd)]
  by_cases hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)
  · exact Or.inr (tail h1 l 0 (hp.mono fun n hn => by simpa using hprim l n hn))
  simp only [not_frequently, not_not, eventually_atTop] at hp
  obtain ⟨r, hr⟩ := hp
  by_cases hb : ∃ᶠ n in atTop, p₀ ≤ T.period (l (r + n))
  · obtain ⟨s, hs⟩ := exists_records hb
    refine Or.inr (tail h2 l (r + s) (hs.mono fun n hn => ?_))
    simp only [← add_assoc] at hn
    exact hrec _ (fun k => hr _ (by omega)) n hn.1 hn.2.1 hn.2.2
  · simp only [not_frequently, not_le, eventually_atTop] at hb
    obtain ⟨m, hm⟩ := hb
    exact Or.inl ⟨r + m, fun n hn => ⟨hr n (by omega), by simpa [show r + (n - r) = n by omega] using hm (n - r) (by omega)⟩⟩

/-- **The criterion.** Fat levels and rigidity for one number `p₀` imply the necklace statement. -/
theorem statement_of_fat_of_rigid {p₀ : ℕ} (hF : FatLevels p₀) (hR : Rigidity p₀) : Statement := fun l =>
  (Research.Nest.tendsto_diam_zero_iff (fun _ => isCompact_copy _) (antitone_copy l)).2 fun c hc c' hc' => by
    rcases hF.shrinks_or l with ⟨r, hr⟩ | h
    · obtain ⟨d, rfl, hd⟩ := Wr.shift r (mem_iInter.1 hc)
      obtain ⟨d', rfl, hd'⟩ := Wr.shift r (mem_iInter.1 hc')
      rw [hR _ (fun n => ⟨(hr _ (by omega)).1, (hr _ (by omega)).2.le⟩) d d' hd hd']
    · exact (h c c' (mem_iInter.1 hc) (mem_iInter.1 hc')).symm

/-- **MLC from fat levels and rigidity.** -/
theorem locallyConnected_of_fat_of_rigid {p₀ : ℕ} (hF : FatLevels p₀) (hR : Rigidity p₀) : LocallyConnectedSpace M := locallyConnected_of_necklace (statement_of_fat_of_rigid hF hR)

end

end MLC.Necklace

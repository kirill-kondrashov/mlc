module

public import Theorem41.Inputs
public import Theorem41.Pairs

/-! # Theorem 4.1 of the preprint: the Mandelbrot set is locally connected

The proof of Theorem 4.1 in `docs/independent/ch_conclusion.tex`, step by step. Fix `c ∈ M`.

* `c` is not infinitely renormalizable: the theorem of Yoccoz (`Bd.yoc_countable`, with a
  countable exceptional set that `Bd.lcAt_of_countable` removes).
* Otherwise `c` has a nest of levels (Lemma 2.1, `TuningData.InfRen.exists_itin`), and one of
  * infinitely many primitive levels: the levels shrink by the pairs of Section 3.2 and criterion
    (3.5) (`shrink_of_primitive`);
  * finitely many primitive levels, bounded relative periods: the theorem of Dudko and Lyubich
    (`dudkoLyubich`);
  * finitely many primitive levels, unbounded relative periods: the levels shrink along the records
    by the pairs of Section 3.3 and criterion (3.5) (`shrink_of_satellite`).
  In the last two cases the nest is straightened once at its last primitive level (Lemma 2.2) and
  the result is carried back through the fixed prefix (Lemma 2.5).
* The closing step: local connectivity at every point gives `LocallyConnectedSpace` (`closing`).

The two-point argument is in `Theorem41.Pairs` and `Theorem41.Expansion`, which use Mathlib,
Tau Ceti and the criterion of `../palomar`. The cited inputs come from K. Kurik's library
`mandelbrot-mlc` (Apache-2.0), through `Theorem41.Inputs`; its size bounds for the copies are not
used. -/

@[expose] public section

open Set Filter Topology Metric

namespace MLC.Theorem41

open MLC.Bd MLC.Wr

/-- **The closing step of Theorem 4.1.** If every point has arbitrarily small connected
neighbourhoods, the space is locally connected. -/
theorem closing {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected V) : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨V, hV, hVU, hc⟩ := h x U hU
  exact ⟨V, hV, hc.isPreconnected, hVU⟩

/-- The Mandelbrot set of the library is that of Section 3. -/
lemma M_eq_Mset : (M : Set ℂ) = MlcTwoPoint.Mset := rfl

/-! ## The nest -/

lemma length_pre (l : ℕ → T.P) (n : ℕ) : (T.pre l n).length = n := by simp [TuningData.pre]

lemma pre_succ (l : ℕ → T.P) (n : ℕ) : T.pre l (n + 1) = T.pre l n ++ [l n] := by
  simp [TuningData.pre, List.range_succ]

lemma two_pow_length_le (w : List T.P) : 2 ^ w.length ≤ T.wordPeriod w := by
  induction w with
  | nil => simp [TuningData.wordPeriod]
  | cons i w ih =>
    rw [List.length_cons, pow_succ', show T.wordPeriod (i :: w) = T.period i * T.wordPeriod w by
      simp [TuningData.wordPeriod]]
    exact Nat.mul_le_mul (T.two_le_period i) ih

lemma le_wordPeriod_pre (l : ℕ → T.P) (n : ℕ) : n ≤ T.wordPeriod (T.pre l n) := by
  have h := two_pow_length_le (T.pre l n)
  rw [length_pre] at h
  exact Nat.lt_two_pow_self.le.trans h

/-- The boundary of each level lies in `∂M`. -/
lemma frontier_level (l : ℕ → T.P) (n : ℕ) :
    frontier (Subtype.val '' T.copy (T.pre l (n + 1))) ⊆ frontier MlcTwoPoint.Mset := by
  rw [pre_succ, TuningData.copy, ← range_comp]
  exact frontier_copy _ _

/-- A level whose diameter is at most `ε`. -/
lemma small_of_diam_le {l : ℕ → T.P} {n : ℕ} {ε : ℝ}
    (h : diam (Subtype.val '' T.copy (T.pre l n)) ≤ ε) :
    ∀ x ∈ T.copy (T.pre l n), ∀ y ∈ T.copy (T.pre l n), ‖(x : ℂ) - y‖ ≤ ε := fun x hx y hy => by
  rw [← dist_eq_norm]
  exact (dist_le_diam_of_mem (T.isCompact_copy _).isBounded (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy)).trans h

/-! ## Shrinking of the levels by the two-point criterion -/

/-- **Infinitely many primitive levels shrink** (Sections 3.2 and 3.4). -/
theorem shrink_of_primitive {Ω : List T.P → T.P → Set ℂ} {L : ℝ}
    (hR : ∀ w i, ¬ T.satellite i → ∀ y : M, ∃ ω, Unif ω (Ω w i) (T.comp (w ++ [i]) y : M))
    (hΩ : ∀ w i, ¬ T.satellite i → ∀ c ∈ Ω w i,
      ‖MlcTwoPoint.Bp (T.wordPeriod (w ++ [i])) c‖ ≤ L)
    (hnear : Ly.NearB T Ω) {l : ℕ → T.P} (hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)) :
    ∀ ε > 0, ∃ n, ∀ x ∈ T.copy (T.pre l n), ∀ y ∈ T.copy (T.pre l n), ‖(x : ℂ) - y‖ ≤ ε := by
  intro ε hε
  have key : ∀ k, ∃ n ≥ k, ¬ T.satellite (l n) := fun k => by
    obtain ⟨n, h, hn⟩ := (hp.and_eventually (eventually_ge_atTop k)).exists
    exact ⟨n, hn, h⟩
  choose n hnk hns using key
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono hnk tendsto_id
  have hMc : IsPreconnected MlcTwoPoint.Mset := M_eq_Mset ▸ Btt.conn_M.isPreconnected
  have h := TwoPoint.tendsto_diam_primitive hMc (ι := ℕ) (l := atTop)
    (fun k => (T.comp (T.pre l (n k) ++ [l (n k)]) : MlcTwoPoint.Mset → MlcTwoPoint.Mset))
    (fun k => T.continuous_comp _) (fun k => T.comp_injective _)
    (fun k => frontier_copy (T.pre l (n k)) (l (n k)))
    (fun k => T.wordPeriod (T.pre l (n k) ++ [l (n k)]))
    (tendsto_atTop_mono (fun k => by
      rw [← pre_succ]; exact (Nat.le_succ _).trans (le_wordPeriod_pre l (n k + 1))) hn)
    (fun k => Ω (T.pre l (n k)) (l (n k))) L (fun k => hΩ _ _ (hns k))
    (fun k y => by
      obtain ⟨ω, hω⟩ := hR (T.pre l (n k)) (l (n k)) (hns k) y
      exact ⟨ω, hω.diff, hω.inj, hω.image, hω.zero⟩)
    (fun y hy => by
      obtain ⟨V, hV, h⟩ := hnear y hy
      exact ⟨V, hV, fun k ω hω y' hy' =>
        h _ _ (hns k) ω ⟨hω.diff, hω.inj, hω.image, hω.zero⟩ y' hy'⟩)
  obtain ⟨k, hk⟩ := (h.eventually (ge_mem_nhds hε)).exists
  refine ⟨n k + 1, small_of_diam_le ?_⟩
  rw [pre_succ, TuningData.copy, ← range_comp]
  exact hk

/-- **Satellite levels with unbounded relative periods shrink** (Sections 3.3 and 3.4), given the
comparison (3.2). -/
theorem shrink_of_satellite {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hsat : ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → ∀ ε > (0 : ℝ),
      ∃ p₀ : ℕ, ∀ n, 1 ≤ n → p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) →
      ∃ (Ψ : ℂ → ℂ) (ξ : ℂ), ‖ξ‖ = 1 ∧ DifferentiableOn ℂ Ψ (ball 0 (1 + κ)) ∧
        (∀ u ∈ ball (0 : ℂ) (1 + κ), ∃ z,
          (TwoPoint.quad (Ψ u))^[T.wordPeriod (T.pre l n)] z = z ∧
          deriv ((TwoPoint.quad (Ψ u))^[T.wordPeriod (T.pre l n)]) z = u) ∧
        ∀ c ∈ T.copy (T.pre l (n + 1)), ∃ u, ‖u - ξ‖ ≤ ε ∧ Ψ u = (c : ℂ))
    {l : ℕ → T.P} (hs : ∀ n, T.satellite (l n)) (hu : ∀ b, ∃ n, b < T.period (l n)) :
    ∀ ε > 0, ∃ n, ∀ x ∈ T.copy (T.pre l n), ∀ y ∈ T.copy (T.pre l n), ‖(x : ℂ) - y‖ ≤ ε := by
  intro ε hε
  have hκ0 := hκ.1
  obtain ⟨p₀, h⟩ := hsat l hs (κ / 4) (by linarith)
  -- strict records of the relative periods
  have key : ∀ k, ∃ n, max k 1 ≤ n ∧ max p₀ k ≤ T.period (l n) ∧
      ∀ j < n, T.period (l j) < T.period (l n) := fun k => exists_record hu (max k 1) (max p₀ k)
  choose n hn1 hnp hnr using key
  have hdata := fun k => h (n k) ((le_max_right _ _).trans (hn1 k))
    ((le_max_left _ _).trans (hnp k)) (fun j hj => (hnr k j hj).le)
  choose Ψ ξ hξ hΨ hper hcov using hdata
  set m : ℕ → ℕ := fun k => T.wordPeriod (T.pre l (n k)) with hm
  set p : ℕ → ℕ := fun k => T.period (l (n k)) with hp
  have hmtop : Tendsto m atTop atTop := tendsto_atTop_mono
    (fun k => ((le_max_left _ _).trans (hn1 k)).trans (le_wordPeriod_pre l (n k))) tendsto_id
  have hptop : Tendsto p atTop atTop :=
    tendsto_atTop_mono (fun k => (le_max_right _ _).trans (hnp k)) tendsto_id
  -- the exponent of the satellite test domains (3.4)
  set β : ℕ → ℝ := fun k => Real.log 2 + 4 * m k * Real.log 2 / p k with hβ
  have hβ0 : Tendsto (fun k => β k / m k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => Real.log 2 / (m k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hmtop)
    have h2 : Tendsto (fun k => 4 * Real.log 2 / (p k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hptop)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hmtop.eventually_gt_atTop 0] with k hk
    have : (m k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [β]; field_simp
  have hmaps : ∀ k, MapsTo (fun z => ξ k + (κ / 2 : ℝ) * z) (ball 0 1) (ball 0 (1 + κ)) :=
    fun k z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      refine (norm_add_le _ _).trans_lt ?_
      rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
  have hlim := TwoPoint.tendsto_diam_satellite (ι := ℕ) (l := atTop) m hmtop β hβ0
    (fun k z => Ψ k (ξ k + (κ / 2 : ℝ) * z))
    (fun k => (hΨ k).comp (by fun_prop) (hmaps k))
    (fun k u hu => by
      obtain ⟨z, hz, hd⟩ := hper k _ (hmaps k hu)
      refine ⟨z, hz, ?_⟩
      rw [hd]
      have h1 : ‖ξ k + (κ / 2 : ℝ) * u‖ < 2 := by
        have := mem_ball_zero_iff.1 (hmaps k hu)
        linarith [hκ.2]
      refine h1.trans_le ?_
      have h2 : Real.log 2 ≤ β k := le_add_of_nonneg_right (by positivity)
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ ≤ Real.exp (β k) := Real.exp_le_exp.2 h2)
    (fun k => Subtype.val '' T.copy (T.pre l (n k + 1)))
    (fun k => T.isCompact_copy _) (fun k => frontier_level l (n k))
    (fun k x hx => by
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨u, hu, e⟩ := hcov k c hc
      have hκ2 : ((κ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : κ / 2 ≠ 0)
      refine ⟨(u - ξ k) / (κ / 2 : ℝ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          div_le_iff₀ (by linarith)]
        linarith
      · show Ψ k (ξ k + (κ / 2 : ℝ) * ((u - ξ k) / (κ / 2 : ℝ))) = _
        rw [mul_div_cancel₀ _ hκ2, add_sub_cancel]; exact e)
  obtain ⟨k, hk⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  exact ⟨n k + 1, small_of_diam_le hk⟩

/-! ## Theorem 4.1 -/

/-- **[DL23, Theorem B] (Dudko and Lyubich)** for nests that are satellite from `M` with relative
periods at most `b`: such a parameter is the only one in its small copies. -/
theorem dudkoLyubich (b : ℕ) : DLFib b := Bus.dlfib_of_wave waveBd b

/-- **Theorem 4.1 at an infinitely renormalizable parameter.** -/
theorem lcAt_of_infRen {c : M} (hc : T.InfRen c) : LCAt c := by
  obtain ⟨⟨Ω, L, hR, hΩ, hnear⟩, ⟨κ, hκ, hsat⟩, hren, hlvl, hfib⟩ := data
  obtain ⟨l, hl⟩ := hc.exists_itin T
  by_cases hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)
  · -- infinitely many primitive levels
    exact hfib c l hl fun c' hc' => unique_of_small (shrink_of_primitive hR hΩ hnear hp) hl hc'
  simp only [not_frequently, not_not, eventually_atTop] at hp
  obtain ⟨r, hr⟩ := hp
  refine hfib c l hl fun c' hc' => ?_
  -- straighten at the last primitive level, and come back through the fixed prefix (Lemma 2.5)
  obtain ⟨d, rfl, hd⟩ := shift r hl
  obtain ⟨d', rfl, hd'⟩ := shift r hc'
  by_cases hb : ∃ b, ∀ k, T.period (l (r + k)) ≤ b
  · -- bounded relative periods
    obtain ⟨b, hb⟩ := hb
    rw [dudkoLyubich b d d' (satFrom_zero (Tn.sys Tn.dht) Tn.dht hren hd
        fun n => hr _ (by omega))
      (T.feigType_of_bounded (hlvl d _ hd) hb fun m hm => hm.1.le)
      ((sameCopies_iff (Tn.sys Tn.dht) Tn.dht hren hd).2 hd')]
  · -- unbounded relative periods: the records
    push Not at hb
    rw [unique_of_small (shrink_of_satellite hκ hsat (fun n => hr _ (by omega)) hb) hd hd']

/-- `M` is locally connected at each of its points. -/
theorem lcAt_all (c : M) : LCAt c := by
  obtain ⟨-, -, hren, hlvl, -⟩ := data
  have ren : Bd.Ren := fun d hd _ hfin => Tr.ren_words Tn.dht hren d hd fun h => by
    obtain ⟨l, hl⟩ := h.exists_itin T
    exact (infinite_range_of_injective ((lvl_mono l).injective.comp (add_left_injective 1))).mono
      (by rintro _ ⟨n, rfl⟩; exact hlvl d l hl (n + 1) (by omega)) hfin
  obtain ⟨E, hE, hY⟩ := Bd.yoc_countable hren Yoc.core ren
  refine Bd.lcAt_of_countable Btt.conn_M hE (fun d hdE => ?_) c
  by_cases hd : T.InfRen d
  · exact lcAt_of_infRen hd
  · exact hY d hdE hd

/-- **Theorem 4.1.** The Mandelbrot set is locally connected. -/
theorem theorem_4_1 : LocallyConnectedSpace
    {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} :=
  closing (X := M) fun c U hU => lcAt_all c U hU

end MLC.Theorem41

import Mlc.Research.AirplanePairs

/-!
# The outer fibre at a primitive root

Let `θ < θ' < θ + 1`, `2ⁿθ = θ + m`, `2ⁿθ' = θ' + m + 1`, and let the parameter rays `θ`, `θ'` land at `c₀`, with the wake `W`.

* `sideIn_of_lands_together` (`sideIn_of_lands_together_odd` for `2ⁿθ' = θ' + m'` with `m' - m` odd): if the dynamical rays `θ`, `θ'` of `f_c` land together at a repelling point, `c` is inside the pair `(θ, θ')`.
  Otherwise the rays `θ/2`, `θ'/2` land together at a point `v`, and `θ/2 + 1/2`, `θ'/2 + 1/2` at `-v`. The point `f^{n-1}(w)` of the cycle is
  the landing point of one ray of each pair, so it is `v = -v = 0`; but `0` is not on a repelling cycle.
* `eq_empty_of_finite_frontier`: a bounded open set of the plane with a finite frontier is empty.
* **`not_lands_together_off_wake`**: for `c ∈ M` off the closure of `W` the rays `θ`, `θ'` do not land together, if `f_c^n` has no fixed point of
  multiplier `1`. The set of the other `c` is open, as a point `c' ∉ M` near `c` would be on a parameter ray with an angle in `(θ, θ')`, and these
  rays are in `W`; and its frontier is finite.
* **`WakeNest.outer_fibre`**: if the wakes `W_k ⊃ W` of a nest contain `c₀`, and `θ`, `θ'` land together for `c ∈ M ∩ ⋂ W_k` (at repelling
  points), then `⋂ (M ∩ cl W_k) ∖ W = {c₀}`. So the sets `(M ∩ cl W_k) ∖ W` shrink to `c₀` (`WakeNest.outer_shrink`).
  `outer_fibre_of_finite` is the same for any sequence of wakes, with a finite exceptional set.
* **`airplane_outer_fibre`**: this holds at `c₀ = -7/4`, for the pairs `3/7 - 1/(84 · 8^k)`, `4/7 + 1/(84 · 8^k)`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ : ℂ} {n : ℕ} {θ θ' : ℝ} {m m' : ℤ}

/-! ## The critical value is inside the pair -/

/-- **If the periodic rays `θ`, `θ'` land together at a repelling point and the winding `m' - m` is odd, `c` is inside the pair.** If the winding is even,
`c` is outside (`not_side_double` for the rays `2^{n-1} θ`, `2^{n-1} θ'`). -/
theorem sideIn_of_lands_together_odd (hc : c ∈ MandelbrotSet) (hn : 1 ≤ n) (h12 : θ < θ') (h21 : θ' < θ + 1) (hθ : (2 : ℝ) ^ n * θ = θ + m)
    (hθ' : (2 : ℝ) ^ n * θ' = θ' + m') (hodd : ∃ s : ℤ, m' = m + 2 * s + 1) {w : ℂ} (hw : Lands c θ w) (hw' : Lands c θ' w)
    (hrep : 1 < ‖deriv ((fc c)^[n]) w‖) : SideIn θ θ' θ θ' c ∧ SideData θ θ' c := by
  have hfix : (fc c)^[n] w = w := iterate_fixed_of_landing hc hθ hw
  have hcw : c ≠ w := by
    rintro rfl
    refine iterate_ne_zero_of_repelling (n := 0) hn hfix rfl hrep (n - 1) ?_
    have h : fc c ((fc c)^[n - 1] c) = c := by
      rw [← Function.iterate_succ_apply' (fc c), Nat.succ_eq_add_one, Nat.sub_add_cancel hn, hfix]
    rw [fc_eq] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination h)
  have hD : SideData θ θ' c := ⟨w, w, 0, n, m, m', hn, by simpa using hθ, by simpa using hθ', by simpa using hw, by simpa using hw', hrep, hw, hw',
    by simp, hcw⟩
  refine ⟨?_, hD⟩
  have hoff : c ∉ rayGraph (psiU c) θ θ' w := fun h => hcw (rayGraph_inter_K hc h (by
    have : fc c 0 ∈ K c := fc_mem_K_iff.2 (zero_mem_K hc)
    rwa [fc_zero_eq] at this))
  rcases side_or_opposite hc h12 h21 hw hw' hoff with h | h
  · exact sideIn_iff_ptSide.2 ⟨w, tendsto_extRay_of_dynRay hw, tendsto_extRay_of_dynRay hw', h⟩
  exfalso
  obtain ⟨v, hv, hv'⟩ := exists_land_together_of_double hc (a := θ / 2) (b := θ' / 2) (k := 1) (by linarith) hn (m₁ := m) (m₂ := m')
    (by rw [show (2 : ℝ) ^ 1 * (θ / 2) = θ by ring]; exact hθ) (by rw [show (2 : ℝ) ^ 1 * (θ' / 2) = θ' by ring]; exact hθ') (by
      rw [show 2 * (θ' / 2) = θ' by ring, show 2 * (θ / 2) = θ by ring]
      exact sideIn_iff_ptSide.2 ⟨w, tendsto_extRay_of_dynRay hw', tendsto_extRay_of_dynRay hw.add_one, h⟩)
  have e2 : (2 : ℝ) * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ']; congr 1; omega
  have e : (2 : ℝ) ^ (n - 1) * θ = (θ + m) / 2 := by linear_combination (1 / 2 : ℝ) * hθ + (θ / 2) * e2
  have e' : (2 : ℝ) ^ (n - 1) * θ' = (θ' + m') / 2 := by linear_combination (1 / 2 : ℝ) * hθ' + (θ' / 2) * e2
  have l := hw.iterate hc (n - 1)
  have l' := hw'.iterate hc (n - 1)
  rw [e] at l
  rw [e'] at l'
  have h0 : (fc c)^[n - 1] w = 0 := by
    obtain ⟨s, hs⟩ := hodd
    rcases Int.even_or_odd' m with ⟨t, ht | ht⟩
    · have g := tendsto_nhds_unique l (tendsto_dynRay_add_int t (by rw [ht]; push_cast; ring) hv)
      have g' := tendsto_nhds_unique l' (tendsto_dynRay_add_int (t + s) (by rw [hs, ht]; push_cast; ring) (Lands.neg hc hv' 0))
      exact self_eq_neg.1 (g'.trans (congrArg Neg.neg g.symm))
    · have g := tendsto_nhds_unique l (tendsto_dynRay_add_int t (by rw [ht]; push_cast; ring) (Lands.neg hc hv 0))
      have g' := tendsto_nhds_unique l' (tendsto_dynRay_add_int (t + s + 1) (by rw [hs, ht]; push_cast; ring) hv')
      exact self_eq_neg.1 (g.trans (congrArg Neg.neg g'.symm))
  rw [(MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c w n).2 ⟨n - 1, by omega, h0⟩, norm_zero] at hrep
  linarith

/-- The case of the winding `1`. -/
theorem sideIn_of_lands_together (hc : c ∈ MandelbrotSet) (hn : 1 ≤ n) (h12 : θ < θ') (h21 : θ' < θ + 1) (hθ : (2 : ℝ) ^ n * θ = θ + m)
    (hθ' : (2 : ℝ) ^ n * θ' = θ' + (m + 1 : ℤ)) {w : ℂ} (hw : Lands c θ w) (hw' : Lands c θ' w) (hrep : 1 < ‖deriv ((fc c)^[n]) w‖) :
    SideIn θ θ' θ θ' c ∧ SideData θ θ' c :=
  sideIn_of_lands_together_odd hc hn h12 h21 hθ hθ' ⟨0, by ring⟩ hw hw' hrep

/-! ## The rays do not land together off the wake -/

/-- **A bounded open set of the plane with a finite frontier is empty.** -/
theorem eq_empty_of_finite_frontier {U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (hf : (frontier U).Finite) : U = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  have hconn : IsPreconnected (frontier U)ᶜ :=
    (hf.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hsub : (frontier U)ᶜ ⊆ U := by
    refine hconn.subset_left_of_subset_union hU isClosed_closure.isOpen_compl (disjoint_left.2 fun z h1 h2 => h2 (subset_closure h1))
      (fun z hz => ?_) ⟨x, fun h => by rw [hU.frontier_eq] at h; exact h.2 hx, hx⟩
    by_cases h : z ∈ closure U
    · exact Or.inl (by by_contra h'; exact hz (by rw [hU.frontier_eq]; exact ⟨h, h'⟩))
    · exact Or.inr h
  refine NormedSpace.unbounded_univ ℝ ℂ ((hb.union hf.isBounded).subset fun z _ => ?_)
  by_cases h : z ∈ frontier U
  · exact Or.inr h
  · exact Or.inl (hsub h)

/-- **For `c ∈ M` off the closure of the wake the rays `θ`, `θ'` do not land together**, if `f_c^n` has no fixed point of multiplier `1`. -/
theorem not_lands_together_off_wake (hn : 1 ≤ n) (h12 : θ < θ') (h21 : θ' < θ + 1) (hθ : (2 : ℝ) ^ n * θ = θ + m)
    (hθ' : (2 : ℝ) ^ n * θ' = θ' + m') (hodd : ∃ s : ℤ, m' = m + 2 * s + 1) (h₁ : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀)) (h₂ : Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀))
    (hc : c ∈ MandelbrotSet) (hcW : c ∉ closure (wake θ θ' c₀)) (hpar : ¬ ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = 1) {w : ℂ}
    (hw : Lands c θ w) : ¬ Lands c θ' w := by
  intro hw'
  set F : Set ℂ := {c | ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = 1} with hF
  have hFf : F.Finite := finite_parabolic hn
  have hWo := isOpen_wake h₁ h₂
  set A : Set ℂ := {c | c ∈ MandelbrotSet ∧ c ∉ closure (wake θ θ' c₀) ∧ c ∉ F ∧ ∃ w, Lands c θ w ∧ Lands c θ' w} with hA
  -- the landing points at a parameter that is not parabolic
  have rep : ∀ {d : ℂ}, d ∈ MandelbrotSet → d ∉ F → ∃ z z', Lands d θ z ∧ Lands d θ' z' ∧ 1 < ‖deriv ((fc d)^[n]) z‖ ∧ 1 < ‖deriv ((fc d)^[n]) z'‖ := by
    intro d hd hdF
    obtain ⟨z, hz, -, hr⟩ := landing_repelling_of_not_parabolic hd hn hθ hdF
    obtain ⟨z', hz', -, hr'⟩ := landing_repelling_of_not_parabolic hd hn hθ' hdF
    exact ⟨z, z', hz, hz', hr, hr'⟩
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro d ⟨hd, hdW, hdF, v, hv, hv'⟩
    obtain ⟨z, z', hz, -, hr, -⟩ := rep hd hdF
    rw [tendsto_nhds_unique hz hv] at hr
    obtain ⟨hS, hD⟩ := sideIn_of_lands_together_odd hd hn h12 h21 hθ hθ' hodd hv hv' hr
    filter_upwards [sideOn_eventually_of_mem h12 h21 (Or.inl ⟨rfl, rfl⟩) hd hD (Or.inl ⟨hd, hS⟩), isClosed_closure.isOpen_compl.mem_nhds hdW,
      hFf.isClosed.isOpen_compl.mem_nhds hdF] with e h1 h2 h3
    rcases h1 with ⟨heM, u, φ, s, hu, hu', -⟩ | ⟨heM, ξ, r, hr, rfl, l, hl1, hl2⟩
    · exact ⟨heM, h2, h3, u, hu, hu'⟩
    · refine (h2 (subset_closure (paraSector_subset_wake h12 h21 (mem_mandelbrot_of_tendsto h₁) ⟨(ξ + l, r), ⟨⟨hl1, hl2⟩, hr⟩, ?_⟩))).elim
      exact paraRay_add_int ξ l hr
  have hAf : (frontier A).Finite := by
    refine (hFf.insert c₀).subset fun d hd => ?_
    rw [hAo.frontier_eq] at hd
    have hdM : d ∈ MandelbrotSet := isClosed_mandelbrot.closure_subset (closure_mono (fun e (he : e ∈ A) => he.1) hd.1)
    by_contra hcon
    rw [mem_insert_iff, not_or] at hcon
    have hdW : d ∉ closure (wake θ θ' c₀) := by
      intro h
      by_cases h' : d ∈ wake θ θ' c₀
      · obtain ⟨e, he1, he2⟩ := mem_closure_iff.1 hd.1 _ hWo h'
        exact he2.2.1 (subset_closure he1)
      · exact hcon.1 (frontier_wake_inter_mandelbrot h₁ h₂ ⟨⟨h, by rwa [hWo.interior_eq]⟩, hdM⟩)
    obtain ⟨z, z', hz, hz', hr, hr'⟩ := rep hdM hcon.2
    obtain ⟨δ, hδ, H⟩ := landing_together_locally_constant hdM hn hθ hθ' hz hz' hr hr'
    obtain ⟨e, he1, he2⟩ := mem_closure_iff.1 hd.1 _ isOpen_ball (mem_ball_self hδ)
    obtain ⟨u, hu, hu'⟩ := he2.2.2.2
    have hzz := (H e he2.1 (by rwa [mem_ball, dist_eq_norm] at he1) u u hu hu').1 rfl
    exact hd.2 ⟨hdM, hdW, hcon.2, z, hz, hzz ▸ hz'⟩
  have h0 := eq_empty_of_finite_frontier hAo (isCompact_mandelbrot.isBounded.subset fun e (he : e ∈ A) => he.1) hAf
  have : c ∈ A := ⟨hc, hcW, hpar, w, hw, hw'⟩
  rw [h0] at this
  exact this

/-! ## The outer fibre -/

/-- **The outer fibre is one point**, for any sequence of wakes: `H` says that `θ`, `θ'` land together for the `c ∈ M` in the closures of all the wakes,
off a finite set `E`. -/
theorem outer_fibre_of_finite {a b : ℕ → ℝ} {x : ℕ → ℂ} (hl : ∀ k, Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 (x k)))
    (hr : ∀ k, Tendsto (paraRay (b k)) (𝓝[>] 1) (𝓝 (x k))) (hanti : Antitone fun k => MandelbrotSet ∩ closure (wake (a k) (b k) (x k)))
    (hn : 1 ≤ n) (h12 : θ < θ') (h21 : θ' < θ + 1) (hθ : (2 : ℝ) ^ n * θ = θ + m) (hθ' : (2 : ℝ) ^ n * θ' = θ' + m')
    (hodd : ∃ s : ℤ, m' = m + 2 * s + 1) (h₁ : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀)) (h₂ : Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀))
    (h0 : ∀ k, c₀ ∈ closure (wake (a k) (b k) (x k))) {E : Set ℂ} (hE : E.Finite)
    (H : ∀ c ∈ MandelbrotSet, (∀ k, c ∈ closure (wake (a k) (b k) (x k))) → c ∉ E → ∀ w w', Lands c θ w → Lands c θ' w' → w = w') :
    ⋂ k, (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀ = {c₀} := by
  have hc₀ := mem_mandelbrot_of_tendsto h₁
  have hWo := isOpen_wake h₁ h₂
  have hc₀W : c₀ ∉ wake θ θ' c₀ := fun h => wake_subset_compl h (Or.inl rfl)
  have hmem : c₀ ∈ ⋂ k, (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀ := mem_iInter.2 fun k => ⟨⟨hc₀, h0 k⟩, hc₀W⟩
  have hK : ∀ k, IsCompact (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) := fun k => isCompact_mandelbrot.inter_right isClosed_closure
  have hconn : IsPreconnected (⋂ k, (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀) :=
    isPreconnected_iInter_antitone (fun i j hij => sdiff_subset_sdiff_left (hanti hij)) (fun k => (hK k).diff hWo) fun k =>
      isPreconnected_diff_of_frontier (hK k).isClosed (isPreconnected_mandelbrot_inter_closure_wake (hl k) (hr k)) hWo
        (fun y hy => frontier_wake_inter_mandelbrot h₁ h₂ ⟨hy.1, hy.2.1⟩) ⟨hc₀, h0 k⟩ hc₀W
  have hfin : (⋂ k, (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀).Finite := by
    refine (((finite_parabolic hn).insert c₀).union hE).subset fun c hc => ?_
    rw [mem_iInter] at hc
    have hcM := (hc 0).1.1
    by_contra hcon
    rw [mem_union, mem_insert_iff, not_or, not_or] at hcon
    obtain ⟨⟨hcc, hcF⟩, hcE⟩ := hcon
    obtain ⟨z, hz, -, -⟩ := landing_repelling_of_not_parabolic hcM hn hθ hcF
    obtain ⟨z', hz', -, -⟩ := landing_repelling_of_not_parabolic hcM hn hθ' hcF
    have e := H c hcM (fun k => (hc k).1.2) hcE z z' hz hz'
    refine not_lands_together_off_wake hn h12 h21 hθ hθ' hodd h₁ h₂ hcM (fun h => hcc ?_) hcF hz (e ▸ hz')
    exact frontier_wake_inter_mandelbrot h₁ h₂ ⟨⟨h, by rw [hWo.interior_eq]; exact (hc 0).2⟩, hcM⟩
  exact (subsingleton_of_finite_preconnected hconn hfin).eq_singleton_of_mem hmem

namespace WakeNest

variable {a b : ℕ → ℝ} {x : ℕ → ℂ}

lemma closure_anti (W : WakeNest n a b x) : Antitone fun k => MandelbrotSet ∩ closure (wake (a k) (b k) (x k)) :=
  antitone_nat_of_succ_le fun k => inter_subset_inter_right _ (closure_mono (W.sub k))

/-- A parameter of `M` in the closures of all the wakes is in all the wakes. -/
lemma mem_of_mem_closure (W : WakeNest n a b x) (hc : c ∈ MandelbrotSet) (h : ∀ k, c ∈ closure (wake (a k) (b k) (x k))) (k : ℕ) :
    c ∈ wake (a k) (b k) (x k) := by
  by_contra h'
  have ho := isOpen_wake (W.land_left k) (W.land_right k)
  have e : c = x k := frontier_wake_inter_mandelbrot (W.land_left k) (W.land_right k) ⟨⟨h k, by rwa [ho.interior_eq]⟩, hc⟩
  exact W.root_not_mem_closure k (e ▸ h (k + 1))

/-- **The outer fibre is one point.** -/
theorem outer_fibre (W : WakeNest n a b x) (hn : 1 ≤ n) (h12 : θ < θ') (h21 : θ' < θ + 1) (hθ : (2 : ℝ) ^ n * θ = θ + m)
    (hθ' : (2 : ℝ) ^ n * θ' = θ' + m') (hodd : ∃ s : ℤ, m' = m + 2 * s + 1) (h₁ : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀))
    (h₂ : Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀)) (h0 : ∀ k, c₀ ∈ wake (a k) (b k) (x k))
    (H : ∀ c ∈ MandelbrotSet, (∀ k, c ∈ wake (a k) (b k) (x k)) → ∀ w w', Lands c θ w → Lands c θ' w' → w = w') :
    ⋂ k, (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀ = {c₀} :=
  outer_fibre_of_finite W.land_left W.land_right W.closure_anti hn h12 h21 hθ hθ' hodd h₁ h₂ (fun k => subset_closure (h0 k)) finite_empty
    fun c hc hcl _ => H c hc (W.mem_of_mem_closure hc hcl)

/-- **The outer parts `(M ∩ cl W_k) ∖ W` shrink to `c₀`.** -/
theorem outer_shrink (W : WakeNest n a b x) (h₁ : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀)) (h₂ : Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀))
    (hI : ⋂ k, (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀ = {c₀}) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀ ⊆ ball c₀ ε := by
  have hanti : Antitone fun k => (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀ :=
    fun i j hij => sdiff_subset_sdiff_left (W.closure_anti hij)
  refine exists_subset_nhds_of_isCompact hanti.directed_ge
    (fun k => (isCompact_mandelbrot.inter_right isClosed_closure).diff (isOpen_wake h₁ h₂)) ?_
  rw [hI, nhdsSet_singleton]
  exact ball_mem_nhds _ hε

end WakeNest

/-- **The outer fibre at `-7/4` is one point.** The parameter rays `a_k = 3/7 - 1/(84 · 8^k)`, `b_k = 4/7 + 1/(84 · 8^k)` land together at `x_k`;
their wakes `W_k` contain `-7/4` and the wake `W` of `3/7`, `4/7`; and the sets `(M ∩ cl W_k) ∖ W` shrink to `-7/4`. -/
theorem airplane_outer_fibre : ∃ x : ℕ → ℂ, WakeNest 3 airA airB x ∧ (∀ k, (-7 / 4 : ℂ) ∈ wake (airA k) (airB k) (x k)) ∧
    (∀ k, wake (3 / 7) (4 / 7) (-7 / 4) ⊆ wake (airA k) (airB k) (x k)) ∧
    (⋂ k, (MandelbrotSet ∩ closure (wake (airA k) (airB k) (x k))) \ wake (3 / 7) (4 / 7) (-7 / 4) = {-7 / 4}) ∧
    ∀ ε > 0, ∃ k, (MandelbrotSet ∩ closure (wake (airA k) (airB k) (x k))) \ wake (3 / 7) (4 / 7) (-7 / 4) ⊆ ball (-7 / 4) ε := by
  obtain ⟨x, W, h0, hsub, H⟩ := exists_airplane_nest
  obtain ⟨h₁, h₂⟩ := airplane_rays
  have hI := W.outer_fibre (m := 3) (m' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨0, by norm_num⟩ h₁ h₂ h0 H
  exact ⟨x, W, h0, hsub, hI, fun ε hε => W.outer_shrink h₁ h₂ hI hε⟩

end

end MLC.Quadratic

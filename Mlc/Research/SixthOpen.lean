import Mlc.Research.SixthInner
import Mlc.Research.TipOpen

/-!
# Lemma T at `i` and at `-i`

Let `W_n` be the wakes of the parameter rays `L_n`, `R_n` around `1/6`, with roots `x_n` (`SixthNest`), and `L_{n,k} ↓ L_n`,
`R_{n,k} ↑ R_n` the angles of `SixthInner`. Let `n ≥ 1` and let `x_n` be different from the root `x_0` of the `1/3`-limb. This
holds for all large `n`, because the wakes shrink to `±i`.

* `SixthNest.inner_paraRays_land`: the parameter rays `L_{n,k}`, `R_{n,k}` land together at a point `y_k ∈ W_n`. They do not land at
  `x_n`: after `3k + 2n + 2` doublings the dynamical rays `L_n` and `L_{n,k}` land at `α` and `-α`. So the wake `V_k` of the pair has
  its closed limb in `W_n`.
* `SixthNest.isPreconnected_inter_wake`: **`M ∩ W_n` is connected.** The connected sets `M ∩ closure V_k ∋ ±i` cover it up to a
  countable set, by `not_side_of_not_mem_wake` and the rigidity `false_of_not_inner`; then `isPreconnected_inter_of_countable`.
* So `i` and `-i` have arbitrarily small open neighbourhoods `U` with `U ∩ M` connected (`exists_open_connected_I_and_neg`), and
  **Lemma T holds at `i` and at `-i`** (`nonempty_parameterRealization_I`, `nonempty_parameterRealization_neg_I`).
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

variable {c α : ℂ}

/-- The root of a wake is in its closure. -/
lemma root_mem_closure_wake {θ₁ θ₂ : ℝ} {x : ℂ} (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 x)) (h12 : θ₁ < θ₂)
    (h21 : θ₂ < θ₁ + 1) : x ∈ closure (wake θ₁ θ₂ x) := by
  refine closure_mono (paraSector_subset_wake h12 h21 (mem_mandelbrot_of_tendsto h₁)) ?_
  refine isClosed_closure.mem_of_tendsto h₁ ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc : ContinuousAt (fun p : ℝ × ℝ => paraRay p.1 p.2) (θ₁, r) :=
    continuousOn_paraRay_joint.continuousAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds (show (1 : ℝ) < r from hr))
  have hc' : Tendsto (fun φ : ℝ => paraRay φ r) (𝓝[>] θ₁) (𝓝 (paraRay θ₁ r)) :=
    (hc.tendsto.comp ((continuous_id.prodMk continuous_const).tendsto θ₁)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc' ?_
  filter_upwards [Ioo_mem_nhdsGT h12] with φ hφ
  exact ⟨(φ, r), ⟨hφ, hr⟩, rfl⟩

/-- If the parameter ray `θ` lands at `x`, and `θ` falls on `1/7`, `2/7`, `4/7` after `N` doublings, then `f_x^N(x) = α`. -/
lemma Falls.iterate_eq {N : ℕ} {θ : ℝ} (h : Falls 0 N θ) {x : ℂ} (hα : SeventhsAt x α)
    (hl : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 x)) :
    Tendsto (fun s : ℝ => dynRay x θ s) (𝓝[>] 1) (𝓝 x) ∧ (fc x)^[N] x = α := by
  obtain ⟨m, hm⟩ := h.period
  have hd := dynRay_lands_at_paraRay_landing (k := N) (p := 3) (m := m) (by norm_num)
    (by rw [pow_add, mul_right_comm, mul_comm, hm]) hl (h.tendsto hα) hα.repelling₃
  exact ⟨hd, iterate_landing (mem_mandelbrot_of_tendsto hl) N hd (h.tendsto hα)⟩

namespace SixthNest

variable {x : ℕ → ℂ}

lemma wake_anti (h : SixthNest x) {m n : ℕ} (hmn : m ≤ n) :
    wake (sixthL n) (sixthR n) (x n) ⊆ wake (sixthL m) (sixthR m) (x m) := by
  induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact (h.wake_succ_subset n).trans ih

/-- The data in the wake `W_n`, `n ≥ 1`. -/
lemma data (h : SixthNest x) {n : ℕ} (hn : 1 ≤ n) (hc : c ∈ MandelbrotSet)
    (hcW : c ∈ wake (sixthL n) (sixthR n) (x n)) (hcZ : c ∉ misiurewiczTail 3) :
    (∃ α, SeventhsAt c α) ∧ SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c ∧
      SideIn (sixthL 1) (sixthR 1) (sixthL 1) (sixthR 1) c := by
  obtain ⟨h1, h2⟩ := sideIn_sevenths_of_mem_wake h.root h.land₁_zero h.land₂_zero hc (h.wake_subset_zero n hcW)
  exact ⟨h1, h2, h.sideIn 1 hc (h.wake_anti hn hcW) hcZ⟩

/-- `x_n ∈ W_0` if `x_n` is not the root of `W_0`. -/
lemma root_mem_wake_zero (h : SixthNest x) {n : ℕ} (hn : 1 ≤ n) (hx : x n ≠ x 0) : x n ∈ wake (1 / 7) (2 / 7) (x 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have b1 := (sixth_succ_bounds m).1
  have b2 := (sixth_bounds (m + 1)).2.1
  exact mem_wake_of_tendsto h.land₁_zero h.land₂_zero (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩
    (h.land₁ _) hx

/-- **The parameter rays `L_{n,k}`, `R_{n,k}` land together** at a point `y` of `W_n`, and their wake lies in `W_n`. -/
theorem inner_paraRays_land (h : SixthNest x) {n : ℕ} (hn : 1 ≤ n) (hx : x n ≠ x 0) (k : ℕ) :
    ∃ y : ℂ, Tendsto (paraRay (innerL n k)) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay (innerR n k)) (𝓝[>] 1) (𝓝 y) ∧
      y ∈ wake (sixthL n) (sixthR n) (x n) ∧
      wake (innerL n k) (innerR n k) y ⊆ wake (sixthL n) (sixthR n) (x n) ∧
      ∀ c ∈ MandelbrotSet, c ∈ wake (sixthL n) (sixthR n) (x n) → c ∉ misiurewiczTail (3 * k + 2 * n + 3) →
        SideData (innerL n k) (innerR n k) c := by
  have l₁ := h.land₁ n
  have l₂ := h.land₂ n
  have hxM := mem_mandelbrot_of_tendsto l₁
  obtain ⟨b1, b2, b3, b4⟩ := inner_bounds n k
  obtain ⟨b5, b6, b7, b8⟩ := sixth_bounds n
  obtain ⟨f1, f2⟩ := falls_inner n k
  obtain ⟨g1, g2⟩ := falls_sixth n
  have hfin := finite_misiurewiczTail (3 * k + 2 * n + 3)
  have hD : ∀ c ∈ MandelbrotSet, c ∈ wake (sixthL n) (sixthR n) (x n) → c ∉ misiurewiczTail (3 * k + 2 * n + 3) →
      SideData (innerL n k) (innerR n k) c := by
    intro c hcM hcW hcZ
    obtain ⟨⟨α, hα⟩, hS, hS1⟩ := h.data hn hcM hcW fun hc => hcZ (misiurewiczTail_mono (by omega) hc)
    exact sideData_inner hcM hα hS hS1 hcZ
  -- no ray that falls on the angles of `-α` lands at `x_n`
  have hne : ∀ {θ : ℝ} {y : ℂ}, Falls (1 / 2) (3 * k + 2 * n + 2) θ → Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 y) → y ≠ x n := by
    rintro θ y hθ hy rfl
    obtain ⟨⟨α, hα⟩, -⟩ := sideIn_sevenths_of_mem_wake h.root h.land₁_zero h.land₂_zero hxM (h.root_mem_wake_zero hn hx)
    have e₁ := ((g1.mono (show 2 * n + 1 ≤ 3 * k + 2 * n + 2 by omega)).iterate_eq hα l₁).2
    have e₂ := iterate_landing hxM _ (hθ.of_half.iterate_eq hα hy).1 (hθ.tendsto_neg hxM hα)
    have hα0 : α = 0 := self_eq_neg.1 (e₁.symm.trans e₂)
    have := hα.repelling
    rw [hα0] at this
    norm_num at this
  obtain ⟨y₁, hy₁⟩ := exists_paraRay_landing (1 / 6 - 1 / (42 * 4 ^ n) + 1 / (56 * 8 ^ k) / 4 ^ n)
  obtain ⟨y₂, hy₂⟩ := exists_paraRay_landing (1 / 6 + 5 / (42 * 4 ^ n) - 1 / (56 * 8 ^ k) / 4 ^ n)
  rw [show (((1 / 6 - 1 / (42 * 4 ^ n) + 1 / (56 * 8 ^ k) / 4 ^ n : ℚ)) : ℝ) = innerL n k by
    unfold innerL sixthL starE; push_cast; ring] at hy₁
  rw [show (((1 / 6 + 5 / (42 * 4 ^ n) - 1 / (56 * 8 ^ k) / 4 ^ n : ℚ)) : ℝ) = innerR n k by
    unfold innerR sixthR starE; push_cast; ring] at hy₂
  have hsec : ∀ φ r : ℝ, sixthL n < φ → φ < sixthR n → 1 < r → paraRay φ r ∈ wake (sixthL n) (sixthR n) (x n) :=
    fun φ r ha hb hr => paraSector_subset_wake (by linarith) (by linarith) hxM ⟨(φ, r), ⟨⟨ha, hb⟩, hr⟩, rfl⟩
  have hy₁W := mem_wake_of_tendsto l₁ l₂ (by linarith) (by linarith) ⟨b1, by linarith⟩ hy₁ (hne f1 hy₁)
  have hy₂W := mem_wake_of_tendsto l₁ l₂ (by linarith) (by linarith) ⟨by linarith, b4⟩ hy₂ (hne f2 hy₂)
  obtain ⟨tA, htA, hA⟩ := exists_paraRay_not_mem_finite (1 / 6) hfin
  obtain ⟨tB, htB, hB⟩ := exists_paraRay_not_mem_finite ((innerR n k + sixthR n) / 2) hfin
  have hyy : y₁ = y₂ := paraRays_land_together (isOpen_wake l₁ l₂) isPreconnected_wake (by linarith) (by linarith) hy₁ hy₂
    (fun r hr => hsec _ r b1 (by linarith) hr) (fun r hr => hsec _ r (by linarith) b4 hr) hy₁W hy₂W hfin
    ⟨_, tA, htA, b2, b3, hsec _ _ b6 b7 htA, hA⟩
    ⟨_, tB, htB, by linarith, by linarith, hsec _ _ (by linarith) (by linarith) htB, hB⟩
    fun c hc hcM => hD c hcM hc.1 fun hcZ => hc.2 (Or.inr hcZ)
  subst hyy
  exact ⟨y₁, hy₁, hy₂, hy₁W, wake_subset_wake l₁ l₂ hy₁ hy₂ (by linarith) b1 b4 (by linarith), hD⟩

/-- **`M ∩ W_n` is connected**, for `n ≥ 1` with `x_n ≠ x_0`. -/
theorem isPreconnected_inter_wake (h : SixthNest x) {n : ℕ} (hn : 1 ≤ n) (hx : x n ≠ x 0) :
    IsPreconnected (MandelbrotSet ∩ wake (sixthL n) (sixthR n) (x n)) := by
  have l₁ := h.land₁ n
  have l₂ := h.land₂ n
  choose y hy₁ hy₂ hyW hV hD using fun k => h.inner_paraRays_land hn hx k
  obtain ⟨b5, b6, b7, b8⟩ := sixth_bounds n
  have hb := fun k => inner_bounds n k
  set V : ℕ → Set ℂ := fun k => wake (innerL n k) (innerR n k) (y k) with hVdef
  -- the landing point of the ray `1/6` is in every `V_k`
  obtain ⟨s, hsI, hs, hsW⟩ := exists_sixth_landing h.root h.land₁_zero h.land₂_zero
  have hsq : s ^ 2 = -1 := by rcases hsI with rfl | rfl <;> simp
  have hsM := mem_mandelbrot_of_tendsto hs
  have hsV : ∀ k, s ∈ V k := by
    intro k
    obtain ⟨c1, c2, c3, c4⟩ := hb k
    refine mem_wake_of_tendsto (hy₁ k) (hy₂ k) (by linarith) (by linarith) ⟨c2, c3⟩ hs ?_
    intro e
    obtain ⟨⟨α, hα⟩, -⟩ := sideIn_sevenths_of_mem_wake h.root h.land₁_zero h.land₂_zero hsM hsW
    have hf := (falls_inner n k).1.of_half
    have e₁ := ((hf.mono (show _ ≤ 2 * (3 * k + 2 * n + 3) + 1 by omega)).iterate_eq hα (e ▸ hy₁ k)).2
    obtain ⟨e₂, hne⟩ := iterate_odd_of_sq hsq (3 * k + 2 * n + 3)
    rw [← e₂, e₁] at hne
    exact hne hα.fixed
  have hVW : ∀ k, MandelbrotSet ∩ closure (V k) ⊆ wake (sixthL n) (sixthR n) (x n) := by
    rintro k c ⟨hcM, hcl⟩
    by_cases hcV : c ∈ V k
    · exact hV k hcV
    have hfr : c ∈ frontier (V k) := ⟨hcl, by rwa [(isOpen_wake (hy₁ k) (hy₂ k)).interior_eq]⟩
    rcases frontier_wake_subset (hy₁ k) (hy₂ k) hfr with e | ⟨r, hr, e | e⟩
    · rw [e]; exact hyW k
    · exact (paraRay_mem hr (e ▸ hcM)).elim
    · exact (paraRay_mem hr (e ▸ hcM)).elim
  have hsA : ∀ k, s ∈ MandelbrotSet ∩ closure (V k) := fun k => ⟨hsM, subset_closure (hsV k)⟩
  refine isPreconnected_inter_of_countable (A := ⋃ k, MandelbrotSet ∩ closure (V k)) (p := s)
    (isOpen_wake l₁ l₂) (isPreconnected_mandelbrot_inter_closure_wake l₁ l₂)
    (isPreconnected_iUnion ⟨s, mem_iInter.2 hsA⟩ fun k => isPreconnected_mandelbrot_inter_closure_wake (hy₁ k) (hy₂ k))
    (iUnion_subset fun k c hc => ⟨hc.1, hVW k hc⟩) (mem_iUnion.2 ⟨0, hsA 0⟩) ?_
  -- off a countable set, every parameter of `M ∩ W_n` is in some `V_k`
  refine ((countable_iUnion fun N => (finite_misiurewiczTail N).countable).union (countable_range y)).mono ?_
  rintro c ⟨⟨hcM, hcW⟩, hcA⟩
  by_contra hcE
  rw [mem_union, not_or, mem_iUnion, not_exists] at hcE
  obtain ⟨hcZ, hcy⟩ := hcE
  obtain ⟨⟨α, hα⟩, hS, hS1⟩ := h.data hn hcM hcW (hcZ 3)
  refine false_of_not_inner hcM hα hS hS1 (h.sideIn n hcM hcW (hcZ _)) fun k => ?_
  obtain ⟨c1, c2, c3, c4⟩ := hb k
  exact not_side_of_not_mem_wake l₁ l₂ (by linarith) (by linarith) (hy₁ k) (hy₂ k) (finite_misiurewiczTail _) (hD k) hcM hcW
    (fun hcV => hcA (mem_iUnion.2 ⟨k, hcM, subset_closure hcV⟩)) (fun e => hcy ⟨k, e.symm⟩) (hcZ _)

/-- The landing point `±i` of the ray `1/6` has arbitrarily small open neighbourhoods `U` with `U ∩ M` connected. -/
theorem exists_open_connected (h : SixthNest x) : ∃ s : ℂ, (s = I ∨ s = -I) ∧ ∀ ε : ℝ, 0 < ε →
    ∃ U : Set ℂ, IsOpen U ∧ s ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball s ε := by
  obtain ⟨s, hsI, hsM, hsW, hshr⟩ := h.shrink
  refine ⟨s, hsI, fun ε hε => ?_⟩
  have hs0 : s ≠ x 0 := by
    intro e
    have := hsW 0
    rw [e] at this
    exact wake_subset_compl this (Or.inl rfl)
  obtain ⟨n, hball⟩ := hshr (min ε (dist (x 0) s)) (lt_min hε (dist_pos.2 hs0.symm))
  obtain ⟨b1, b2, b3, b4⟩ := sixth_bounds n
  have hxn : x n ∈ ball s (min ε (dist (x 0) s)) :=
    hball ⟨mem_mandelbrot_of_tendsto (h.land₁ n), root_mem_closure_wake (h.land₁ n) (by linarith) (by linarith)⟩
  have hx : x n ≠ x 0 := by
    intro e
    rw [e, mem_ball] at hxn
    exact lt_irrefl _ (hxn.trans_le (min_le_right _ _))
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun e => hx (by rw [e])
  have hU : wake (sixthL n) (sixthR n) (x n) ∩ ball s ε ∩ MandelbrotSet =
      MandelbrotSet ∩ wake (sixthL n) (sixthR n) (x n) :=
    Subset.antisymm (fun c hc => ⟨hc.2, hc.1.1⟩) fun c hc =>
      ⟨⟨hc.2, ball_subset_ball (min_le_left _ _) (hball ⟨hc.1, subset_closure hc.2⟩)⟩, hc.1⟩
  refine ⟨wake (sixthL n) (sixthR n) (x n) ∩ ball s ε, (isOpen_wake (h.land₁ n) (h.land₂ n)).inter isOpen_ball,
    ⟨hsW n, mem_ball_self hε⟩, ?_, inter_subset_right⟩
  rw [hU]
  exact ⟨⟨s, hsM, hsW n⟩, h.isPreconnected_inter_wake hn hx⟩

end SixthNest

/-! ## The two points `i` and `-i` -/

/-- The property of the open neighbourhoods passes to the conjugate point. -/
lemma exists_open_connected_conj {s : ℂ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ U : Set ℂ, IsOpen U ∧ s ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball s ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ conj s ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball (conj s) ε := by
  obtain ⟨U, hUo, hsU, hUc, hUs⟩ := h ε hε
  refine ⟨conj ⁻¹' U, hUo.preimage Complex.continuous_conj, by rwa [mem_preimage, Complex.conj_conj], ?_, ?_⟩
  · have e : conj ⁻¹' U ∩ MandelbrotSet = conj '' (U ∩ MandelbrotSet) := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨conj z, ⟨h1, conj_mem_mandelbrot.2 h2⟩, Complex.conj_conj z⟩
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        exact ⟨by rwa [mem_preimage, Complex.conj_conj], conj_mem_mandelbrot.2 h2⟩
    rw [e]
    exact hUc.image _ Complex.continuous_conj.continuousOn
  · intro z hz
    have := hUs hz
    rw [mem_ball] at this ⊢
    rwa [← Complex.dist_conj_conj, Complex.conj_conj]

/-- **Open connected neighbourhoods of `i` and `-i`.** Both points have arbitrarily small open neighbourhoods `U` such that
`U ∩ M` is connected. -/
theorem exists_open_connected_I_and_neg :
    (∀ ε : ℝ, 0 < ε → ∃ U : Set ℂ, IsOpen U ∧ I ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball I ε) ∧
    ∀ ε : ℝ, 0 < ε → ∃ U : Set ℂ, IsOpen U ∧ -I ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball (-I) ε := by
  obtain ⟨x, hx⟩ := exists_sixthNest
  obtain ⟨s, hsI, hs⟩ := hx.exists_open_connected
  have hs' := exists_open_connected_conj hs
  rcases hsI with rfl | rfl
  · rw [Complex.conj_I] at hs'
    exact ⟨hs, hs'⟩
  · rw [map_neg, Complex.conj_I, neg_neg] at hs'
    exact ⟨hs', hs⟩

/-- **Lemma T at `c = i`**: every return budget has a realization in the parameter plane at `i`. -/
theorem nonempty_parameterRealization_I (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet I b) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis exists_open_connected_I_and_neg.1 b

/-- **Lemma T at `c = -i`**: every return budget has a realization in the parameter plane at `-i`. -/
theorem nonempty_parameterRealization_neg_I (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (-I) b) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis exists_open_connected_I_and_neg.2 b

end

end MLC.Quadratic

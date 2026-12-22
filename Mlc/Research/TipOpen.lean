import Mlc.Research.TipApprox
import Mlc.Research.TipShrink
import Mlc.Research.TransferTight

/-!
# Lemma T at the tip `-2`

Let `W_n` be the wakes around the tip (`exists_tipWakes`), and `V_k ⊆ W_n` the wakes of the pairs of parameter rays `a_{n,k}`,
`1 - a_{n,k}`, `a_{n,k} ↓ θ_n`, landing at `y_k` (`tipApprox_of_tipWakes`).

* `not_side_of_not_mem_wake`: a parameter `c ∈ M ∩ W_n` outside `V_k`, `c ≠ y_k`, off a finite set, is not on the side
  `(a, 1 - a)` of the dynamical pair `a = a_{n,k}`.
* `false_of_not_side`: no parameter on the sides `(θ_m, 1 - θ_m)`, `2 ≤ m ≤ n`, is off the sides `(a_{n,k}, 1 - a_{n,k})` for
  all `k ≥ 1`. Indeed `(-f)^{n-1}(c)` would be in the strip around the fixed point `z` for all times, hence `z`
  (`StripData.eq_of_strip`), but it is on the side `(1/3, 2/3)` of the rays that land at `z`.
* So the connected sets `M ∩ closure V_k ∋ -2` cover `M ∩ W_n` up to a countable set, and **`M ∩ W_n` is connected**
  (`isPreconnected_mandelbrot_inter_tipWake`, by `isPreconnected_inter_of_countable`).
* The wakes shrink to `-2`: `-2` has arbitrarily small open neighbourhoods `U` with `U ∩ M` connected
  (`exists_open_connected_neg_two`), so **Lemma T holds at `-2`** (`nonempty_parameterRealization_neg_two`).
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

/-! ## A topological lemma -/

/-- Let `W` be open and `M ∩ closure W` connected. If `M ∩ W` is, up to a countable set, a nonempty connected set, then
`M ∩ W` is connected: a relatively clopen countable piece would meet all the small circles around each of its points. -/
theorem isPreconnected_inter_of_countable {M W A : Set ℂ} (hW : IsOpen W) (hT : IsPreconnected (M ∩ closure W))
    (hA : IsPreconnected A) (hAW : A ⊆ M ∩ W) {p : ℂ} (hp : p ∈ A) (hc : ((M ∩ W) \ A).Countable) :
    IsPreconnected (M ∩ W) := by
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → M ∩ W ⊆ u ∪ v → M ∩ W ∩ (u ∩ v) = ∅ → p ∈ u →
      (M ∩ W ∩ v).Nonempty → False := by
    rintro u v hu hv hcov hdisj hpu ⟨b, hbMW, hbv⟩
    have hAu : A ⊆ u := by
      have h := isPreconnected_iff_subset_of_disjoint.1 hA u v hu hv (hAW.trans hcov)
        (subset_empty_iff.1 (hdisj ▸ inter_subset_inter_left _ hAW))
      refine h.resolve_right fun h => ?_
      have : p ∈ M ∩ W ∩ (u ∩ v) := ⟨hAW hp, hpu, h hp⟩
      rw [hdisj] at this
      exact this
    have hB : (M ∩ W ∩ v).Countable := by
      refine hc.mono ?_
      rintro x ⟨hx, hxv⟩
      refine ⟨hx, fun hxA => ?_⟩
      have : x ∈ M ∩ W ∩ (u ∩ v) := ⟨hx, hAu hxA, hxv⟩
      rw [hdisj] at this
      exact this
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hW.inter hv) b ⟨hbMW.2, hbv⟩
    have hbp : 0 < dist p b := dist_pos.2 fun e => by
      have : b ∈ M ∩ W ∩ (u ∩ v) := ⟨hbMW, e ▸ hpu, hbv⟩
      rw [hdisj] at this
      exact this
    have himg : IsPreconnected ((fun x => dist x b) '' (M ∩ closure W)) :=
      hT.image _ (continuous_id.dist continuous_const).continuousOn
    have hIcc : Icc 0 (dist p b) ⊆ (fun x => dist x b) '' (M ∩ closure W) :=
      himg.Icc_subset ⟨b, ⟨hbMW.1, subset_closure hbMW.2⟩, dist_self b⟩
        ⟨p, ⟨(hAW hp).1, subset_closure (hAW hp).2⟩, rfl⟩
    have hsub : Ioo 0 (min r (dist p b)) ⊆ (fun x => dist x b) '' (M ∩ W ∩ v) := by
      intro ρ hρ
      obtain ⟨x, hx, rfl⟩ := hIcc ⟨hρ.1.le, (hρ.2.trans_le (min_le_right _ _)).le⟩
      have := hball (mem_ball.2 (hρ.2.trans_le (min_le_left _ _)))
      exact ⟨x, ⟨⟨hx.1, this.1⟩, this.2⟩, rfl⟩
    exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 (lt_min hr hbp)) ((hB.image _).mono hsub)
  intro u v hu hv hcov hne hne'
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  rcases hcov (hAW hp) with h | h
  · exact key u v hu hv hcov hempty h hne'
  · exact key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h hne

/-! ## The side outside the wake `V_k` -/

/-- **The side outside a wake.** Let `V = wake a (1 - a) y` lie in the wake `W` of the rays `θ`, `1 - θ`, and let the parameters
of `M ∩ W` off a finite set `Z` carry the data of the pair `a`, `1 - a`. A parameter `c ∈ M ∩ W` off `V`, `y` and `Z` is not
on the side `(a, 1 - a)` of the dynamical pair. -/
theorem not_side_of_not_mem_wake {θ a : ℝ} {x y : ℂ} (h₁ : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 x))
    (h₂ : Tendsto (paraRay (1 - θ)) (𝓝[>] 1) (𝓝 x)) (h0 : 0 < a) (h12 : a < 1 / 2)
    (hy₁ : Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y)) (hy₂ : Tendsto (paraRay (1 - a)) (𝓝[>] 1) (𝓝 y))
    {Z : Set ℂ} (hZ : Z.Finite)
    (hD : ∀ c ∈ MandelbrotSet, c ∈ wake θ (1 - θ) x → c ∉ Z → SideData a (1 - a) c) {c : ℂ}
    (hcM : c ∈ MandelbrotSet) (hcW : c ∈ wake θ (1 - θ) x) (hcV : c ∉ wake a (1 - a) y) (hcy : c ≠ y) (hcZ : c ∉ Z) :
    ¬ SideIn a (1 - a) a (1 - a) c := by
  have hcl₁ := isClosed_paraRayGraph h₁ h₂
  have hcl₂ := isClosed_paraRayGraph hy₁ hy₂
  set Γ := paraRayGraph θ (1 - θ) x ∪ paraRayGraph a (1 - a) y with hΓ
  have hcl : IsClosed Γ := hcl₁.union hcl₂
  have hΓM : Γ ∩ MandelbrotSet ⊆ {x, y} := by
    rintro w ⟨(h | ⟨r, hr, h | h⟩) | (h | ⟨r, hr, h | h⟩), hwM⟩
    · exact Or.inl h
    · exact (paraRay_mem hr (h ▸ hwM)).elim
    · exact (paraRay_mem hr (h ▸ hwM)).elim
    · exact Or.inr h
    · exact (paraRay_mem hr (h ▸ hwM)).elim
    · exact (paraRay_mem hr (h ▸ hwM)).elim
  have hcΓ₂ : c ∉ paraRayGraph a (1 - a) y := by
    rintro (h | ⟨r, hr, h | h⟩)
    · exact hcy h
    · exact paraRay_mem hr (h ▸ hcM)
    · exact paraRay_mem hr (h ▸ hcM)
  have hcΓ : c ∉ Γ := fun h => h.elim (wake_subset_compl hcW) hcΓ₂
  -- the component of `c` off the two graphs, and an exterior point of it off `Z`
  set C := connectedComponentIn Γᶜ c with hC
  have hCo : IsOpen C := hcl.isOpen_compl.connectedComponentIn
  have hcC : c ∈ C := mem_connectedComponentIn hcΓ
  have hCW : C ⊆ wake θ (1 - θ) x := by
    have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn hcC
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 (subset_union_left (s := paraRayGraph θ (1 - θ) x)
        (t := paraRayGraph a (1 - a) y))))
    rwa [← connectedComponentIn_eq hcW] at h
  obtain ⟨e, he, q, hq0, hq1, hq⟩ := exists_joinedOff_not_mem_of_countable hcl isCompact_mandelbrot
    ((Set.toFinite {x, y}).countable) hΓM hcΓ
  have heC : e ∈ C := (isPreconnected_range q.continuous).subset_connectedComponentIn ⟨0, hq0⟩
    (by rintro _ ⟨t, rfl⟩; exact hq t) ⟨1, hq1⟩
  obtain ⟨e', ⟨he'C, he'M⟩, he'Z⟩ := (hZ.countable.dense_compl ℝ).inter_open_nonempty _
    (hCo.inter isClosed_mandelbrot.isOpen_compl) ⟨e, heC, he⟩
  have hV : IsPreconnected (C \ Z) :=
    IsPreconnected.diff_finite_of_isOpen hCo isPreconnected_connectedComponentIn hZ
  have hoff : ∀ w ∈ C \ Z, w ∉ MandelbrotSet →
      ∀ ξ r : ℝ, 1 < r → paraRay ξ r = w → ∀ m : ℤ, ξ ≠ a + m ∧ ξ ≠ 1 - a + m := by
    intro w hw _ ξ r hr hξ m
    have hwΓ : w ∉ Γ := connectedComponentIn_subset _ _ hw.1
    constructor
    · intro e
      exact hwΓ (Or.inr (Or.inr ⟨r, hr, Or.inl (by rw [← hξ, e, paraRay_add_int _ _ hr])⟩))
    · intro e
      exact hwΓ (Or.inr (Or.inr ⟨r, hr, Or.inr (by rw [← hξ, e, paraRay_add_int _ _ hr])⟩))
  intro hside
  rcases side_clopen (by linarith) (by linarith) hV (fun w hw hwM => hD w hwM (hCW hw.1) hw.2) hoff with h | h
  · -- `e'` is in the sector `(a, 1 - a)`, so the component meets the wake `V`
    obtain ⟨ξ, r, hr, hξ, k, hk1, hk2⟩ := ((h e' ⟨he'C, he'Z⟩).resolve_left fun h => he'M h.1).2
    have he'V : e' ∈ wake a (1 - a) y := by
      refine paraSector_subset_wake (by linarith) (by linarith) (mem_mandelbrot_of_tendsto hy₁)
        ⟨(ξ + k, r), ⟨⟨hk1, hk2⟩, hr⟩, ?_⟩
      show paraRay (ξ + k) r = e'
      rw [paraRay_add_int _ _ hr, hξ]
    have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn he'C
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 (subset_union_right (s := paraRayGraph θ (1 - θ) x)
        (t := paraRayGraph a (1 - a) y))))
    rw [← connectedComponentIn_eq he'V] at h
    exact hcV (h hcC)
  · exact sideOn_disjoint (by linarith) (by linarith) (Or.inl ⟨hcM, hside⟩) (h c ⟨hcC, hcZ⟩)

/-! ## Rigidity -/

/-- In the dynamical plane the rays `θ_{m+1}` and `a_{m+1,k}` do not land at the same point. -/
lemma dyn_landing_ne {c z u v : ℂ} (hc : c ∈ MandelbrotSet) (h : ThirdsAt c z) (m k : ℕ)
    (hu : Tendsto (fun s : ℝ => dynRay c (thetaN (m + 1)) s) (𝓝[>] 1) (𝓝 u))
    (hv : Tendsto (fun s : ℝ => dynRay c (tipAngle (m + 1) k) s) (𝓝[>] 1) (𝓝 v)) : v ≠ u := by
  rintro rfl
  obtain ⟨i, hi⟩ := exists_tipAngle_image m k
  obtain ⟨i', hi'⟩ := exists_thetaN_image m k
  have hneg : Tendsto (fun s : ℝ => dynRay c (1 / 3 + 1 / 2) s) (𝓝[>] 1) (𝓝 (-z)) :=
    tendsto_dynRay_of_extRay
      ((isInvBottcher_psiU hc).tendsto_extRay_add_half hc (tendsto_extRay_of_dynRay h.1))
  have e₁ := iterate_landing hc (m + 1 + 2 * k) hu (tendsto_dynRay_add_int i' hi' h.2.1)
  have e₂ := iterate_landing hc (m + 1 + 2 * k) hv (tendsto_dynRay_add_int i (by rw [hi]; norm_num) hneg)
  exact h.ne_zero (self_eq_neg.1 (e₁.symm.trans e₂))

/-- The property carried by `-f`: `p` is on the side `θ_m`, and off the graph and the side of every pair `a_{m,k}`, `k ≥ 1`. -/
def TipOuter (c : ℂ) (m : ℕ) (p : ℂ) : Prop :=
  (∀ u, Tendsto (extRay (psiU c) (thetaN m)) (𝓝[>] 0) (𝓝 u) → PtSide (psiU c) (thetaN m) (1 - thetaN m) u p) ∧
    ∀ k, 1 ≤ k → ∀ v, Tendsto (extRay (psiU c) (tipAngle m k)) (𝓝[>] 0) (𝓝 v) →
      p ∉ rayGraph (psiU c) (tipAngle m k) (1 - tipAngle m k) v ∧
        ¬ PtSide (psiU c) (tipAngle m k) (1 - tipAngle m k) v p

/-- `-f` maps the level `m + 2` to the level `m + 1`. -/
lemma TipOuter.neg_fc {c z p : ℂ} (hc : c ∈ MandelbrotSet) (h : ThirdsAt c z) {m : ℕ}
    (hS2 : SideIn (thetaN 2) (1 - thetaN 2) (thetaN 2) (1 - thetaN 2) c)
    (hS : ∀ i, 2 ≤ i → i ≤ m + 2 → SideIn (thetaN i) (1 - thetaN i) (thetaN i) (1 - thetaN i) c)
    (hp : TipOuter c (m + 2) p) : TipOuter c (m + 1) (-fc c p) := by
  have hψ := isInvBottcher_psiU hc
  obtain ⟨h38, h12⟩ := thetaN_bounds (show 2 ≤ m + 2 by omega)
  obtain ⟨u, hu₁, hu₂, -⟩ := sideIn_iff_ptSide.1 (hS (m + 2) (by omega) le_rfl)
  have hpu := hp.1 u hu₁
  refine ⟨fun w' hw' => ?_, fun k hk w' hw' => ?_⟩
  · have := PtSide.neg_fc hψ hc (θ := thetaN (m + 2)) (by linarith) hu₁ hu₂ (w' := w')
      (by rwa [(two_mul_thetaN_sub (m + 1)).1]) hpu
    rwa [(two_mul_thetaN_sub (m + 1)).1, (two_mul_thetaN_sub (m + 1)).2] at this
  · obtain ⟨v, hv₁, hv₂⟩ := tipAngle_land_together hc hk (m + 1) hS2 hS
    have hne := dyn_landing_ne hc h (m + 1) k (tendsto_dynRay_of_extRay hu₁) hv₁
    replace hv₁ := tendsto_extRay_of_dynRay hv₁
    replace hv₂ := tendsto_extRay_of_dynRay hv₂
    have hlt := thetaN_lt_tipAngle (m + 2) k
    obtain ⟨ho₁, ho₂⟩ := hp.2 k hk v hv₁
    obtain ⟨hi₁, hi₂⟩ := fc_not_mem_side hψ hc (by linarith) hlt (tipAngle_lt_half _ hk) hu₁ hu₂ hv₁ hv₂ hne hpu
      ho₁ ho₂
    obtain ⟨e₁, e₂⟩ := two_mul_tipAngle_sub (m + 1) k
    have hfv : fc c v = -w' := by
      have := hψ.tendsto_extRay_add_half hc hw'
      rw [← e₁, show 2 * tipAngle (m + 1 + 1) k - 1 / 2 + 1 / 2 = 2 * tipAngle (m + 2) k by ring] at this
      exact tendsto_nhds_unique (hψ.tendsto_extRay_double hv₁) this
    have a₁ : tipAngle (m + 1) k + 1 / 2 = 2 * tipAngle (m + 2) k := by linarith
    have a₂ : 1 - tipAngle (m + 1) k + 1 / 2 = 2 - 2 * tipAngle (m + 2) k := by linarith
    rw [hfv] at hi₁ hi₂
    constructor
    · intro hg
      refine hi₁ ?_
      have := neg_mem_rayGraph hψ hc hg
      rwa [neg_neg, a₁, a₂] at this
    · intro hg
      refine hi₂ ?_
      have := hg.neg hψ hc
      rwa [neg_neg, a₁, a₂] at this

/-- **Rigidity.** A parameter `c ∈ M` on the sides `(θ_m, 1 - θ_m)`, `2 ≤ m ≤ n + 2`, is on the side `(a, 1 - a)` of a pair
`a = a_{n+2,k}`, `k ≥ 1`, or on its graph. -/
theorem false_of_not_side {c z : ℂ} (hc : c ∈ MandelbrotSet) (h : ThirdsAt c z) {n : ℕ}
    (hS : ∀ i, 2 ≤ i → i ≤ n + 2 → SideIn (thetaN i) (1 - thetaN i) (thetaN i) (1 - thetaN i) c)
    (hout : TipOuter c (n + 2) c) : False := by
  have hψ := isInvBottcher_psiU hc
  have hS2 := hS 2 le_rfl (by omega)
  have hcK : c ∈ K c := by
    have := fc_mem_K_iff.2 (zero_mem_K hc)
    simpa [fc] using this
  have hKneg : ∀ p ∈ K c, -fc c p ∈ K c := fun p hp => by
    rw [← fc_mem_K_iff, fc_neg]; exact fc_mem_K_iff.2 (fc_mem_K_iff.2 hp)
  -- descend to the level `1`
  have hdesc : ∀ m, m ≤ n + 1 → ∀ p ∈ K c, TipOuter c (m + 1) p → ∃ p ∈ K c, TipOuter c 1 p := by
    intro m
    induction m with
    | zero => exact fun _ p hpK hp => ⟨p, hpK, hp⟩
    | succ m ih =>
      intro hm p hpK hp
      exact ih (by omega) _ (hKneg p hpK) (hp.neg_fc hc h hS2 fun i hi him => hS i hi (by omega))
  obtain ⟨p, hpK, hp₁, hp₂⟩ := hdesc (n + 1) le_rfl c hcK hout
  -- the data of the strip
  choose w hw₁ hw₂ hw using fun j => sideIn_iff_ptSide.1 (inner_land_together hc hS2 j)
  have D : StripData c (psiU c) w z := ⟨hψ, hc, hw₁, hw₂, tendsto_extRay_of_dynRay h.1, tendsto_extRay_of_dynRay h.2.1,
    h.2.2.1, h.ne_zero⟩
  have hpz : PtSide (psiU c) (1 / 3) (1 - 1 / 3) z p := by
    have := hp₁ z (by rw [thetaN_one]; exact D.third₁)
    rwa [thetaN_one] at this
  have hin : ∀ i, InS (psiU c) w (2 * i + 1) p := fun i =>
    PtSide.mono_symm hψ hc (by linarith [(innerAngle_bounds (2 * i + 1)).1]) (innerAngle_odd_lt i) (by norm_num)
      D.third₁ (by have := D.third₂; rwa [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num] at this) (hw₂ _) hpz
  have hout' : ∀ i, OutS (psiU c) w (2 * (i + 1)) p := fun i => by
    have := hp₂ (i + 1) (by omega) (w (2 * (i + 1))) (by rw [tipAngle_one]; exact hw₁ _)
    rw [tipAngle_one] at this
    exact (D.cover _ this.1).resolve_left this.2
  have hrep : 1 < ‖2 * z‖ := h.one_lt_norm
  have e := D.eq_of_strip hrep hpK hin fun i => by
    cases i with
    | zero => exact D.out_mono (by rw [innerAngle_val.1, innerAngle_val.2.2.1]; norm_num) (hout' 0)
    | succ i => exact hout' i
  exact PtSide.not_mem hpz (Or.inl e)

/-! ## The connected pieces -/

/-- **`M` meets the open wakes `W_n` in connected sets.** -/
theorem isPreconnected_mandelbrot_inter_tipWake {x : ℕ → ℂ} {W' : Set ℂ} (hx : ∀ n, 2 ≤ n → TipWake W' n (x n))
    (hsub : ∀ n, 2 ≤ n → wake (thetaN (n + 1)) (1 - thetaN (n + 1)) (x (n + 1)) ⊆
      wake (thetaN n) (1 - thetaN n) (x n))
    (hT : ∀ c ∈ MandelbrotSet, c ∈ closure W' → ∃ z, ThirdsAt c z) {n : ℕ} (hn : 2 ≤ n) :
    IsPreconnected (MandelbrotSet ∩ wake (thetaN n) (1 - thetaN n) (x n)) := by
  have hWn := hx n hn
  obtain ⟨h38, h12⟩ := thetaN_bounds hn
  choose y hy₁ hy₂ _ hyW hV hD using fun k : ℕ => tipApprox_of_tipWakes hx hsub hT hn (show 1 ≤ k + 1 by omega)
  have hak : ∀ k, thetaN n < tipAngle n (k + 1) ∧ tipAngle n (k + 1) < 1 / 2 := fun k =>
    ⟨thetaN_lt_tipAngle n _, tipAngle_lt_half n (by omega)⟩
  set V : ℕ → Set ℂ := fun k => wake (tipAngle n (k + 1)) (1 - tipAngle n (k + 1)) (y k) with hVdef
  have h2 : ∀ k, (-2 : ℂ) ∈ MandelbrotSet ∩ closure (V k) := fun k =>
    ⟨MLC.Research.neg_two_mem_mandelbrot, neg_two_mem_closure_wake (hy₁ k) (hak k).2 (by linarith [(hak k).2])
      (by linarith [(hak k).1])⟩
  -- the closed limb of `V_k` lies in `W_n`
  have hVW : ∀ k, MandelbrotSet ∩ closure (V k) ⊆ wake (thetaN n) (1 - thetaN n) (x n) := by
    rintro k c ⟨hcM, hcl⟩
    by_cases hcV : c ∈ V k
    · exact hV k hcV
    have hfr : c ∈ frontier (V k) := ⟨hcl, by rwa [(isOpen_wake (hy₁ k) (hy₂ k)).interior_eq]⟩
    rcases frontier_wake_subset (hy₁ k) (hy₂ k) hfr with h | ⟨r, hr, e | e⟩
    · rw [h]; exact hyW k
    · exact (paraRay_mem hr (e ▸ hcM)).elim
    · exact (paraRay_mem hr (e ▸ hcM)).elim
  refine isPreconnected_inter_of_countable (A := ⋃ k, MandelbrotSet ∩ closure (V k)) (p := -2)
    (isOpen_wake hWn.land₁ hWn.land₂) (isPreconnected_mandelbrot_inter_closure_wake hWn.land₁ hWn.land₂)
    (isPreconnected_iUnion ⟨-2, mem_iInter.2 h2⟩ fun k => isPreconnected_mandelbrot_inter_closure_wake (hy₁ k) (hy₂ k))
    (iUnion_subset fun k c hc => ⟨hc.1, hVW k hc⟩) (mem_iUnion.2 ⟨0, h2 0⟩) ?_
  -- off a countable set, every parameter of `M ∩ W_n` is in some `V_k`
  refine ((countable_iUnion fun N => (finite_misiurewiczTail N).countable).union (countable_range y)).mono ?_
  rintro c ⟨⟨hcM, hcW⟩, hcA⟩
  by_contra hcE
  rw [mem_union, not_or, mem_iUnion, not_exists] at hcE
  obtain ⟨hcZ, hcy⟩ := hcE
  obtain ⟨z, hz⟩ := hT c hcM (subset_closure (hWn.sub hcW))
  have hS := sideIn_of_tipWakes hx hsub hcM hcW (hcZ n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine false_of_not_side hcM hz hS ⟨fun u hu => ?_, fun k hk v hv => ?_⟩
  · obtain ⟨u', hu₁, -, hu'⟩ := sideIn_iff_ptSide.1 (hS (m + 2) hn le_rfl)
    rwa [tendsto_nhds_unique hu hu₁]
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hcV : c ∉ V k := fun h => hcA (mem_iUnion.2 ⟨k, hcM, subset_closure h⟩)
    have hns := not_side_of_not_mem_wake hWn.land₁ hWn.land₂ (by linarith [(hak k).1]) (hak k).2 (hy₁ k) (hy₂ k)
      (finite_misiurewiczTail _) (hD k) hcM hcW hcV (fun e => hcy ⟨k, e.symm⟩) (hcZ _)
    obtain ⟨z₀, w₀, k₀, p, m₁, m₂, -, -, -, -, -, -, hw₁, hw₂, -, hne⟩ := hD k c hcM hcW (hcZ _)
    have hvw : v = w₀ := tendsto_nhds_unique hv (tendsto_extRay_of_dynRay hw₁)
    subst hvw
    have hψ := isInvBottcher_psiU hcM
    have hcK : c ∈ K c := by
      have := fc_mem_K_iff.2 (zero_mem_K hcM)
      simpa [fc] using this
    constructor
    · rintro (e | ⟨s, hs, e | e⟩)
      · exact hne e
      · exact hψ.extRay_not_mem (tipAngle (m + 2) (k + 1)) hs (by rw [← e]; exact hcK)
      · exact hψ.extRay_not_mem (1 - tipAngle (m + 2) (k + 1)) hs (by rw [← e]; exact hcK)
    · exact fun hi => hns (sideIn_iff_ptSide.2 ⟨v, hv, tendsto_extRay_of_dynRay hw₂, hi⟩)

/-- **Open connected neighbourhoods of the tip.** The point `-2` has arbitrarily small open neighbourhoods `U` such that
`U ∩ M` is connected. -/
theorem exists_open_connected_neg_two (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ (-2 : ℂ) ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball (-2) ε := by
  obtain ⟨x, hx, hsub, hT⟩ := exists_tipWakes
  obtain ⟨x', hx', h2, hs⟩ := exists_tipWakes_shrink
  obtain ⟨n, hn, hball⟩ := hs ε hε
  have e : x' n = x n := tendsto_nhds_unique (hx' n hn).land₁ (hx n hn).land₁
  have h2n := h2 n hn
  rw [e] at hball h2n
  have hM := MLC.Research.neg_two_mem_mandelbrot
  have hU : wake (thetaN n) (1 - thetaN n) (x n) ∩ ball (-2) ε ∩ MandelbrotSet =
      MandelbrotSet ∩ wake (thetaN n) (1 - thetaN n) (x n) :=
    Subset.antisymm (fun c hc => ⟨hc.2, hc.1.1⟩) fun c hc => ⟨⟨hc.2, hball ⟨hc.1, subset_closure hc.2⟩⟩, hc.1⟩
  refine ⟨wake (thetaN n) (1 - thetaN n) (x n) ∩ ball (-2) ε,
    (isOpen_wake (hx n hn).land₁ (hx n hn).land₂).inter isOpen_ball, ⟨h2n, mem_ball_self hε⟩, ?_, inter_subset_right⟩
  rw [hU]
  exact ⟨⟨-2, hM, h2n⟩, isPreconnected_mandelbrot_inter_tipWake hx hsub hT hn⟩

/-- **Lemma T at the tip `c = -2`**: every return budget has a realization in the parameter plane at `-2`. -/
theorem nonempty_parameterRealization_neg_two (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (-2) b) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis exists_open_connected_neg_two b

end

end MLC.Quadratic

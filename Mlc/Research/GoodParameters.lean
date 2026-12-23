import Mlc.Research.OpenBasis

/-!
# Lemma T at a parameter with several rays

A parameter `c ∈ M` is **good** (`GoodParam`) if finitely many repelling periodic points of `f_c` are marked by rays, each has cells in every
neighbourhood whose pairs fall on marked points, and the critical value falls on a marked point. This is a condition on the single map
`f_c`; there is no condition on the number of rays that land at the critical value.

* `exists_boundary_param`: near a good `c₁`, for every large level `N` and every pair `d` of the cell, the parameter rays with the angles of the
  pull-back of `d` land together at a parameter `y`, which is good.
* **`GoodParam.exists_nhd`** (shrinking): `M` without the wakes of these pairs, for finitely many levels, is a connected neighbourhood of `c₁` in
  `M` inside any given disc. A parameter that stays outside all the wakes near `c₁` has its critical value in the region of the pull-back of
  every level, so it solves the equation `f_c^{k+p}(c) = f_c^k(c)`, and it is `c₁`.
* **`GoodParam.nonempty_parameterRealization`**: Lemma T holds at every good parameter, by `exists_open_connected_of_class`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₁ : ℂ}

/-- **A good parameter.** -/
def GoodParam (c : ℂ) : Prop := ∃ (p n : ℕ) (η : ℕ → ℝ), Marked c p n η ∧ (∀ i < n, TrivialFibre c p n η i) ∧
  ∃ k i₀, i₀ < n ∧ (fc c)^[k] c = lp c (η i₀)

/-! ## Continuation of a preperiodic point -/

/-- The preperiodic point `v` of `f_{c₁}` continues to all `c` near `c₁`, inside `M` or not. -/
theorem continue_point {p n i m : ℕ} {η : ℕ → ℝ} (H : Marked c₁ p n η) (hi : i < n) {v : ℂ} (hv : (fc c₁)^[m] v = lp c₁ (η i))
    (hd : deriv ((fc c₁)^[m]) v ≠ 0) : ∃ δ > 0, ∃ τ > 0, ∃ V : ℂ → ℂ, ContinuousOn V (ball c₁ δ) ∧ V c₁ = v ∧ ∀ c, ‖c - c₁‖ < δ →
      (fc c)^[p] ((fc c)^[m] (V c)) = (fc c)^[m] (V c) ∧ 1 < ‖deriv ((fc c)^[p]) ((fc c)^[m] (V c))‖ ∧
      ∀ x, ‖x - v‖ < τ → (fc c)^[p] ((fc c)^[m] x) = (fc c)^[m] x → x = V c := by
  obtain ⟨g, h, μ, r, s, ρ, δ, B⟩ := exists_branches (k := m) (w₁ := v) H hi hv hd
  set ζ := lp c₁ (η i) with hζ
  have hfix : ∀ c, ∃ z, ‖c - c₁‖ < δ → ‖z - ζ‖ ≤ r ∧ g c z = z := fun c => by
    by_cases hc : ‖c - c₁‖ < δ
    · obtain ⟨z, hz⟩ := (B.D c hc).exists_fixed
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose Z hZ using hfix
  have hZf : ∀ c, ‖c - c₁‖ < δ → (fc c)^[p] (Z c) = Z c := fun c hc => by
    have := ((B.D c hc).inv _ (hZ c hc).1).2
    rwa [(hZ c hc).2] at this
  have huniq : ∀ c, ‖c - c₁‖ < δ → ∀ x, ‖x - ζ‖ ≤ r → (fc c)^[p] x = x → x = Z c := by
    intro c hc x hx hfx
    have h1 := (B.D c hc).exp x (Z c) hx (hZ c hc).1
    rw [hfx, hZf c hc] at h1
    have hμ := (B.D c hc).hμ
    have : ‖x - Z c‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - Z c)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hZc : ContinuousOn Z (ball c₁ δ) := by
    intro c hc
    have hc' := mem_ball_iff_norm.1 hc
    have D := B.D c hc'
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hμ := D.hμ
    obtain ⟨κ, hκ, Hκ⟩ := iterate_uniform_near p c ζ r (show 0 < (μ - 1) * ε by nlinarith)
    refine ⟨κ, hκ, fun c' hc'' hd => ?_⟩
    have hc3 := mem_ball_iff_norm.1 hc''
    have h1 := Hκ c' (by rwa [← dist_eq_norm]) (Z c') (hZ c' hc3).1
    have h2 := D.exp (Z c') (Z c) (hZ c' hc3).1 (hZ c hc').1
    rw [hZf c' hc3] at h1
    rw [hZf c hc'] at h2
    rw [dist_eq_norm]
    have h3 : ‖(fc c)^[p] (Z c') - Z c‖ ≤ ‖Z c' - (fc c)^[p] (Z c')‖ + ‖Z c' - Z c‖ := by
      rw [norm_sub_rev (Z c')]
      calc _ = ‖((fc c)^[p] (Z c') - Z c') + (Z c' - Z c)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    by_contra hcon
    push Not at hcon
    nlinarith
  have hc₁ : ‖c₁ - c₁‖ < δ := by simpa using B.hδ
  have hZ1 : Z c₁ = ζ := (huniq c₁ hc₁ ζ (by simpa using (B.D c₁ hc₁).hr.le) (H.fix hi)).symm
  set V : ℂ → ℂ := fun c => h c (Z c) with hV
  have hVc : ContinuousOn V (ball c₁ δ) := B.hcont.comp (f := fun c => (c, Z c)) (continuousOn_id.prodMk hZc) fun c hc =>
    ⟨hc, mem_closedBall_iff_norm.2 (hZ c (mem_ball_iff_norm.1 hc)).1⟩
  have hVf : ∀ c, ‖c - c₁‖ < δ → (fc c)^[m] (V c) = Z c := fun c hc => (B.hinv c hc _ (hZ c hc).1).2
  obtain ⟨μ', hμ', hinj⟩ := B.hinj
  have hV1 : V c₁ = v := iterate_local_inverse_unique hμ' (hinj c₁ hc₁) (B.hinv c₁ hc₁ _ (hZ c₁ hc₁).1).1.le (by simpa using B.hρ.le)
    (by rw [hVf c₁ hc₁, hZ1, hv])
  -- a neighbourhood of `(c₁, v)` that is mapped near `ζ`
  have hj : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₁, v), ‖(fc q.1)^[m] q.2 - ζ‖ < r := by
    have := ((continuous_iterate_joint m).sub continuous_const).norm.continuousAt (x := (c₁, v)) (f := fun q => ‖(fc q.1)^[m] q.2 - ζ‖)
    exact this.eventually (gt_mem_nhds (by simpa [hv] using (B.D c₁ hc₁).hr))
  obtain ⟨τ, hτ, Hτ⟩ := Metric.eventually_nhds_iff.1 hj
  have hrep : ∀ᶠ c in 𝓝 c₁, 1 < ‖deriv ((fc c)^[p]) (Z c)‖ := by
    have h1 : ContinuousAt (fun c => (c, Z c)) c₁ := continuousAt_id.prodMk (hZc.continuousAt (ball_mem_nhds _ B.hδ))
    have h2 := eventually_rep (H.rep i hi)
    rw [← hζ, ← hZ1] at h2
    exact h1.eventually h2
  obtain ⟨δ', hδ', Hδ'⟩ := Metric.eventually_nhds_iff.1 hrep
  refine ⟨min δ (min δ' τ), lt_min B.hδ (lt_min hδ' hτ), min τ ρ, lt_min hτ B.hρ, V, hVc.mono (ball_subset_ball (min_le_left _ _)), hV1,
    fun c hc => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hc
  obtain ⟨g1, g2, g3⟩ := hc
  rw [hVf c g1]
  refine ⟨hZf c g1, Hδ' (by rwa [dist_eq_norm]), fun x hx hfx => ?_⟩
  rw [lt_min_iff] at hx
  have h1 : ‖(fc c)^[m] x - ζ‖ < r := Hτ (y := (c, x)) (by rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt g3 hx.1)
  exact iterate_local_inverse_unique hμ' (hinj c g1) hx.2.le (B.hinv c g1 _ (hZ c g1).1).1.le
    (by rw [huniq c g1 _ h1.le hfx, (B.hinv c g1 _ (hZ c g1).1).2])

/-- A parameter whose critical value falls on a periodic point is in `M`. -/
lemma mem_mandelbrot_of_falls {k p : ℕ} (hp : 1 ≤ p) (h : (fc c)^[p] ((fc c)^[k] c) = (fc c)^[k] c) : c ∈ MandelbrotSet := by
  have h1 : green_function c ((fc c)^[k] c) = 0 := by
    have h2 := green_iterate c p ((fc c)^[k] c)
    rw [h] at h2
    have h3 : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
    have h4 := green_function_nonneg c ((fc c)^[k] c)
    nlinarith
  rw [green_iterate] at h1
  have h5 : green_function c c = 0 := (mul_eq_zero.1 h1).resolve_left (by positivity)
  have h6 : fc c 0 ∈ K c := by rw [fc_zero_eq]; exact (green_function_eq_zero_iff_mem_K c c).1 h5
  have h7 : (0 : ℂ) ∈ K c := fc_mem_K_iff.1 h6
  exact h7

/-! ## The angles of the pull-backs -/

lemma pull_angle {θ φ x : ℝ} {M m : ℕ} (h : ∃ i : ℤ, (2 : ℝ) ^ M * θ = φ + i) :
    ∃ i : ℤ, (2 : ℝ) ^ (M + m) * (θ + (x - φ) / 2 ^ M) = 2 ^ m * x + i := by
  obtain ⟨i, hi⟩ := h
  have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
  refine ⟨2 ^ m * i, ?_⟩
  rw [pow_add, mul_comm ((2 : ℝ) ^ M), mul_assoc, mul_add ((2 : ℝ) ^ M), hi, mul_div_cancel₀ _ h2]
  push_cast; ring

lemma shift_angle {θ φ : ℝ} {k p : ℕ} (hφ : ∃ m : ℤ, (2 : ℝ) ^ p * φ = φ + m) (h : ∃ i : ℤ, (2 : ℝ) ^ k * θ = φ + i) (N : ℕ) :
    ∃ i : ℤ, (2 : ℝ) ^ (k + p * N) * θ = φ + i := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨m, hm⟩ := per_iterate hφ N
  exact ⟨m + 2 ^ (p * N) * i, by rw [add_comm k, pow_add, mul_assoc, hi, mul_add, hm]; push_cast; ring⟩

lemma per_of_shift {x y : ℝ} {p : ℕ} (hx : ∃ m : ℤ, (2 : ℝ) ^ p * x = x + m) (h : ∃ i : ℤ, y = x + i) : ∃ m : ℤ, (2 : ℝ) ^ p * y = y + m := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨i, rfl⟩ := h
  exact ⟨m + (2 ^ p - 1) * i, by rw [mul_add, hm]; push_cast; ring⟩

/-! ## The boundary parameters -/

section Boundary

variable {p n k i₀ : ℕ} {η : ℕ → ℝ} {g h : ℂ → ℂ → ℂ} {μ r s ρ δ : ℝ} {S : Finset PairData} {lo' hi' : PairData → ℝ}

/-- If `c` is the landing point of its own pull-back of the pair `d`, the parameter rays with these angles land at `c`. -/
theorem paraRays_of_family (B : Branches c₁ p k (lp c₁ (η i₀)) c₁ (η i₀) g h μ r s ρ δ)
    (hang : ∀ d ∈ S, (∃ i : ℤ, (2 : ℝ) ^ k * lo' d = d.lo + i) ∧ ∃ i : ℤ, (2 : ℝ) ^ k * hi' d = d.hi + i) (hc : ‖c - c₁‖ < δ)
    (hSc : cellRegion c S ⊆ ball (lp c₁ (η i₀)) r) (Fc : FamilyAt c p n k i₀ η S lo' hi' g h) {N : ℕ} {d : PairData} (hd : d ∈ S)
    (hG : Branches.G g h N c (lp c d.A) = c) :
    Tendsto (paraRay (pullA lo' (k + p * N) d)) (𝓝[>] 1) (𝓝 c) ∧ Tendsto (paraRay (pullB hi' (k + p * N) d)) (𝓝[>] 1) (𝓝 c) ∧
      (fc c)^[k + p * N + d.m] c = lp c (η d.i) := by
  have H := Fc.marked
  have C := Fc.cell
  obtain ⟨f1, f2, f3⟩ := C.falls d hd
  have gd := C.good d hd
  obtain ⟨l₁, l₂⟩ := Fc.land N d hd
  rw [hG] at l₁ l₂
  have hv := (mem_ball_iff_norm.1 (hSc (C.landing_mem H.mem hd))).le
  have e₁ : (fc c)^[k + p * N] c = lp c d.A := by have := B.section_G hc N hv; rwa [hG] at this
  have e₂ : (fc c)^[k + p * N + d.m] c = lp c (η d.i) := by rw [add_comm, Function.iterate_add_apply, e₁]; exact f2
  have hd0 : deriv ((fc c)^[k + p * N + d.m]) c ≠ 0 := fun h0 => by
    obtain ⟨j, -, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c c _).1 h0
    exact iterate_ne_zero_of_repelling H.hp (H.fix f1) e₂ (H.rep _ f1) j h0
  have hrep : 1 < ‖deriv ((fc c)^[p]) ((fc c)^[k + p * N + d.m] c)‖ := by rw [e₂]; exact H.rep _ f1
  obtain ⟨m₁, h₁⟩ := per_of_shift gd.per_A (pull_angle (m := d.m) (x := d.A) (shift_angle gd.per_lo (hang d hd).1 N))
  obtain ⟨m₂, h₂⟩ := per_of_shift gd.per_B (pull_angle (m := d.m) (x := d.B) (shift_angle gd.per_hi (hang d hd).2 N))
  exact ⟨paraRay_lands_of_dynRay_lands H.mem H.hp h₁ l₁ hrep hd0, paraRay_lands_of_dynRay_lands H.mem H.hp h₂ l₂ hrep hd0, e₂⟩

lemma tendsto_iterate_fc_diag (k : ℕ) (c₀ : ℂ) : Tendsto (fun c : ℂ => (fc c)^[k] c) (𝓝 c₀) (𝓝 ((fc c₀)^[k] c₀)) := by
  have : (fun c : ℂ => (fc c)^[k] c) = fun c => (critPoly k).eval c := by funext c; rw [eval_critPoly]
  rw [this, ← eval_critPoly]
  exact (Polynomial.continuous _).continuousAt

/-- **The boundary parameters exist** near `c₁`, at every large level. -/
theorem exists_boundary_param (H : Marked c₁ p n η) (hi₀ : i₀ < n) (hk : (fc c₁)^[k] c₁ = lp c₁ (η i₀))
    (B : Branches c₁ p k (lp c₁ (η i₀)) c₁ (η i₀) g h μ r s ρ δ) (C : Cell c₁ p n (fun i => lp c₁ (η i)) (lp c₁ (η i₀)) S)
    (hS : cellRegion c₁ S ⊆ ball (lp c₁ (η i₀)) r)
    (hev : ∀ᶠ c in 𝓝 c₁, c ∈ MandelbrotSet → cellRegion c S ⊆ ball (lp c₁ (η i₀)) r ∧ FamilyAt c p n k i₀ η S lo' hi' g h)
    {d : PairData} (hd : d ∈ S) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ N in atTop, ∃ y ∈ MandelbrotSet, ‖y - c₁‖ < R ∧ y ≠ c₁ ∧ Branches.G g h N y (lp y d.A) = y := by
  have hc₁ := H.mem
  obtain ⟨f1, f2, f3⟩ := C.falls d hd
  have gd := C.good d hd
  set ζ := lp c₁ (η i₀) with hζ
  set v := lp c₁ d.A with hv
  obtain ⟨δ₁, hδ₁, τ, hτ, V, hVc, hV1, hV⟩ := continue_point H f1 (v := v) f2 f3
  have D₁ := B.D c₁ (by simpa using B.hδ)
  have hvr : ‖v - ζ‖ < r := mem_ball_iff_norm.1 (hS (C.landing_mem hc₁ hd))
  -- `lp c A` is the continued point
  have hL : Lands c₁ (2 ^ d.m * d.A) (lp c₁ (η d.i)) := by
    have := (C.pair d hd).1.iterate hc₁ d.m
    rwa [show (fc c₁)^[d.m] (lp c₁ d.A) = lp c₁ (η d.i) from f2] at this
  have hlp : ∀ᶠ c in 𝓝 c₁, c ∈ MandelbrotSet → ‖lp c d.A - v‖ < τ :=
    lp_eventually hc₁ H.hp gd.per_A hL (H.rep _ f1) (P := fun q => ‖q.2 - v‖ < τ)
      ((continuous_snd.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds (by simpa using hτ)))
  have hVv : ∀ᶠ c in 𝓝 c₁, ‖V c - ζ‖ < r := by
    have h1 := (hVc.continuousAt (ball_mem_nhds _ hδ₁)).sub (continuousAt_const (y := ζ))
    exact h1.norm.eventually (gt_mem_nhds (by simpa [hV1] using hvr))
  have hu : ∀ᶠ c in 𝓝 c₁, ‖(fc c)^[k] c - ζ‖ < r := by
    have h1 := ((tendsto_iterate_fc_diag k c₁).sub_const ζ).norm
    exact h1.eventually (gt_mem_nhds (by rw [hk, sub_self, norm_zero]; exact D₁.hr))
  set P : ℂ → ℂ := fun c => (fc c)^[k + p] c - (fc c)^[k] c with hP
  have hPa : P c₁ = 0 := by
    simp only [hP]; rw [add_comm k p, Function.iterate_add_apply, hk]; exact sub_eq_zero.2 (H.fix hi₀)
  have hiso : ∀ᶠ c in 𝓝 c₁, c ≠ c₁ → P c ≠ 0 := by
    have hfin : ({c | P c = 0} \ {c₁}).Finite := (finite_misiurewicz k H.hp).subset fun c hc => sub_eq_zero.1 hc.1
    filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with c hc hne h0
    exact hc ⟨h0, hne⟩
  obtain ⟨R₀, hR₀, HR⟩ := Metric.eventually_nhds_iff.1 (hev.and (hlp.and (hVv.and (hu.and hiso))))
  set R' : ℝ := min (min (min δ δ₁) (min R₀ R)) ρ / 2 with hR'
  have hm0 : 0 < min (min (min δ δ₁) (min R₀ R)) ρ :=
    lt_min (lt_min (lt_min B.hδ hδ₁) (lt_min hR₀ hR)) B.hρ
  have hR'0 : 0 < R' := by positivity
  have hR'lt : R' < min (min (min δ δ₁) (min R₀ R)) ρ := by linarith
  simp only [lt_min_iff] at hR'lt
  obtain ⟨⟨⟨r1, r2⟩, r3, r4⟩, r5⟩ := hR'lt
  have hBR : ∀ c ∈ closedBall c₁ R', ‖c - c₁‖ ≤ R' := fun c hc => mem_closedBall_iff_norm.1 hc
  have hnear : ∀ c ∈ closedBall c₁ R', _ := fun c hc => HR (show dist c c₁ < R₀ from (mem_closedBall.1 hc).trans_lt r3)
  have hPS : ∀ c ∈ sphere c₁ R', P c ≠ 0 := fun c hc => (hnear c (sphere_subset_closedBall hc)).2.2.2.2 (by
    rintro rfl; rw [mem_sphere, dist_self] at hc; linarith)
  have hPan : AnalyticOnNhd ℂ P (closedBall c₁ R') := analyticOnNhd_crit_diff k p _
  obtain ⟨κ, hκ, Hκ⟩ := exists_pos_lower_bound (isCompact_sphere c₁ R') (NormedSpace.sphere_nonempty.2 hR'0.le)
    (hPan.continuousOn.mono sphere_subset_closedBall).norm fun c hc => norm_pos_iff.2 (hPS c hc)
  have hμ := D₁.hμ
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (2 * r / κ) hμ
  filter_upwards [eventually_ge_atTop (N₀ + 1)] with N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  -- the point of the orbit
  have hDc : ∀ c ∈ closedBall c₁ R', PerExt c p ζ μ r s (g c) (η i₀) := fun c hc => B.D c ((hBR c hc).trans_lt r1)
  have hVr : ∀ c ∈ closedBall c₁ R', ‖V c - ζ‖ ≤ r := fun c hc => (hnear c hc).2.2.1.le
  have hE : ∀ j : ℕ, ContinuousOn (fun c => (g c)^[j] (V c)) (closedBall c₁ R') := by
    intro j
    induction j with
    | zero => exact hVc.mono fun c hc => mem_ball_iff_norm.2 ((hBR c hc).trans_lt r2)
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      exact continuousOn_branch_param hDc ih fun c hc => (hDc c hc).iterate_mem j (hVr c hc)
  obtain ⟨y, hyB, hy⟩ := exists_eq_of_perturbation (ε := fun c => (g c)^[M] (V c) - (g c)^[M + 1] (V c)) hR'0 hPan hPS hPa
    ((hE M).sub (hE (M + 1))) fun c hc => by
      have hc' := sphere_subset_closedBall hc
      have D := hDc c hc'
      refine lt_of_lt_of_le ?_ (Hκ c hc)
      have h1 := D.iterate_contract M (hVr c hc') (D.iterate_mem 1 (hVr c hc'))
      rw [← Function.iterate_add_apply] at h1
      have h2 : ‖V c - (g c)^[1] (V c)‖ ≤ 2 * r := by
        calc _ = ‖(V c - ζ) - ((g c)^[1] (V c) - ζ)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
          _ ≤ 2 * r := by linarith [hVr c hc', D.iterate_mem 1 (hVr c hc')]
      rw [div_lt_iff₀ hκ] at hN₀
      have h3 : μ ^ N₀ ≤ μ ^ M := pow_le_pow_right₀ hμ.le (by omega)
      have hpos : 0 < μ ^ M := pow_pos (by linarith) M
      by_contra hcon
      push Not at hcon
      have h4 := mul_le_mul_of_nonneg_left hcon hpos.le
      nlinarith
  have hyR := hBR y hyB
  have hyδ := hyR.trans_lt r1
  have Dy := hDc y hyB
  obtain ⟨n1, n2, n3, n4, n5⟩ := hnear y hyB
  -- `f_y^k(y)` is the point of the orbit
  have hEr := Dy.iterate_mem (M + 1) (hVr y hyB)
  have hfE : (fc y)^[p] ((g y)^[M + 1] (V y)) = (g y)^[M] (V y) := by
    rw [Function.iterate_succ_apply']; exact (Dy.inv _ (Dy.iterate_mem M (hVr y hyB))).2
  have hyE : (fc y)^[k] y = (g y)^[M + 1] (V y) := by
    have h1 := Dy.exp _ _ n4.le hEr
    have h2 : (fc y)^[p] ((fc y)^[k] y) - (fc y)^[p] ((g y)^[M + 1] (V y)) = (fc y)^[k] y - (g y)^[M + 1] (V y) := by
      have h3 : (fc y)^[k + p] y - (fc y)^[k] y = (g y)^[M] (V y) - (g y)^[M + 1] (V y) := hy
      rw [hfE, ← Function.iterate_add_apply, add_comm p k]
      linear_combination h3
    rw [h2] at h1
    have h4 : ‖(fc y)^[k] y - (g y)^[M + 1] (V y)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg ((fc y)^[k] y - (g y)^[M + 1] (V y))]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hyV : (fc y)^[k + p * (M + 1)] y = V y := by
    rw [add_comm, Function.iterate_add_apply, hyE]; exact Branches.iterate_inv Dy _ (hVr y hyB)
  obtain ⟨g1, g2, g3⟩ := hV y (hyR.trans_lt r2)
  have hyM : y ∈ MandelbrotSet := by
    refine mem_mandelbrot_of_falls (k := d.m + (k + p * (M + 1))) H.hp ?_
    rw [Function.iterate_add_apply (fc y) d.m, hyV]; exact g1
  obtain ⟨n1, Fy⟩ := n1 hyM
  -- the landing point of the ray `A` is the continued point
  have hlpV : lp y d.A = V y := by
    refine g3 _ (n2 hyM) ?_
    rw [(Fy.cell.falls d hd).2.1]; exact Fy.marked.fix f1
  obtain ⟨μ', hμ', hinj⟩ := B.hinj
  refine ⟨y, hyM, hyR.trans_lt r4, ?_, ?_⟩
  · rintro rfl
    have h1 : (fc y)^[k + p * (M + 1)] y = ζ := by
      rw [add_comm, Function.iterate_add_apply, hk, Function.iterate_mul]; exact Function.iterate_fixed (H.fix hi₀) _
    exact C.ne d hd (hlpV.trans (hyV.symm.trans h1))
  · rw [hlpV]
    show h y ((g y)^[M + 1] (V y)) = y
    have hh := B.hinv y hyδ _ hEr
    exact iterate_local_inverse_unique hμ' (hinj y hyδ) hh.1.le (hyR.trans r5.le) (by rw [hh.2, hyE])

end Boundary

/-! ## Shrinking -/

/-- **A good parameter has arbitrarily small connected neighbourhoods in `M`** whose relative boundary points are good. -/
theorem GoodParam.exists_nhd (hg : GoodParam c₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ X ⊆ MandelbrotSet, c₁ ∈ X ∧ IsPreconnected X ∧ X ⊆ ball c₁ ε ∧ (∃ O, IsOpen O ∧ c₁ ∈ O ∧ O ∩ MandelbrotSet ⊆ X) ∧
      ∀ x ∈ X, x ∈ {c | GoodParam c} ∨ ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ MandelbrotSet ⊆ X := by
  classical
  obtain ⟨p, n, η, H, F, k, i₀, hi₀, hk⟩ := hg
  have hc₁ := H.mem
  have hd0 : deriv ((fc c₁)^[k]) c₁ ≠ 0 := fun h0 => by
    obtain ⟨j, -, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c₁ c₁ _).1 h0
    exact iterate_ne_zero_of_repelling H.hp (H.fix hi₀) hk (H.rep _ hi₀) j h0
  obtain ⟨g, h, μ, r, s, ρ, δ, B⟩ := exists_branches (k := k) (w₁ := c₁) H hi₀ hk hd0
  have D₁ := B.D c₁ (by simpa using B.hδ)
  have hμ := D₁.hμ
  obtain ⟨S, C, hS⟩ := F i₀ hi₀ r D₁.hr
  obtain ⟨lo', hi', hang, hord, hev⟩ := H.family hi₀ hk hd0 B C hS
  have hang' : ∀ d ∈ S, (∃ i : ℤ, (2 : ℝ) ^ k * lo' d = d.lo + i) ∧ ∃ i : ℤ, (2 : ℝ) ^ k * hi' d = d.hi + i := fun d hd =>
    ⟨(hang d hd).1, (hang d hd).2.1⟩
  -- the equation of `c₁`
  set P : ℂ → ℂ := fun c => (fc c)^[k + p] c - (fc c)^[k] c with hP
  have hPc : Continuous P := by
    have : P = fun c => (critPoly (k + p) - critPoly k).eval c := by
      funext c; rw [Polynomial.eval_sub, eval_critPoly, eval_critPoly]
    rw [this]; exact Polynomial.continuous _
  have hiso : ∀ᶠ c in 𝓝 c₁, c ≠ c₁ → P c ≠ 0 := by
    have hfin : ({c | P c = 0} \ {c₁}).Finite := (finite_misiurewicz k H.hp).subset fun c hc => sub_eq_zero.1 hc.1
    filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with c hc hne h0
    exact hc ⟨h0, hne⟩
  -- one neighbourhood for all the levels
  have hF : ∀ᶠ c in 𝓝 c₁, ∀ i ∈ Finset.range n, c ∈ MandelbrotSet → TrivialFibre c p n η i := by
    rw [Finset.eventually_all]
    exact fun i hi => (F i (Finset.mem_range.1 hi)).eventually H (Finset.mem_range.1 hi)
  obtain ⟨R₀, hR₀, HR⟩ := Metric.eventually_nhds_iff.1 (hev.and (hiso.and hF))
  set R : ℝ := min δ R₀ / 2 with hR
  have hR0 : 0 < R := by have := lt_min B.hδ hR₀; positivity
  have hRlt : R < min δ R₀ := by have := lt_min B.hδ hR₀; linarith
  rw [lt_min_iff] at hRlt
  have hBδ : ∀ {c}, ‖c - c₁‖ ≤ R → ‖c - c₁‖ < δ := fun h => h.trans_lt hRlt.1
  have hnear := fun c (hc : ‖c - c₁‖ ≤ R) => HR (y := c) (by rw [dist_eq_norm]; exact hc.trans_lt hRlt.2)
  -- the boundary parameters
  have hbd : ∀ᶠ N in atTop, ∀ d ∈ S, ∃ y ∈ MandelbrotSet, ‖y - c₁‖ < R ∧ y ≠ c₁ ∧ Branches.G g h N y (lp y d.A) = y := by
    rw [Finset.eventually_all]
    exact fun d hd => exists_boundary_param H hi₀ hk B C hS hev hd hR0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hbd
  choose! y hyM hyR hyne hyG using hN₀
  set a := fun (N : ℕ) (d : PairData) => pullA lo' (k + p * N) d with ha
  set b := fun (N : ℕ) (d : PairData) => pullB hi' (k + p * N) d with hb
  have hsec : ∀ N, ∀ d ∈ S, a N d < b N d ∧ b N d < a N d + 1 := fun N d hd => by
    obtain ⟨o1, o2, o3⟩ := hord N d hd
    exact ⟨o2, by simp only [ha, hb]; linarith [(hang d hd).2.2.2.1]⟩
  have hray : ∀ N ≥ N₀, ∀ d ∈ S, Tendsto (paraRay (a N d)) (𝓝[>] 1) (𝓝 (y N d)) ∧ Tendsto (paraRay (b N d)) (𝓝[>] 1) (𝓝 (y N d)) ∧
      (fc (y N d))^[k + p * N + d.m] (y N d) = lp (y N d) (η d.i) := fun N hN d hd => by
    obtain ⟨q1, q2⟩ := (hnear _ (hyR N hN d hd).le).1 (hyM N hN d hd)
    exact paraRays_of_family B hang' (hBδ (hyR N hN d hd).le) q1 q2 hd (hyG N hN d hd)
  -- a parameter in the region of its own pull-back almost solves the equation
  have hregion : ∀ c ∈ MandelbrotSet, ‖c - c₁‖ ≤ R → ∀ N, (∀ d ∈ S, ¬ PtSide (psiU c) (a (N + 1) d) (b (N + 1) d)
      (Branches.G g h (N + 1) c (lp c d.A)) c) → μ ^ N * ‖P c‖ ≤ 2 * r := by
    intro c hcM hcR N hns
    obtain ⟨q1, q2⟩ := (hnear c hcR).1 hcM
    have hcδ := hBδ hcR
    have D := B.D c hcδ
    have hcK : c ∈ K c := by
      have := fc_mem_K_iff.2 (zero_mem_K hcM)
      rwa [fc_zero_eq] at this
    obtain ⟨u, hu, hGu⟩ := q2.region (N + 1) (mem_regionK.2 ⟨hcK, hns⟩)
    have hur := (mem_ball_iff_norm.1 (q1 hu)).le
    have e1 : (fc c)^[k] c = (g c)^[N + 1] u := by
      have := B.iterate_G hcδ (N + 1) hur; rwa [hGu] at this
    have e2 : (fc c)^[k + p] c = (g c)^[N] u := by
      rw [add_comm, Function.iterate_add_apply, e1, Function.iterate_succ_apply']
      exact (D.inv _ (D.iterate_mem N hur)).2
    have h1 := D.iterate_contract N hur (D.iterate_mem 1 hur)
    rw [← Function.iterate_add_apply] at h1
    simp only [hP]
    rw [e1, e2]
    refine h1.trans ?_
    calc _ = ‖(u - lp c₁ (η i₀)) - ((g c)^[1] u - lp c₁ (η i₀))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith [D.iterate_mem 1 hur]
  -- a good parameter `c ≠ c₁` is inside some pair
  have hinside : ∀ c ∈ MandelbrotSet, ‖c - c₁‖ ≤ R → c ≠ c₁ → ∀ N₁, ∃ N ≥ N₁, ∃ d ∈ S,
      PtSide (psiU c) (a N d) (b N d) (Branches.G g h N c (lp c d.A)) c := by
    intro c hcM hcR hne N₁
    by_contra hcon
    push Not at hcon
    have hP0 : 0 < ‖P c‖ := norm_pos_iff.2 ((hnear c hcR).2.1 hne)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * r / ‖P c‖) hμ
    rw [div_lt_iff₀ hP0] at hN
    have h1 := hregion c hcM hcR (N + N₁) fun d hd => hcon _ (by omega) d hd
    have h2 : μ ^ N ≤ μ ^ (N + N₁) := pow_le_pow_right₀ hμ.le (by omega)
    nlinarith
  -- the removed wakes
  set L := fun (q : ℕ × PairData) => wake (a q.1 q.2) (b q.1 q.2) (y q.1 q.2) with hL
  have hLo : ∀ q : ℕ × PairData, N₀ ≤ q.1 → q.2 ∈ S → IsOpen (L q) := fun q h1 h2 =>
    isOpen_wake (hray _ h1 _ h2).1 (hray _ h1 _ h2).2.1
  -- `c₁` is outside all the wakes
  have hc₁L : ∀ q : ℕ × PairData, N₀ ≤ q.1 → q.2 ∈ S → c₁ ∉ L q := by
    rintro ⟨N, d⟩ h1 h2
    obtain ⟨o1, o2, o3⟩ := hord N d h2
    obtain ⟨⟨i, hi⟩, -, o4, o5, o6, -⟩ := hang d h2
    obtain ⟨m, hm⟩ := per_of_shift (C.good d h2).per_lo ⟨i, hi⟩
    have hp1 : Tendsto (paraRay (lo' d)) (𝓝[>] 1) (𝓝 c₁) :=
      paraRay_lands_of_dynRay_lands hc₁ H.hp hm o6 (by rw [hk]; exact H.rep _ hi₀) hd0
    have hp2 : Tendsto (paraRay (lo' d + 1)) (𝓝[>] 1) (𝓝 c₁) := by
      refine hp1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := paraRay_add_int (lo' d) 1 (show (1 : ℝ) < t from ht)
      push_cast at this; exact this.symm
    exact not_mem_wake_of_tendsto_opposite (hray N h1 d h2).1 (hray N h1 d h2).2.1 (hsec N d h2).1 (hsec N d h2).2
      ⟨by simp only [hb]; linarith, by simp only [ha]; linarith⟩ hp2
  set T : ℕ → Finset (ℕ × PairData) := fun j => Finset.Icc N₀ (N₀ + j) ×ˢ S with hT
  have hTm : ∀ {j q}, q ∈ T j → N₀ ≤ q.1 ∧ q.2 ∈ S := fun {j q} hq => by
    rw [hT, Finset.mem_product, Finset.mem_Icc] at hq; exact ⟨hq.1.1, hq.2⟩
  set X : ℕ → Set ℂ := fun j => MandelbrotSet \ ⋃ q ∈ T j, L q with hX
  have hXmem : ∀ {j x}, x ∈ X j ↔ x ∈ MandelbrotSet ∧ ∀ q ∈ T j, x ∉ L q := fun {j x} => by
    simp only [hX, Set.mem_sdiff, mem_iUnion, not_exists]
  have hXc : ∀ j, IsCompact (X j) := fun j => isCompact_mandelbrot.diff
    (isOpen_biUnion fun q hq => hLo q (hTm hq).1 (hTm hq).2)
  have hXconn : ∀ j, IsPreconnected (X j) := fun j =>
    isPreconnected_mandelbrot_diff_wakes (T j) (a := fun q => a q.1 q.2) (b := fun q => b q.1 q.2) (y := fun q => y q.1 q.2)
      (fun q hq => (hray _ (hTm hq).1 _ (hTm hq).2).1) (fun q hq => (hray _ (hTm hq).1 _ (hTm hq).2).2.1) hc₁
      fun q hq => hc₁L q (hTm hq).1 (hTm hq).2
  have hanti : Antitone X := fun i j hij x hx => by
    rw [hXmem] at hx ⊢
    refine ⟨hx.1, fun q hq => hx.2 q ?_⟩
    rw [hT, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩
  have hc₁X : ∀ j, c₁ ∈ X j := fun j => hXmem.2 ⟨hc₁, fun q hq => hc₁L q (hTm hq).1 (hTm hq).2⟩
  -- the intersection
  set I := ⋂ j, X j with hI
  have hIconn : IsPreconnected I := isPreconnected_iInter_antitone hanti hXc hXconn
  have hImem : ∀ {x}, x ∈ I → x ∈ MandelbrotSet ∧ ∀ N ≥ N₀, ∀ d ∈ S, x ∉ L (N, d) := fun {x} hx => by
    rw [hI, mem_iInter] at hx
    refine ⟨(hXmem.1 (hx 0)).1, fun N hN d hd => (hXmem.1 (hx (N - N₀))).2 (N, d) ?_⟩
    rw [hT, Finset.mem_product, Finset.mem_Icc]; exact ⟨⟨hN, by show N ≤ _; omega⟩, hd⟩
  -- the boundary parameters are not in the intersection
  have hyI : ∀ N ≥ N₀, ∀ d ∈ S, y N d ∉ I := by
    intro N hN d hd hy
    have hyM' := hyM N hN d hd
    have hyR' := (hyR N hN d hd).le
    obtain ⟨q1, q2⟩ := (hnear _ hyR').1 hyM'
    obtain ⟨N', hN', d', hd', hs⟩ := hinside _ hyM' hyR' (hyne N hN d hd) N₀
    have hl := (q2.land N d hd).1
    rw [hyG N hN d hd] at hl
    have hl' := q2.land N' d' hd'
    obtain ⟨m, hm1, hm2⟩ := PtSide.angle hyM' (hsec N' d' hd').1 (hsec N' d' hd').2 hl'.1 hl'.2 hs hl
    have hp1 : Tendsto (paraRay (a N d + m)) (𝓝[>] 1) (𝓝 (y N d)) := by
      refine (hray N hN d hd).1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (paraRay_add_int _ m (show (1 : ℝ) < t from ht)).symm
    refine (hImem hy).2 N' hN' d' hd' (mem_wake_of_tendsto (hray N' hN' d' hd').1 (hray N' hN' d' hd').2.1 (hsec N' d' hd').1
      (hsec N' d' hd').2 ⟨hm1, hm2⟩ hp1 fun e => ?_)
    refine PtSide.not_mem hs (Or.inl ?_)
    rw [e]; exact (hyG N' hN' d' hd').symm
  -- the data of the pairs at the points of the intersection
  have hdata : ∀ c ∈ I, ‖c - c₁‖ ≤ R → ∀ N ≥ N₀, ∀ d ∈ S, SideData (a N d) (b N d) c := by
    intro c hcI hcR N hN d hd
    have hcM := (hImem hcI).1
    obtain ⟨q1, q2⟩ := (hnear c hcR).1 hcM
    have hcδ := hBδ hcR
    obtain ⟨f1, f2, f3⟩ := q2.cell.falls d hd
    have gd := C.good d hd
    obtain ⟨l₁, l₂⟩ := q2.land N d hd
    have hv := (mem_ball_iff_norm.1 (q1 (q2.cell.landing_mem hcM hd))).le
    obtain ⟨m₁, h₁⟩ := per_of_shift gd.per_A (pull_angle (m := d.m) (x := d.A) (shift_angle gd.per_lo (hang' d hd).1 N))
    obtain ⟨m₂, h₂⟩ := per_of_shift gd.per_B (pull_angle (m := d.m) (x := d.B) (shift_angle gd.per_hi (hang' d hd).2 N))
    have e₁ : (fc c)^[k + p * N + d.m] (Branches.G g h N c (lp c d.A)) = lp c (η d.i) := by
      rw [add_comm, Function.iterate_add_apply, B.section_G hcδ N hv]; exact f2
    have t₁ := l₁.iterate hcM (k + p * N + d.m)
    have t₂ := l₂.iterate hcM (k + p * N + d.m)
    rw [e₁] at t₁ t₂
    refine ⟨_, _, k + p * N + d.m, p, m₁, m₂, H.hp, h₁, h₂, t₁, t₂, q2.marked.rep _ f1, l₁, l₂, fun h0 => ?_, fun e => ?_⟩
    · obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
      rcases lt_or_ge j (k + p * N) with hjn | hjn
      · exact B.deriv_G hcδ N hv ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨j, hjn, h0⟩)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjn
        rw [add_comm, Function.iterate_add_apply, B.section_G hcδ N hv] at h0
        exact f3 ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨i, by omega, h0⟩)
    · have hp1 := (paraRays_of_family B hang' hcδ q1 q2 hd e.symm).1
      exact hyI N hN d hd (by rw [tendsto_nhds_unique (hray N hN d hd).1 hp1]; exact hcI)
  -- a level at which the parameters outside the pairs are close to `c₁`
  obtain ⟨κ, hκ, Hκ⟩ : ∃ κ > 0, ∀ c, R / 2 ≤ ‖c - c₁‖ → ‖c - c₁‖ ≤ R → κ ≤ ‖P c‖ := by
    set Q : Set ℂ := closedBall c₁ R \ ball c₁ (R / 2) with hQ
    have hQc : IsCompact Q := (isCompact_closedBall _ _).diff isOpen_ball
    rcases Q.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun c h1 h2 => ?_⟩
      have : c ∈ Q := ⟨mem_closedBall_iff_norm.2 h2, fun h => absurd (mem_ball_iff_norm.1 h) (not_lt.2 h1)⟩
      rw [he] at this; exact this.elim
    · obtain ⟨κ, hκ, H'⟩ := exists_pos_lower_bound hQc hne hPc.norm.continuousOn fun c hc => norm_pos_iff.2
        ((hnear c (mem_closedBall_iff_norm.1 hc.1)).2.1 (by rintro rfl; exact hc.2 (mem_ball_self (by linarith))))
      exact ⟨κ, hκ, fun c h1 h2 => H' c ⟨mem_closedBall_iff_norm.2 h2, fun h => absurd (mem_ball_iff_norm.1 h) (not_lt.2 h1)⟩⟩
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (2 * r / κ) hμ
  rw [div_lt_iff₀ hκ] at hN₂
  -- the opposite sides, by the connectedness of the intersection
  have hopp : ∀ N ≥ max N₀ N₂, ∀ c ∈ I, ‖c - c₁‖ ≤ R / 2 ∧
      ∀ d ∈ S, SideOn (a (N + 1) d) (b (N + 1) d) (b (N + 1) d) (a (N + 1) d + 1) c := by
    intro N hN
    have hN1 : N₀ ≤ N + 1 := by have := (le_max_left N₀ N₂).trans hN; omega
    set E : Set ℂ := {c | ‖c - c₁‖ ≤ R ∧ ∀ d ∈ S, SideOn (a (N + 1) d) (b (N + 1) d) (b (N + 1) d) (a (N + 1) d + 1) c} with hE
    have hEsmall : ∀ c ∈ I, c ∈ E → ‖c - c₁‖ < R / 2 := by
      intro c hcI hcE
      have hcM := (hImem hcI).1
      by_contra hcon
      push Not at hcon
      have h1 := hregion c hcM hcE.1 N fun d hd hs => by
        obtain ⟨q1, q2⟩ := (hnear c hcE.1).1 hcM
        obtain ⟨l₁, l₂⟩ := q2.land (N + 1) d hd
        exact sideOn_disjoint (hsec (N + 1) d hd).1 (hsec (N + 1) d hd).2
          (Or.inl ⟨hcM, sideIn_iff_ptSide.2 ⟨_, tendsto_extRay_of_dynRay l₁, tendsto_extRay_of_dynRay l₂, hs⟩⟩) (hcE.2 d hd)
      have h2 := Hκ c hcon hcE.1
      have h3 : μ ^ N₂ ≤ μ ^ N := pow_le_pow_right₀ hμ.le ((le_max_right _ _).trans hN)
      have h4 : 0 < μ ^ N₂ := pow_pos (by linarith) _
      nlinarith
    have hE₁ : c₁ ∈ E := by
      refine ⟨by simpa using hR0.le, fun d hd => ?_⟩
      have hcI : c₁ ∈ I := mem_iInter.2 hc₁X
      have hD := hdata c₁ hcI (by simpa using hR0.le) (N + 1) hN1 d hd
      refine (sideOn_cover_of_mem (hsec _ d hd).1 (hsec _ d hd).2 hc₁ hD).resolve_left fun hs => ?_
      obtain ⟨w, l₁, l₂, hs⟩ := sideIn_iff_ptSide.1 (hs.resolve_right fun h => h.1 hc₁).2
      obtain ⟨m, hm1, hm2⟩ := PtSide.angle hc₁ (hsec _ d hd).1 (hsec _ d hd).2 (tendsto_dynRay_of_extRay l₁)
        (tendsto_dynRay_of_extRay l₂) hs (hang d hd).2.2.2.2.1
      obtain ⟨o1, o2, o3⟩ := hord (N + 1) d hd
      have o5 := (hang d hd).2.2.2.1
      simp only [ha, hb] at hm1 hm2
      have q1 : ((0 : ℤ) : ℝ) < m := by push_cast; linarith
      have q2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 q1
      have := Int.cast_lt.1 q2
      omega
    -- `E` is relatively clopen in the intersection
    have hEo : ∀ c ∈ I, c ∈ E → ∀ᶠ x in 𝓝 c, x ∈ I → x ∈ E := by
      intro c hcI hcE
      have hcM := (hImem hcI).1
      have h1 : ∀ᶠ x in 𝓝 c, ‖x - c₁‖ < R / 2 :=
        (continuous_id.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds (hEsmall c hcI hcE))
      have h2 : ∀ᶠ x in 𝓝 c, ∀ d ∈ S, SideOn (a (N + 1) d) (b (N + 1) d) (b (N + 1) d) (a (N + 1) d + 1) x := by
        rw [Finset.eventually_all]
        exact fun d hd => sideOn_eventually_of_mem (hsec _ d hd).1 (hsec _ d hd).2 (Or.inr ⟨rfl, rfl⟩) hcM
          (hdata c hcI hcE.1 (N + 1) hN1 d hd) (hcE.2 d hd)
      filter_upwards [h1, h2] with x g1 g2 _
      exact ⟨by linarith, g2⟩
    have hEc : ∀ c ∈ I, c ∉ E → ∀ᶠ x in 𝓝 c, x ∈ I → x ∉ E := by
      intro c hcI hcE
      have hcM := (hImem hcI).1
      by_cases hcR : ‖c - c₁‖ ≤ R
      · have : ∃ d ∈ S, ¬ SideOn (a (N + 1) d) (b (N + 1) d) (b (N + 1) d) (a (N + 1) d + 1) c := by
          by_contra hcon
          push Not at hcon
          exact hcE ⟨hcR, hcon⟩
        obtain ⟨d, hd, hs⟩ := this
        have hD := hdata c hcI hcR (N + 1) hN1 d hd
        have hs' := (sideOn_cover_of_mem (hsec _ d hd).1 (hsec _ d hd).2 hcM hD).resolve_right hs
        filter_upwards [sideOn_eventually_of_mem (hsec _ d hd).1 (hsec _ d hd).2 (Or.inl ⟨rfl, rfl⟩) hcM hD hs'] with x hx _ hxE
        exact sideOn_disjoint (hsec _ d hd).1 (hsec _ d hd).2 hx (hxE.2 d hd)
      · push Not at hcR
        filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually (lt_mem_nhds hcR)] with x hx _ hxE
        exact absurd hxE.1 (not_le.2 hx)
    intro c hcI
    have hcE : c ∈ E := by
      by_contra hcE
      obtain ⟨z, hz, h1, h2⟩ := hIconn (interior {x | x ∈ I → x ∈ E}) (interior {x | x ∈ I → x ∉ E}) isOpen_interior isOpen_interior
        (fun z hz => by
          by_cases h : z ∈ E
          · exact Or.inl (mem_interior_iff_mem_nhds.2 (hEo z hz h))
          · exact Or.inr (mem_interior_iff_mem_nhds.2 (hEc z hz h)))
        ⟨c₁, mem_iInter.2 hc₁X, mem_interior_iff_mem_nhds.2 (hEo c₁ (mem_iInter.2 hc₁X) hE₁)⟩
        ⟨c, hcI, mem_interior_iff_mem_nhds.2 (hEc c hcI hcE)⟩
      exact interior_subset h2 hz (interior_subset h1 hz)
    exact ⟨(hEsmall c hcI hcE).le, hcE.2⟩
  have hsing : ∀ c ∈ I, c = c₁ := by
    intro c hcI
    by_contra hne
    have hcM := (hImem hcI).1
    have hcR : ‖c - c₁‖ ≤ R := by linarith [(hopp _ le_rfl c hcI).1]
    obtain ⟨N, hN, d, hd, hs⟩ := hinside c hcM hcR hne (max N₀ N₂ + 1)
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    obtain ⟨q1, q2⟩ := (hnear c hcR).1 hcM
    obtain ⟨l₁, l₂⟩ := q2.land (M + 1) d hd
    exact sideOn_disjoint (hsec _ d hd).1 (hsec _ d hd).2
      (Or.inl ⟨hcM, sideIn_iff_ptSide.2 ⟨_, tendsto_extRay_of_dynRay l₁, tendsto_extRay_of_dynRay l₂, hs⟩⟩)
      ((hopp M (by omega) c hcI).2 d hd)
  obtain ⟨j, hj⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le fun _ _ h => hanti h) hXc
    (isOpen_ball.mem_nhdsSet.2 fun x hx => by rw [hsing x hx]; exact mem_ball_self hε)
  -- the relative interior
  have hint : ∀ x ∈ X j, (∀ q ∈ T j, x ≠ y q.1 q.2) → ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ MandelbrotSet ⊆ X j := by
    intro x hx hxy
    have hx' := hXmem.1 hx
    refine ⟨⋂ q ∈ T j, (closure (L q))ᶜ, isOpen_biInter_finset fun q _ => isClosed_closure.isOpen_compl, ?_, ?_⟩
    · refine mem_iInter₂.2 fun q hq hcl => hxy q hq ?_
      exact frontier_wake_inter_mandelbrot (hray _ (hTm hq).1 _ (hTm hq).2).1 (hray _ (hTm hq).1 _ (hTm hq).2).2.1
        ⟨by rw [(hLo q (hTm hq).1 (hTm hq).2).frontier_eq]; exact ⟨hcl, hx'.2 q hq⟩, hx'.1⟩
    · rintro z ⟨h1, h2⟩
      exact hXmem.2 ⟨h2, fun q hq h => mem_iInter₂.1 h1 q hq (subset_closure h)⟩
  refine ⟨X j, fun x hx => (hXmem.1 hx).1, hc₁X j, hXconn j, hj,
    hint c₁ (hc₁X j) fun q hq e => hyne _ (hTm hq).1 _ (hTm hq).2 e.symm, fun x hx => ?_⟩
  by_cases hxy : ∀ q ∈ T j, x ≠ y q.1 q.2
  · exact Or.inr (hint x hx hxy)
  · push Not at hxy
    obtain ⟨⟨N, d⟩, hq, rfl⟩ := hxy
    obtain ⟨h1, h2⟩ := hTm hq
    have hyM' := hyM N h1 d h2
    have hyR' := (hyR N h1 d h2).le
    obtain ⟨q1, q2⟩ := (hnear _ hyR').1 hyM'
    exact Or.inl ⟨p, n, η, q2.marked, fun i hi => (hnear _ hyR').2.2 i (Finset.mem_range.2 hi) hyM', k + p * N + d.m, d.i,
      (q2.cell.falls d h2).1, (hray N h1 d h2).2.2⟩

/-- **Open connected neighbourhoods of a good parameter.** -/
theorem GoodParam.exists_open_connected (hg : GoodParam c₁) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ c₁ ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c₁ ε :=
  exists_open_connected_of_class (𝒞 := {c | GoodParam c}) (fun _ hy _ hε => GoodParam.exists_nhd hy hε) hg ε hε

/-- **Lemma T at a good parameter.** -/
theorem GoodParam.nonempty_parameterRealization (hg : GoodParam c₁) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₁ b) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis hg.exists_open_connected b

end

end MLC.Quadratic

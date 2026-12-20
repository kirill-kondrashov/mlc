import Mathlib
import Mlc.Foundations.FDynLandingContinuity
import Mlc.Foundations.FDynRootParabolic
import Mlc.Foundations.FDynWake

/-!
# Uniform tails of rays near a repelling landing point, and the critical value of a Misiurewicz parameter

Let `c₀ ∈ M` and let the periodic ray of angle `ϑ` (`2^p ϑ ≡ ϑ`) of `f_{c₀}` land at a repelling point
`z₀`. The arc contraction of `FDynLandingStable` controls the whole tail of the ray of `f_c` for every `c`
near `c₀`, inside `M` or not:

* `dynRay_tail_uniform`: for `c` near `c₀` and `e^{G_c(0)} < s ≤ s₁`, the point `γ_c(ϑ, s)` lies within
  `ε` of `z₀`.
* `dynRay_tail_uniform_preperiodic`: the same for a preperiodic angle `θ` with `2^k θ = ϑ`, near the
  landing point `w₀` of the ray `θ` of `f_{c₀}`. The tail of `γ_c(θ, ·)` is connected and is carried by
  `f_c^k` close to `z₀`; it cannot cross a small circle around `w₀` on which `f_{c₀}^k` stays away from
  `z₀`, so it stays inside.
* `landing_near_preperiodic`: the landing point of a preperiodic ray depends continuously on `c ∈ M`.
* `dynRay_lands_at_paraRay_landing`: **if the parameter ray `R_θ` lands at `c₀` and the periodic ray
  `2^k θ` of `f_{c₀}` lands at a repelling point, the dynamical ray of angle `θ` of `f_{c₀}` lands at the
  critical value `c₀`.** The parameter `c = R_θ(r)` is the point `γ_c(θ, r)` of its own dynamical ray
  (`dynRay_paraRay`), and the uniform tail carries this identity to the limit `r ↓ 1`.

This is the seed of the parameter–dynamical link of Douady–Hubbard at a Misiurewicz parameter (step 1 of the
plan for Lemma T at the tip `c = -2`).
-/

open Complex Filter Topology Set Metric Polynomial
open MLC.Foundations.Form

namespace MLC.Quadratic

noncomputable section

/-- **Uniform tail of a periodic ray near a repelling landing point.** If the ray of angle `ϑ`
(`2^p ϑ ≡ ϑ`) of `f_{c₀}`, `c₀ ∈ M`, lands at `z₀` with `|(f_{c₀}^p)'(z₀)| > 1`, then for every `c` near
`c₀` (in `M` or not) the whole tail `{γ_c(ϑ, s) : e^{G_c(0)} < s ≤ s₁}` lies within `ε` of `z₀`. -/
theorem dynRay_tail_uniform {c0 z0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {ϑ : ℝ} {p : ℕ} (hp : 1 ≤ p)
    {m : ℤ} (hm : (2 : ℝ) ^ p * ϑ = ϑ + m)
    (hland : Tendsto (fun s : ℝ => dynRay c0 ϑ s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ s1 > (1 : ℝ), ∀ c : ℂ, ‖c - c0‖ < δ → ∀ s : ℝ,
      Real.exp (green_function c 0) < s → s ≤ s1 → ‖dynRay c ϑ s - z0‖ < ε := by
  obtain ⟨μ, hμ, ρ0, hρ0, δ0, hδ0, hexp⟩ := iterate_expansion (c0 := c0) (z0 := z0) (p := p) hrep
  set ρ : ℝ := min ρ0 (ε / 2) with hρdef
  have hρ : 0 < ρ := lt_min hρ0 (by linarith)
  have hρρ0 : ρ ≤ ρ0 := min_le_left _ _
  have hρε : ρ ≤ ε / 2 := min_le_right _ _
  have hμ0 : 0 < μ := by linarith
  set σ : ℝ := ρ * (μ - 1) / (4 * μ) with hσ
  have hσ0 : 0 < σ := div_pos (mul_pos hρ (by linarith)) (by linarith)
  have hσρ : σ ≤ ρ / 4 := by
    rw [hσ, div_le_iff₀ (by linarith)]; nlinarith
  have h2σ : 2 * σ * (μ / (μ - 1)) = ρ / 2 := by
    have : μ - 1 ≠ 0 := by linarith
    rw [hσ]; field_simp; ring
  -- the base arc
  have hnear : ∀ᶠ s in 𝓝[>] (1 : ℝ), dist (dynRay c0 ϑ s) z0 < σ :=
    hland.eventually (Metric.ball_mem_nhds _ hσ0)
  obtain ⟨s1, hs1, hs1sub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hnear
  have hT : 1 < s1 := hs1
  set t : ℕ → ℝ := radii s1 p with ht
  have ht1 : ∀ i, 1 < t (i + 1) := fun i => one_lt_radii hT (i + 1)
  have htq : ∀ i, t (i + 1) ^ (2 ^ p) = t i := fun i => radii_pow hT i
  have htm : ∀ i, t (i + 1) ≤ t i := fun i => radii_succ_le hT i
  have ht0 : t 0 = s1 := radii_zero
  have hexp0 : Real.exp (green_function c0 0) = 1 := exp_green_zero_of_mem hc0
  have hbaseev : ∀ᶠ c in 𝓝 c0, ∀ s ∈ Icc (t 1) (t 0),
      Real.exp (green_function c 0) < s ∧ ‖dynRay c ϑ s - z0‖ < σ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun s hs => ?_)
    have hs1' : 1 < s := lt_of_lt_of_le (ht1 0) hs.1
    have hsd : Real.exp (green_function c0 0) < s := by rw [hexp0]; exact hs1'
    have hlt : dist (dynRay c0 ϑ s) z0 < σ := hs1sub ⟨hs1', by rw [← ht0]; exact hs.2⟩
    have hA : ∀ᶠ q : ℂ × ℝ in 𝓝 (c0, s), Real.exp (green_function q.1 0) < q.2 := by
      have : IsOpen {q : ℂ × ℝ | Real.exp (green_function q.1 0) < q.2} :=
        isOpen_lt (Real.continuous_exp.comp (continuous_green_zero.comp continuous_fst)) continuous_snd
      exact this.mem_nhds hsd
    have hB : ∀ᶠ q : ℂ × ℝ in 𝓝 (c0, s), ‖dynRay q.1 ϑ q.2 - z0‖ < σ := by
      have hc : ContinuousAt (fun q : ℂ × ℝ => dynRay q.1 ϑ q.2) (c0, s) := by
        have h := continuousAt_dynRay (ξ := ϑ) hsd
        exact ContinuousAt.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2)
          (f := fun q : ℂ × ℝ => (q.1, ϑ, q.2)) h
          (continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd))
      have := ContinuousAt.norm (f := fun q : ℂ × ℝ => dynRay q.1 ϑ q.2 - z0)
        (ContinuousAt.sub (g := fun _ : ℂ × ℝ => z0) hc continuousAt_const)
      exact this.eventually (Iio_mem_nhds (by simpa [dist_eq_norm] using hlt))
    filter_upwards [hA, hB] with q h1 h2 using ⟨h1, h2⟩
  obtain ⟨δ1, hδ1, hδ1P⟩ := Metric.eventually_nhds_iff.1 hbaseev
  refine ⟨min δ0 δ1, lt_min hδ0 hδ1, s1, hT, ?_⟩
  intro c hc s hsd hs
  have hcδ0 : ‖c - c0‖ < δ0 := lt_of_lt_of_le hc (min_le_left _ _)
  have hcδ1 : dist c c0 < δ1 := by
    rw [dist_eq_norm]; exact lt_of_lt_of_le hc (min_le_right _ _)
  have hbase := hδ1P hcδ1
  have hs1' : 1 < s := lt_of_le_of_lt (one_le_exp_green_zero c) hsd
  by_cases hst : t 1 ≤ s
  · have := (hbase s ⟨hst, by rw [ht0]; exact hs⟩).2
    linarith
  push Not at hst
  obtain ⟨j, -, hj1, hj⟩ := exists_radius_index (T := s1) (p := p) hT hp (J := 1) hs1' hst
  have hγc : ContinuousOn (fun r : ℝ => dynRay c ϑ r) (Ici s) := by
    have hcont : Continuous (fun r : ℝ => (c, ϑ, r)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hmap : MapsTo (fun r : ℝ => (c, ϑ, r)) (Ici s)
        {p : ℂ × ℝ × ℝ | Real.exp (green_function p.1 0) < p.2.2} := by
      intro r hr
      exact lt_of_lt_of_le hsd hr
    exact ContinuousOn.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2)
      (f := fun r : ℝ => (c, ϑ, r)) continuousOn_dynRay hcont.continuousOn hmap
  have hγF : ∀ r : ℝ, s ≤ r → (fc c)^[p] (dynRay c ϑ r) = dynRay c ϑ (r ^ (2 ^ p)) := fun r hr =>
    iterate_dynRay_periodic c hm (lt_of_lt_of_le hsd hr)
  have hF : ∀ x y : ℂ, ‖x - z0‖ ≤ ρ → ‖y - z0‖ ≤ ρ → μ * ‖x - y‖ ≤ ‖(fc c)^[p] x - (fc c)^[p] y‖ :=
    fun x y hx hy => hexp c hcδ0 x y (hx.trans hρρ0) (hy.trans hρρ0)
  have key := arc_induction (F := (fc c)^[p]) (z0 := z0) hμ hρ hσ hF (q := 2 ^ p) (by positivity)
    (t := t) ht1 htq htm (γ := fun r => dynRay c ϑ r) (sn := s) hs1'.le hγc hγF
    (fun r hr => (hbase r hr).2) (j := j) hj
  have k1 := key j le_rfl
  have hA : ‖dynRay c ϑ (t j) - z0‖ ≤ σ + ρ / 2 := by
    have h2 := geom_sum_le_aux hμ j
    have h3 : 2 * σ * ∑ l ∈ Finset.range j, (1 / μ) ^ l ≤ 2 * σ * (μ / (μ - 1)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [h2σ] at h3
    linarith [k1.1]
  have hB : ‖dynRay c ϑ s - dynRay c ϑ (t j)‖ ≤ 2 * σ * (1 / μ) ^ j :=
    k1.2 s ⟨max_le hj1.le le_rfl, hj⟩ (t j) ⟨max_le (htm j) hj, le_rfl⟩
  have hpow : (1 / μ) ^ j ≤ 1 :=
    pow_le_one₀ (by positivity) (by rw [div_le_one hμ0]; exact hμ.le)
  have hB' : ‖dynRay c ϑ s - dynRay c ϑ (t j)‖ ≤ 2 * σ := by
    calc _ ≤ 2 * σ * (1 / μ) ^ j := hB
      _ ≤ 2 * σ * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * σ := mul_one _
  calc ‖dynRay c ϑ s - z0‖
      = ‖(dynRay c ϑ s - dynRay c ϑ (t j)) + (dynRay c ϑ (t j) - z0)‖ := by ring_nf
    _ ≤ ‖dynRay c ϑ s - dynRay c ϑ (t j)‖ + ‖dynRay c ϑ (t j) - z0‖ := norm_add_le _ _
    _ < ε := by linarith

/-- The preimages of a point under `f_c^k` are finitely many. -/
lemma finite_iterate_preimage (c z : ℂ) (k : ℕ) : {w : ℂ | (fc c)^[k] w = z}.Finite := by
  set q : ℂ[X] := (parIter k).map (evalRingHom c) - C z with hqdef
  have hq : q ≠ 0 := by
    have hdeg : ((parIter k).map (evalRingHom c)).natDegree = 2 ^ k := by
      rw [(parIter_monic k).1.natDegree_map, (parIter_monic k).2]
    intro h0
    have h1 : (parIter k).map (evalRingHom c) = C z := sub_eq_zero.1 h0
    rw [h1, natDegree_C] at hdeg
    exact (pow_pos two_pos k).ne' hdeg.symm
  refine (Polynomial.finite_setOfPred_isRoot hq).subset ?_
  intro w hw
  simp only [mem_ofPred_eq] at hw
  show q.IsRoot w
  rw [IsRoot, hqdef, eval_sub, eval_map_parIter, eval_C, hw, sub_self]

/-- **Uniform tail of a preperiodic ray.** Let `c₀ ∈ M`, let the ray of angle `2^k θ`
(`2^p (2^k θ) ≡ 2^k θ`) of `f_{c₀}` land at a repelling point `z₀`, and let the ray of angle `θ` land at
`w₀`. Then for `c` near `c₀` the tail `{γ_c(θ, s) : e^{G_c(0)} < s ≤ s₁}` lies within `ε` of `w₀`. -/
theorem dynRay_tail_uniform_preperiodic {c0 z0 w0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {θ : ℝ} {k p : ℕ}
    (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m)
    (hland : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ) s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖)
    (hw : Tendsto (fun s : ℝ => dynRay c0 θ s) (𝓝[>] 1) (𝓝 w0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ s1 > (1 : ℝ), ∀ c : ℂ, ‖c - c0‖ < δ → ∀ s : ℝ,
      Real.exp (green_function c 0) < s → s ≤ s1 → ‖dynRay c θ s - w0‖ < ε := by
  -- a circle around `w₀` free of preimages of `z₀`
  have hD : ((fun w => ‖w - w0‖) '' {w : ℂ | (fc c0)^[k] w = z0}).Finite :=
    (finite_iterate_preimage c0 z0 k).image _
  obtain ⟨r, ⟨hr0, hrε⟩, hrD⟩ := ((Set.Ioo_infinite hε).sdiff hD).nonempty
  set S : Set ℂ := sphere w0 r with hSdef
  have hSc : IsCompact S := isCompact_sphere w0 r
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.2 hr0.le
  set g : ℂ × ℂ → ℝ := fun q => ‖(fc q.1)^[k] q.2 - z0‖ with hgdef
  have hgc : Continuous g := ((continuous_iterate_joint k).sub continuous_const).norm
  have hgS : ∀ w ∈ S, 0 < g (c0, w) := by
    intro w hwS
    refine norm_pos_iff.2 (fun h0 => hrD ⟨w, sub_eq_zero.1 h0, ?_⟩)
    simpa [hSdef, dist_eq_norm] using hwS
  obtain ⟨w1, hw1S, hw1min⟩ := hSc.exists_isMinOn hSne
    (hgc.comp (continuous_const.prodMk continuous_id)).continuousOn
  set τ : ℝ := g (c0, w1) / 2 with hτ
  have hτ0 : 0 < τ := by have := hgS w1 hw1S; rw [hτ]; linarith
  -- near `c₀`, `f_c^k` keeps the circle away from `z₀`
  have hSev : ∀ᶠ c in 𝓝 c0, ∀ w ∈ S, τ < g (c, w) := by
    refine hSc.eventually_forall_of_forall_eventually (fun w hwS => ?_)
    have hlt : τ < g (c0, w) := by
      have h1 : g (c0, w1) ≤ g (c0, w) := hw1min hwS
      have h2 := hgS w1 hw1S
      rw [hτ]; linarith
    exact hgc.continuousAt.eventually (Ioi_mem_nhds hlt)
  obtain ⟨δ2, hδ2, hδ2P⟩ := Metric.eventually_nhds_iff.1 hSev
  -- the periodic tail
  obtain ⟨δA, hδA, sA, hsA, hA⟩ := dynRay_tail_uniform hc0 hp hm hland hrep hτ0
  -- the base radius
  have hev1 : ∀ᶠ s in 𝓝[>] (1 : ℝ), s ^ (2 ^ k) < sA ∧ dist (dynRay c0 θ s) w0 < r / 2 := by
    have hpk : ∀ᶠ s in 𝓝[>] (1 : ℝ), s ^ (2 ^ k) < sA := by
      have : ContinuousAt (fun s : ℝ => s ^ (2 ^ k)) 1 := (continuous_pow _).continuousAt
      exact (this.eventually (Iio_mem_nhds (by simpa using hsA))).filter_mono nhdsWithin_le_nhds
    exact hpk.and (hw.eventually (Metric.ball_mem_nhds _ (by linarith)))
  obtain ⟨s1, hs1, hs1sub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hev1
  have hs1' : 1 < s1 := hs1
  have hs1P := hs1sub ⟨hs1', le_rfl⟩
  -- continuity at the base radius
  have hexp0 : Real.exp (green_function c0 0) = 1 := exp_green_zero_of_mem hc0
  have hbase : ∀ᶠ c in 𝓝 c0, Real.exp (green_function c 0) < s1 ∧ ‖dynRay c θ s1 - w0‖ < r := by
    have hsd : Real.exp (green_function c0 0) < s1 := by rw [hexp0]; exact hs1'
    have hA' : ∀ᶠ c in 𝓝 c0, Real.exp (green_function c 0) < s1 :=
      (Real.continuous_exp.comp (continuous_green_zero)).continuousAt.eventually (Iio_mem_nhds hsd)
    have hcont : ContinuousAt (fun c : ℂ => dynRay c θ s1) c0 := by
      have h := continuousAt_dynRay (ξ := θ) hsd
      exact ContinuousAt.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2)
        (f := fun c : ℂ => (c, θ, s1)) h
        (continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const))
    have hB' : ∀ᶠ c in 𝓝 c0, dist (dynRay c θ s1) (dynRay c0 θ s1) < r / 2 :=
      hcont.eventually (Metric.ball_mem_nhds _ (by linarith))
    filter_upwards [hA', hB'] with c h1 h2
    refine ⟨h1, ?_⟩
    have h3 := dist_triangle (dynRay c θ s1) (dynRay c0 θ s1) w0
    rw [← dist_eq_norm]
    linarith [hs1P.2]
  obtain ⟨δ3, hδ3, hδ3P⟩ := Metric.eventually_nhds_iff.1 hbase
  refine ⟨min δA (min δ2 δ3), lt_min hδA (lt_min hδ2 hδ3), s1, hs1', ?_⟩
  intro c hc s hsd hs
  have hcA : ‖c - c0‖ < δA := lt_of_lt_of_le hc (min_le_left _ _)
  have hc2 : dist c c0 < δ2 := by
    rw [dist_eq_norm]; exact lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_left _ _))
  have hc3 : dist c c0 < δ3 := by
    rw [dist_eq_norm]; exact lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hs1d, hs1w⟩ := hδ3P hc3
  -- the tail is connected, misses the circle, and starts inside it
  set I : Set ℝ := Ioc (Real.exp (green_function c 0)) s1 with hI
  set Tl : Set ℂ := (fun u : ℝ => dynRay c θ u) '' I with hTl
  have hTc : IsPreconnected Tl := by
    refine isPreconnected_Ioc.image _ ?_
    have hcont : Continuous (fun r : ℝ => (c, θ, r)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hmap : MapsTo (fun r : ℝ => (c, θ, r)) I
        {p : ℂ × ℝ × ℝ | Real.exp (green_function p.1 0) < p.2.2} := fun r hr => hr.1
    exact ContinuousOn.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2)
      (f := fun r : ℝ => (c, θ, r)) continuousOn_dynRay hcont.continuousOn hmap
  have hmiss : ∀ u ∈ I, ‖dynRay c θ u - w0‖ ≠ r := by
    intro u hu heq
    have huS : dynRay c θ u ∈ S := by simpa [hSdef, dist_eq_norm] using heq
    have h1 := hδ2P hc2 _ huS
    have hu1 : 1 ≤ u := le_trans (one_le_exp_green_zero c) hu.1.le
    have huk : u ≤ u ^ (2 ^ k) := le_self_pow₀ hu1 (by positivity)
    have hdk : Real.exp (green_function c 0) < u ^ (2 ^ k) := lt_of_lt_of_le hu.1 huk
    have hpowle : u ^ (2 ^ k) ≤ sA := by
      have : u ^ (2 ^ k) ≤ s1 ^ (2 ^ k) := pow_le_pow_left₀ (by linarith) hu.2 _
      linarith [hs1P.1]
    have h2 := hA c hcA _ hdk hpowle
    have e : (fc c)^[k] (dynRay c θ u) = dynRay c (2 ^ k * θ) (u ^ (2 ^ k)) :=
      iterate_dynRay c k θ u hu.1
    simp only [hgdef] at h1
    rw [e] at h1
    linarith
  have hsub : Tl ⊆ ball w0 r := by
    refine hTc.subset_left_of_subset_union (v := {x : ℂ | r < ‖x - w0‖}) isOpen_ball
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      ?_ ?_ ⟨dynRay c θ s1, ⟨s1, ⟨hs1d, le_rfl⟩, rfl⟩, by rw [mem_ball, dist_eq_norm]; exact hs1w⟩
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [mem_ball, dist_eq_norm] at hx1
      simp only [mem_ofPred_eq] at hx2
      linarith
    · rintro x ⟨u, hu, rfl⟩
      rcases lt_or_gt_of_ne (hmiss u hu) with h | h
      · left; rw [mem_ball, dist_eq_norm]; exact h
      · right; exact h
  have := hsub ⟨s, ⟨hsd, hs⟩, rfl⟩
  rw [mem_ball, dist_eq_norm] at this
  linarith

/-- **The landing point of a preperiodic ray depends continuously on `c ∈ M`** at a parameter where the
periodic image ray lands at a repelling point. -/
theorem landing_near_preperiodic {c0 z0 w0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {θ : ℝ} {k p : ℕ}
    (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m)
    (hland : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ) s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖)
    (hw : Tendsto (fun s : ℝ => dynRay c0 θ s) (𝓝[>] 1) (𝓝 w0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c ∈ MandelbrotSet, ‖c - c0‖ < δ → ∀ w : ℂ,
      Tendsto (fun s : ℝ => dynRay c θ s) (𝓝[>] 1) (𝓝 w) → ‖w - w0‖ < ε := by
  obtain ⟨δ, hδ, s1, hs1, H⟩ :=
    dynRay_tail_uniform_preperiodic hc0 hp hm hland hrep hw (half_pos hε)
  refine ⟨δ, hδ, fun c hcM hc w hwc => ?_⟩
  have hexpc : Real.exp (green_function c 0) = 1 := exp_green_zero_of_mem hcM
  have hev : ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖dynRay c θ s - w0‖ ≤ ε / 2 := by
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT hs1] with s hs1' hs2
    exact (H c hc s (by rw [hexpc]; exact hs1') hs2.2).le
  have hle : ‖w - w0‖ ≤ ε / 2 :=
    le_of_tendsto ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
      hwc) hev
  linarith

/-- **At a Misiurewicz landing point of a parameter ray, the dynamical ray of the same angle lands at the
critical value.** Let `2^{k+p} θ ≡ 2^k θ`, let the parameter ray `R_θ` land at `c₀`, and let the periodic
ray of angle `2^k θ` of `f_{c₀}` land at a repelling point. Then the ray of angle `θ` of `f_{c₀}` lands at
`c₀`. -/
theorem dynRay_lands_at_paraRay_landing {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ (k + p) * θ = 2 ^ k * θ + m) {c0 z0 : ℂ}
    (hpara : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c0))
    (hland : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ) s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖) :
    Tendsto (fun s : ℝ => dynRay c0 θ s) (𝓝[>] 1) (𝓝 c0) := by
  have hc0 : c0 ∈ MandelbrotSet := mem_mandelbrot_of_tendsto hpara
  have hm' : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m := by rw [← hm]; ring
  obtain ⟨w0, -, hw0, -⟩ := (isInvBottcher_psiU hc0).extRay_lands_preperiodic θ k hp hm
  have hw := tendsto_dynRay_of_extRay hw0
  suffices e : w0 = c0 by rwa [e] at hw
  refine eq_of_forall_dist_le (fun ε hε => ?_)
  obtain ⟨δ, hδ, s1, hs1, H⟩ :=
    dynRay_tail_uniform_preperiodic hc0 hp hm' hland hrep hw (half_pos hε)
  have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), ‖paraRay θ r - c0‖ < min δ (ε / 2) ∧ r ∈ Ioc 1 s1 := by
    have h1 := hpara.eventually (Metric.ball_mem_nhds c0 (lt_min hδ (half_pos hε)))
    filter_upwards [h1, self_mem_nhdsWithin, Ioc_mem_nhdsGT hs1] with r hr1 hr2 hr3
    exact ⟨by rwa [dist_eq_norm] at hr1, hr3⟩
  obtain ⟨r, hrc, hr1, hrs⟩ := hev.exists
  set c := paraRay θ r with hcdef
  have hd : Real.exp (green_function c 0) < r := exp_green_zero_paraRay_lt hr1
  have h1 := H c (lt_of_lt_of_le hrc (min_le_left _ _)) r hd hrs
  rw [dynRay_paraRay hr1] at h1
  have h2 : ‖c - c0‖ < ε / 2 := lt_of_lt_of_le hrc (min_le_right _ _)
  rw [dist_eq_norm]
  calc ‖w0 - c0‖ = ‖(c - c0) - (c - w0)‖ := by ring_nf
    _ ≤ ‖c - c0‖ + ‖c - w0‖ := norm_sub_le _ _
    _ ≤ ε := by linarith

/-! ## Landing together for preperiodic rays -/

/-- **Uniform injectivity near a non-critical point**: if `(f_{c₀}^k)'(w₀) ≠ 0`, then for `c` near `c₀`
the map `f_c^k` is injective on a disk around `w₀`, with a uniform lower bound for its difference quotients. -/
theorem iterate_injective_near {c0 w0 : ℂ} {k : ℕ} (h : deriv ((fc c0)^[k]) w0 ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℂ, ‖c - c0‖ < δ →
      ∀ x y : ℂ, ‖x - w0‖ ≤ ρ → ‖y - w0‖ ≤ ρ → μ * ‖x - y‖ ≤ ‖(fc c)^[k] x - (fc c)^[k] y‖ := by
  set a : ℂ := deriv ((fc c0)^[k]) w0 with ha
  have haD : a = iterDeriv k (c0, w0) := by rw [ha, deriv_iterate_fc]; rfl
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 h
  set ε0 : ℝ := ‖a‖ / 2 with hε0
  have hε0pos : 0 < ε0 := by rw [hε0]; linarith
  have hev : ∀ᶠ q in 𝓝 (c0, w0), dist (iterDeriv k q) a < ε0 := by
    have := (continuous_iterDeriv k).continuousAt (x := (c0, w0))
    rw [haD]
    exact this.eventually (Metric.ball_mem_nhds _ hε0pos)
  obtain ⟨ε', hε', hP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨‖a‖ / 2, by linarith, ε' / 2, by linarith, ε', hε', ?_⟩
  intro c hc x y hx hy
  have hbd : ∀ w ∈ closedBall w0 (ε' / 2), ‖iterDeriv k (c, w) - a‖ ≤ ε0 := by
    intro w hw
    have hw' : ‖w - w0‖ ≤ ε' / 2 := by simpa [dist_eq_norm] using hw
    have : dist (c, w) (c0, w0) < ε' := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa [dist_eq_norm] using hc) (by rw [dist_eq_norm]; linarith)
    exact (hP this).le |> fun h => by simpa [dist_eq_norm] using h
  have hG : ∀ w ∈ closedBall w0 (ε' / 2),
      HasDerivWithinAt (fun w => (fc c)^[k] w - a * w) (iterDeriv k (c, w) - a)
        (closedBall w0 (ε' / 2)) w := by
    intro w _
    have h1 := hasDerivAt_iterate_fc c w k
    have h2 : HasDerivAt (fun w : ℂ => a * w) a w := by simpa using (hasDerivAt_id w).const_mul a
    exact (h1.sub h2).hasDerivWithinAt
  have key := (convex_closedBall w0 (ε' / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hG
    hbd (mem_closedBall_iff_norm.2 hy) (mem_closedBall_iff_norm.2 hx)
  have hsplit : (fc c)^[k] x - (fc c)^[k] y =
      a * (x - y) + (((fc c)^[k] x - a * x) - ((fc c)^[k] y - a * y)) := by ring
  have h1 : ‖a * (x - y)‖ - ‖((fc c)^[k] x - a * x) - ((fc c)^[k] y - a * y)‖ ≤
      ‖(fc c)^[k] x - (fc c)^[k] y‖ := by
    rw [hsplit]
    have := norm_sub_norm_le (a * (x - y)) (-(((fc c)^[k] x - a * x) - ((fc c)^[k] y - a * y)))
    rw [norm_neg, sub_neg_eq_add] at this
    exact this
  rw [norm_mul] at h1
  nlinarith [norm_nonneg (x - y)]

lemma tendsto_pow_nhdsGT_one (n : ℕ) :
    Tendsto (fun s : ℝ => s ^ (2 ^ n)) (𝓝[>] 1) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : ContinuousAt (fun s : ℝ => s ^ (2 ^ n)) 1 := (continuous_pow _).continuousAt
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact one_lt_pow₀ (show (1 : ℝ) < s from hs) (pow_ne_zero n two_ne_zero)

/-- If the ray `θ` of `f_c`, `c ∈ M`, lands at `v` and the ray `2^k θ` lands at `u`, then `f_c^k v = u`. -/
lemma iterate_landing {c : ℂ} (hc : c ∈ MandelbrotSet) {θ : ℝ} (k : ℕ) {v u : ℂ}
    (hv : Tendsto (fun s : ℝ => dynRay c θ s) (𝓝[>] 1) (𝓝 v))
    (hu : Tendsto (fun s : ℝ => dynRay c (2 ^ k * θ) s) (𝓝[>] 1) (𝓝 u)) : (fc c)^[k] v = u := by
  have h1 : Tendsto (fun s : ℝ => (fc c)^[k] (dynRay c θ s)) (𝓝[>] 1) (𝓝 ((fc c)^[k] v)) :=
    ((continuous_iterate_fc c k).tendsto v).comp hv
  have h2 : Tendsto (fun s : ℝ => dynRay c (2 ^ k * θ) (s ^ (2 ^ k))) (𝓝[>] 1) (𝓝 u) :=
    hu.comp (tendsto_pow_nhdsGT_one k)
  have hexpc : Real.exp (green_function c 0) = 1 := exp_green_zero_of_mem hc
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact iterate_dynRay c k θ s (by rw [hexpc]; exact hs)

/-- **Whether two preperiodic rays land together is locally constant in `c ∈ M`**, near a parameter where
their periodic images land at repelling points and, if they land together, the common landing point is not
precritical (`(f_{c₁}^k)'(w) ≠ 0`). -/
theorem landing_together_locally_constant_preperiodic {c1 z1 z2 w1 w2 : ℂ}
    (hc1 : c1 ∈ MandelbrotSet) {θ1 θ2 : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m1 m2 : ℤ}
    (hm1 : (2 : ℝ) ^ p * (2 ^ k * θ1) = 2 ^ k * θ1 + m1)
    (hm2 : (2 : ℝ) ^ p * (2 ^ k * θ2) = 2 ^ k * θ2 + m2)
    (hz1 : Tendsto (fun s : ℝ => dynRay c1 (2 ^ k * θ1) s) (𝓝[>] 1) (𝓝 z1))
    (hz2 : Tendsto (fun s : ℝ => dynRay c1 (2 ^ k * θ2) s) (𝓝[>] 1) (𝓝 z2))
    (hr1 : 1 < ‖deriv ((fc c1)^[p]) z1‖) (hr2 : 1 < ‖deriv ((fc c1)^[p]) z2‖)
    (hw1 : Tendsto (fun s : ℝ => dynRay c1 θ1 s) (𝓝[>] 1) (𝓝 w1))
    (hw2 : Tendsto (fun s : ℝ => dynRay c1 θ2 s) (𝓝[>] 1) (𝓝 w2))
    (hd : w1 = w2 → deriv ((fc c1)^[k]) w1 ≠ 0) :
    ∃ δ > 0, ∀ c ∈ MandelbrotSet, ‖c - c1‖ < δ → ∀ v1 v2 : ℂ,
      Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 v1) →
      Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 v2) → (v1 = v2 ↔ w1 = w2) := by
  by_cases h : w1 = w2
  · subst h
    have hz : z1 = z2 := by
      rw [← iterate_landing hc1 k hw1 hz1, ← iterate_landing hc1 k hw2 hz2]
    subst hz
    obtain ⟨μ, hμ, ρ, hρ, δ0, hδ0, hinj⟩ := iterate_injective_near (hd rfl)
    obtain ⟨δ1, hδ1, H1⟩ := landing_near_preperiodic hc1 hp hm1 hz1 hr1 hw1 hρ
    obtain ⟨δ2, hδ2, H2⟩ := landing_near_preperiodic hc1 hp hm2 hz2 hr2 hw2 hρ
    obtain ⟨δ3, hδ3, H3⟩ := landing_together_locally_constant hc1 hp hm1 hm2 hz1 hz2 hr1 hr2
    refine ⟨min (min δ0 δ1) (min δ2 δ3), lt_min (lt_min hδ0 hδ1) (lt_min hδ2 hδ3), ?_⟩
    intro c hcM hc v1 v2 hv1 hv2
    have hc0 : ‖c - c1‖ < δ0 := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_left _ _))
    have hc1' : ‖c - c1‖ < δ1 := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_right _ _))
    have hc2 : ‖c - c1‖ < δ2 := lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_left _ _))
    have hc3 : ‖c - c1‖ < δ3 := lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    obtain ⟨u1, hu1, -⟩ := dynRay_lands_periodic hcM hp hm1
    obtain ⟨u2, hu2, -⟩ := dynRay_lands_periodic hcM hp hm2
    have hu : u1 = u2 := (H3 c hcM hc3 u1 u2 hu1 hu2).2 rfl
    have e1 := iterate_landing hcM k hv1 hu1
    have e2 := iterate_landing hcM k hv2 hu2
    have hb := hinj c hc0 v1 v2 (H1 c hcM hc1' v1 hv1).le (H2 c hcM hc2 v2 hv2).le
    rw [e1, e2, hu, sub_self, norm_zero] at hb
    have : ‖v1 - v2‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (v1 - v2)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · have hε : 0 < ‖w1 - w2‖ / 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 h); linarith
    obtain ⟨δ1, hδ1, H1⟩ := landing_near_preperiodic hc1 hp hm1 hz1 hr1 hw1 hε
    obtain ⟨δ2, hδ2, H2⟩ := landing_near_preperiodic hc1 hp hm2 hz2 hr2 hw2 hε
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
    intro c hcM hc v1 v2 hv1 hv2
    have a1 := H1 c hcM (lt_of_lt_of_le hc (min_le_left _ _)) v1 hv1
    have a2 := H2 c hcM (lt_of_lt_of_le hc (min_le_right _ _)) v2 hv2
    refine ⟨fun hv => absurd ?_ h, fun hw => absurd hw h⟩
    rw [hv] at a1
    have : ‖w1 - w2‖ ≤ ‖w1 - v2‖ + ‖v2 - w2‖ := by
      calc ‖w1 - w2‖ = ‖(w1 - v2) + (v2 - w2)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev w1 v2] at this
    exfalso; linarith

/-- **Landing together of preperiodic rays on a preconnected set.** Let `T ⊆ M` be preconnected, free of
parameters at which `f_c^p` has a fixed point of multiplier `1`, and such that a common landing point of the
rays `θ₁, θ₂` is never precritical. If `2^k θ₁` and `2^k θ₂` are periodic of period `p`, the rays `θ₁, θ₂`
land together for every `c ∈ T`, or for no `c ∈ T`. -/
theorem landing_together_dichotomy_preperiodic {θ1 θ2 : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m1 m2 : ℤ}
    (hm1 : (2 : ℝ) ^ p * (2 ^ k * θ1) = 2 ^ k * θ1 + m1)
    (hm2 : (2 : ℝ) ^ p * (2 ^ k * θ2) = 2 ^ k * θ2 + m2) {T : Set ℂ}
    (hTM : T ⊆ MandelbrotSet)
    (hTF : ∀ c ∈ T, c ∉ {c : ℂ | ∃ z, (fc c)^[p] z = z ∧ deriv ((fc c)^[p]) z = 1})
    (hTd : ∀ c ∈ T, ∀ w, Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 w) →
      Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 w) → deriv ((fc c)^[k]) w ≠ 0)
    (hT : IsPreconnected T) :
    (∀ c ∈ T, ∃ w, Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 w) ∧
        Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 w)) ∨
      (∀ c ∈ T, ∀ v1 v2 : ℂ, Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 v1) →
        Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 v2) → v1 ≠ v2) := by
  have hpre : ∀ {θ : ℝ} {m : ℤ}, (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m →
      ∀ c ∈ MandelbrotSet, ∃ w, Tendsto (fun s : ℝ => dynRay c θ s) (𝓝[>] 1) (𝓝 w) := by
    intro θ m hm c hc
    have hm' : (2 : ℝ) ^ (k + p) * θ = 2 ^ k * θ + m := by rw [← hm]; ring
    obtain ⟨w, -, hw, -⟩ := (isInvBottcher_psiU hc).extRay_lands_preperiodic θ k hp hm'
    exact ⟨w, tendsto_dynRay_of_extRay hw⟩
  set P : ℂ → Prop := fun c => ∀ w1 w2 : ℂ, Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 w1) →
    Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 w2) → w1 = w2 with hPdef
  set Q : ℂ → Prop := fun c => ∀ w1 w2 : ℂ, Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 w1) →
    Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 w2) → w1 ≠ w2 with hQdef
  have hex : ∀ c ∈ T, ∃ w1 w2 : ℂ, Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 w1) ∧
      Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 w2) := by
    intro c hc
    obtain ⟨w1, h1⟩ := hpre hm1 c (hTM hc)
    obtain ⟨w2, h2⟩ := hpre hm2 c (hTM hc)
    exact ⟨w1, w2, h1, h2⟩
  have hloc : ∀ c ∈ T, ∀ w1 w2 : ℂ, Tendsto (fun s : ℝ => dynRay c θ1 s) (𝓝[>] 1) (𝓝 w1) →
      Tendsto (fun s : ℝ => dynRay c θ2 s) (𝓝[>] 1) (𝓝 w2) → ∃ δ > 0, ∀ c' ∈ T, ‖c' - c‖ < δ →
        ∀ v1 v2 : ℂ, Tendsto (fun s : ℝ => dynRay c' θ1 s) (𝓝[>] 1) (𝓝 v1) →
        Tendsto (fun s : ℝ => dynRay c' θ2 s) (𝓝[>] 1) (𝓝 v2) → (v1 = v2 ↔ w1 = w2) := by
    intro c hc w1 w2 h1 h2
    obtain ⟨z1, hz1, -, r1⟩ := landing_repelling_of_not_parabolic (hTM hc) hp hm1 (hTF c hc)
    obtain ⟨z2, hz2, -, r2⟩ := landing_repelling_of_not_parabolic (hTM hc) hp hm2 (hTF c hc)
    have hd : w1 = w2 → deriv ((fc c)^[k]) w1 ≠ 0 := fun e => hTd c hc w1 h1 (e ▸ h2)
    obtain ⟨δ, hδ, H⟩ :=
      landing_together_locally_constant_preperiodic (hTM hc) hp hm1 hm2 hz1 hz2 r1 r2 h1 h2 hd
    exact ⟨δ, hδ, fun c' hc' hd' v1 v2 a b => H c' (hTM hc') hd' v1 v2 a b⟩
  have key := preconnected_dichotomy hT P Q ?_ ?_ ?_ ?_
  · rcases key with h | h
    · left
      intro c hc
      obtain ⟨w1, w2, h1, h2⟩ := hex c hc
      have : w1 = w2 := h c hc w1 w2 h1 h2
      subst this
      exact ⟨w1, h1, h2⟩
    · right; exact h
  · intro c hc ⟨hp', hq'⟩
    obtain ⟨w1, w2, h1, h2⟩ := hex c hc
    exact hq' w1 w2 h1 h2 (hp' w1 w2 h1 h2)
  · intro c hc
    obtain ⟨w1, w2, h1, h2⟩ := hex c hc
    by_cases e : w1 = w2
    · left
      intro v1 v2 a b
      rw [tendsto_nhds_unique a h1, tendsto_nhds_unique b h2]; exact e
    · right
      intro v1 v2 a b
      rw [tendsto_nhds_unique a h1, tendsto_nhds_unique b h2]; exact e
  · intro c hc hPc
    obtain ⟨w1, w2, h1, h2⟩ := hex c hc
    have e : w1 = w2 := hPc w1 w2 h1 h2
    obtain ⟨δ, hδ, H⟩ := hloc c hc w1 w2 h1 h2
    exact ⟨δ, hδ, fun c' hc' hd v1 v2 a b => (H c' hc' hd v1 v2 a b).2 e⟩
  · intro c hc hQc
    obtain ⟨w1, w2, h1, h2⟩ := hex c hc
    have e : w1 ≠ w2 := hQc w1 w2 h1 h2
    obtain ⟨δ, hδ, H⟩ := hloc c hc w1 w2 h1 h2
    exact ⟨δ, hδ, fun c' hc' hd v1 v2 a b hv => e ((H c' hc' hd v1 v2 a b).1 hv)⟩

end

end MLC.Quadratic

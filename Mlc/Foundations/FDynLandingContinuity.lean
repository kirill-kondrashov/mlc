import Mathlib
import Mlc.Foundations.FDynLandingStable
import Mlc.Foundations.FDynRayIndiff
import Mlc.Foundations.FDynParabolicFinite

/-!
# Continuity of the landing point of a periodic ray in the parameter

Let `c₁ ∈ M`, `2^p ϑ ≡ ϑ`, and let the ray of angle `ϑ` of `f_{c₁}` land at `z₁` with
`|(f_{c₁}^p)'(z₁)| > 1`. Then for `c ∈ M` near `c₁` every landing point `z` of the ray of angle `ϑ` of
`f_c` (it exists: `dynRay_lands_periodic`) lies within `ε` of `z₁` and is again repelling
(`landing_near`). The proof is the arc contraction of `FDynLandingStable` run along the whole ray
(`c ∈ M` means the ray reaches radius `1`), so the base arc controls every `γ_c(t_i)`.

Consequences:

* `landing_repelling_of_not_parabolic`: for `c ∈ M` outside the finite set of parameters at which `f_c^p`
  has a fixed point of multiplier `1`, the ray lands at a repelling point (the indifferent case is the
  Snail Lemma, `dynRay_deriv_eq_one`);
* `landing_together_locally_constant`: whether two periodic rays land at the same point is locally
  constant in `c ∈ M` near a parameter where both land repelling;
* `landing_together_dichotomy`: on a preconnected set `T ⊆ M` of non-parabolic parameters, the two rays land
  together at every `c ∈ T`, or at no `c ∈ T`.

This is the local half of the Douady–Hubbard wake lemma. What is missing for the wake lemma is a seed (a
parameter of the wake at which the rays land together) and connectedness of `M ∩ wake`.
-/

open Complex Filter Topology Set Metric
open scoped Real
open MLC.Foundations.Form

namespace MLC.Quadratic

noncomputable section

lemma exp_green_zero_of_mem {c : ℂ} (hc : c ∈ MandelbrotSet) : Real.exp (green_function c 0) = 1 := by
  have G0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).mpr (zero_mem_K hc)
  rw [G0, Real.exp_zero]

/-- **The landing point of a periodic ray depends continuously on the parameter at a repelling landing.**
For `c ∈ M` near `c₁`, any landing point `z` of the ray of angle `ϑ` of `f_c` is within `ε` of `z₁` and
repelling. -/
theorem landing_near {c1 z1 : ℂ} (hc1 : c1 ∈ MandelbrotSet) {ϑ : ℝ} {p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ p * ϑ = ϑ + m)
    (hland : Tendsto (fun s : ℝ => dynRay c1 ϑ s) (𝓝[>] 1) (𝓝 z1))
    (hrep : 1 < ‖deriv ((fc c1)^[p]) z1‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c ∈ MandelbrotSet, ‖c - c1‖ < δ → ∀ z : ℂ,
      Tendsto (fun s : ℝ => dynRay c ϑ s) (𝓝[>] 1) (𝓝 z) →
        ‖z - z1‖ < ε ∧ 1 < ‖deriv ((fc c)^[p]) z‖ := by
  obtain ⟨μ, hμ, ρ0, hρ0, δ0, hδ0, hexp⟩ := iterate_expansion (c0 := c1) (z0 := z1) (p := p) hrep
  have hrep' : 1 < ‖iterDeriv p (c1, z1)‖ := by
    have : iterDeriv p (c1, z1) = deriv ((fc c1)^[p]) z1 := by rw [deriv_iterate_fc]; rfl
    rwa [this]
  have hev : ∀ᶠ q in 𝓝 (c1, z1), 1 < ‖iterDeriv p q‖ :=
    ((continuous_iterDeriv p).continuousAt.norm).eventually (Ioi_mem_nhds hrep')
  obtain ⟨η, hη, hP⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ : ℝ := min ρ0 (min (ε / 2) (η / 2)) with hρdef
  have hρ : 0 < ρ := lt_min hρ0 (lt_min (by linarith) (by linarith))
  have hρρ0 : ρ ≤ ρ0 := min_le_left _ _
  have hρε : ρ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hμ0 : 0 < μ := by linarith
  set σ : ℝ := ρ * (μ - 1) / (4 * μ) with hσ
  have hσ0 : 0 < σ := div_pos (mul_pos hρ (by linarith)) (by linarith)
  have hσρ : σ ≤ ρ / 4 := by
    rw [hσ, div_le_iff₀ (by linarith)]; nlinarith
  have h2σ : 2 * σ * (μ / (μ - 1)) = ρ / 2 := by
    have : μ - 1 ≠ 0 := by linarith
    rw [hσ]; field_simp; ring
  -- the base arc
  have hnear : ∀ᶠ s in 𝓝[>] (1 : ℝ), dist (dynRay c1 ϑ s) z1 < σ :=
    hland.eventually (Metric.ball_mem_nhds _ hσ0)
  obtain ⟨s1, hs1, hs1sub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hnear
  have hT : 1 < s1 := hs1
  set t : ℕ → ℝ := radii s1 p with ht
  have ht1 : ∀ i, 1 < t (i + 1) := fun i => one_lt_radii hT (i + 1)
  have ht1' : ∀ i, 1 < t i := fun i => one_lt_radii hT i
  have htq : ∀ i, t (i + 1) ^ (2 ^ p) = t i := fun i => radii_pow hT i
  have htm : ∀ i, t (i + 1) ≤ t i := fun i => radii_succ_le hT i
  have ht0 : t 0 = s1 := radii_zero
  have hexp0 : Real.exp (green_function c1 0) = 1 := exp_green_zero_of_mem hc1
  have hbaseev : ∀ᶠ c in 𝓝 c1, ∀ s ∈ Icc (t 1) (t 0),
      Real.exp (green_function c 0) < s ∧ ‖dynRay c ϑ s - z1‖ < σ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun s hs => ?_)
    have hs1' : 1 < s := lt_of_lt_of_le (ht1 0) hs.1
    have hsd : Real.exp (green_function c1 0) < s := by rw [hexp0]; exact hs1'
    have hlt : dist (dynRay c1 ϑ s) z1 < σ := hs1sub ⟨hs1', by rw [← ht0]; exact hs.2⟩
    have hA : ∀ᶠ q : ℂ × ℝ in 𝓝 (c1, s), Real.exp (green_function q.1 0) < q.2 := by
      have : IsOpen {q : ℂ × ℝ | Real.exp (green_function q.1 0) < q.2} :=
        isOpen_lt (Real.continuous_exp.comp (continuous_green_zero.comp continuous_fst)) continuous_snd
      exact this.mem_nhds hsd
    have hB : ∀ᶠ q : ℂ × ℝ in 𝓝 (c1, s), ‖dynRay q.1 ϑ q.2 - z1‖ < σ := by
      have hc : ContinuousAt (fun q : ℂ × ℝ => dynRay q.1 ϑ q.2) (c1, s) := by
        have h := continuousAt_dynRay (ξ := ϑ) hsd
        exact ContinuousAt.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2)
          (f := fun q : ℂ × ℝ => (q.1, ϑ, q.2)) h
          (continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd))
      have := ContinuousAt.norm (f := fun q : ℂ × ℝ => dynRay q.1 ϑ q.2 - z1)
        (ContinuousAt.sub (g := fun _ : ℂ × ℝ => z1) hc continuousAt_const)
      exact this.eventually (Iio_mem_nhds (by simpa [dist_eq_norm] using hlt))
    filter_upwards [hA, hB] with q h1 h2 using ⟨h1, h2⟩
  obtain ⟨δ1, hδ1, hδ1P⟩ := Metric.eventually_nhds_iff.1 hbaseev
  refine ⟨min (min δ0 δ1) η, lt_min (lt_min hδ0 hδ1) hη, ?_⟩
  intro c hcM hc z hz
  have hcδ0 : ‖c - c1‖ < δ0 := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_left _ _))
  have hcδ1 : dist c c1 < δ1 := by
    rw [dist_eq_norm]; exact lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_right _ _))
  have hcη : ‖c - c1‖ < η := lt_of_lt_of_le hc (min_le_right _ _)
  have hbase := hδ1P hcδ1
  have hexpc : Real.exp (green_function c 0) = 1 := exp_green_zero_of_mem hcM
  have hF : ∀ x y : ℂ, ‖x - z1‖ ≤ ρ → ‖y - z1‖ ≤ ρ →
      μ * ‖x - y‖ ≤ ‖(fc c)^[p] x - (fc c)^[p] y‖ :=
    fun x y hx hy => hexp c hcδ0 x y (hx.trans hρρ0) (hy.trans hρρ0)
  have hγF : ∀ r : ℝ, 1 < r → (fc c)^[p] (dynRay c ϑ r) = dynRay c ϑ (r ^ (2 ^ p)) := fun r hr =>
    iterate_dynRay_periodic c hm (by rw [hexpc]; exact hr)
  have hbound : ∀ i, ‖dynRay c ϑ (t i) - z1‖ ≤ 3 * ρ / 4 := by
    intro i
    have hγc : ContinuousOn (fun r : ℝ => dynRay c ϑ r) (Ici (t i)) := by
      have hcont : Continuous (fun r : ℝ => (c, ϑ, r)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      have hmap : MapsTo (fun r : ℝ => (c, ϑ, r)) (Ici (t i))
          {p : ℂ × ℝ × ℝ | Real.exp (green_function p.1 0) < p.2.2} := by
        intro r hr
        show Real.exp (green_function c 0) < r
        rw [hexpc]; exact lt_of_lt_of_le (ht1' i) hr
      exact ContinuousOn.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2)
        (f := fun r : ℝ => (c, ϑ, r)) continuousOn_dynRay hcont.continuousOn hmap
    have key := arc_induction (F := (fc c)^[p]) (z0 := z1) hμ hρ hσ hF (q := 2 ^ p) (by positivity)
      (t := t) ht1 htq htm (γ := fun r => dynRay c ϑ r) (sn := t i) (ht1' i).le hγc
      (fun r hr => hγF r (lt_of_lt_of_le (ht1' i) hr))
      (fun r hr => (hbase r hr).2) (j := i) le_rfl
    have h1 := (key i le_rfl).1
    have h2 := geom_sum_le_aux hμ i
    have h3 : 2 * σ * ∑ l ∈ Finset.range i, (1 / μ) ^ l ≤ 2 * σ * (μ / (μ - 1)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [h2σ] at h3
    have : ‖dynRay c ϑ (t i) - z1‖ ≤ σ + ρ / 2 := by linarith
    linarith
  -- the landing point
  have htend : Tendsto t atTop (𝓝[>] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_radii hT hp, Eventually.of_forall ht1'⟩
  have hlim : Tendsto (fun i => dynRay c ϑ (t i)) atTop (𝓝 z) := hz.comp htend
  have hzn : Tendsto (fun i => ‖dynRay c ϑ (t i) - z1‖) atTop (𝓝 ‖z - z1‖) :=
    (hlim.sub_const z1).norm
  have hzb : ‖z - z1‖ ≤ 3 * ρ / 4 := le_of_tendsto' hzn hbound
  have hzε : ‖z - z1‖ < ε := by linarith
  refine ⟨hzε, ?_⟩
  have hd : dist (c, z) (c1, z1) < η := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_eq_norm]; exact hcη
    · rw [dist_eq_norm]; linarith
  have := hP hd
  have e : iterDeriv p (c, z) = deriv ((fc c)^[p]) z := by rw [deriv_iterate_fc]; rfl
  rwa [e] at this

/-- **A periodic ray lands at a repelling point unless `c` is parabolic.** For `c ∈ M` such that `f_c^p`
has no fixed point of multiplier `1`, the ray of the angle `ϑ` (`2^p ϑ ≡ ϑ`) lands at a fixed point of `f_c^p`
with multiplier of modulus `> 1`. -/
theorem landing_repelling_of_not_parabolic {c : ℂ} (hc : c ∈ MandelbrotSet) {ϑ : ℝ} {p : ℕ}
    (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * ϑ = ϑ + m)
    (hpar : c ∉ {c : ℂ | ∃ z, (fc c)^[p] z = z ∧ deriv ((fc c)^[p]) z = 1}) :
    ∃ z, Tendsto (fun s : ℝ => dynRay c ϑ s) (𝓝[>] 1) (𝓝 z) ∧ (fc c)^[p] z = z ∧
      1 < ‖deriv ((fc c)^[p]) z‖ := by
  obtain ⟨z, hz, hfix, hge⟩ := dynRay_lands_periodic hc hp hm
  refine ⟨z, hz, hfix, ?_⟩
  rcases hge.lt_or_eq with h | h
  · exact h
  · exact absurd ⟨z, hfix, dynRay_deriv_eq_one hc hp hm hz hfix h.symm⟩ hpar

/-- **A fixed point of `f_c^p` that is repelling is isolated and uniform**: two fixed points of `f_c^p` in
the ball of expansion coincide. -/
lemma eq_of_fixed_of_expand {F : ℂ → ℂ} {z0 : ℂ} {ρ μ : ℝ} (hμ : 1 < μ)
    (hF : ∀ x y : ℂ, ‖x - z0‖ ≤ ρ → ‖y - z0‖ ≤ ρ → μ * ‖x - y‖ ≤ ‖F x - F y‖)
    {x y : ℂ} (hx : ‖x - z0‖ ≤ ρ) (hy : ‖y - z0‖ ≤ ρ) (hxf : F x = x) (hyf : F y = y) : x = y := by
  have h := hF x y hx hy
  rw [hxf, hyf] at h
  have h0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have : ‖x - y‖ = 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **Whether two periodic rays land together is locally constant in `c ∈ M`** near a parameter where
both land at repelling points. -/
theorem landing_together_locally_constant {c1 z1 z2 : ℂ} (hc1 : c1 ∈ MandelbrotSet) {ϑ1 ϑ2 : ℝ}
    {p : ℕ} (hp : 1 ≤ p) {m1 m2 : ℤ} (hm1 : (2 : ℝ) ^ p * ϑ1 = ϑ1 + m1)
    (hm2 : (2 : ℝ) ^ p * ϑ2 = ϑ2 + m2)
    (hl1 : Tendsto (fun s : ℝ => dynRay c1 ϑ1 s) (𝓝[>] 1) (𝓝 z1))
    (hl2 : Tendsto (fun s : ℝ => dynRay c1 ϑ2 s) (𝓝[>] 1) (𝓝 z2))
    (hr1 : 1 < ‖deriv ((fc c1)^[p]) z1‖) (hr2 : 1 < ‖deriv ((fc c1)^[p]) z2‖) :
    ∃ δ > 0, ∀ c ∈ MandelbrotSet, ‖c - c1‖ < δ → ∀ w1 w2 : ℂ,
      Tendsto (fun s : ℝ => dynRay c ϑ1 s) (𝓝[>] 1) (𝓝 w1) →
      Tendsto (fun s : ℝ => dynRay c ϑ2 s) (𝓝[>] 1) (𝓝 w2) → (w1 = w2 ↔ z1 = z2) := by
  by_cases h : z1 = z2
  · subst h
    obtain ⟨μ, hμ, ρ, hρ, δ0, hδ0, hexp⟩ := iterate_expansion (c0 := c1) (z0 := z1) (p := p) hr1
    obtain ⟨δ1, hδ1, H1⟩ := landing_near hc1 hp hm1 hl1 hr1 (ε := ρ) hρ
    obtain ⟨δ2, hδ2, H2⟩ := landing_near hc1 hp hm2 hl2 hr2 (ε := ρ) hρ
    refine ⟨min δ0 (min δ1 δ2), lt_min hδ0 (lt_min hδ1 hδ2), ?_⟩
    intro c hcM hc w1 w2 hw1 hw2
    have hc0 : ‖c - c1‖ < δ0 := lt_of_lt_of_le hc (min_le_left _ _)
    have hc1' : ‖c - c1‖ < δ1 := lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_left _ _))
    have hc2' : ‖c - c1‖ < δ2 := lt_of_lt_of_le hc ((min_le_right _ _).trans (min_le_right _ _))
    have a1 := (H1 c hcM hc1' w1 hw1).1
    have a2 := (H2 c hcM hc2' w2 hw2).1
    have f1 : (fc c)^[p] w1 = w1 := by
      obtain ⟨z, hz, hfix, -⟩ := dynRay_lands_periodic hcM hp hm1
      rwa [tendsto_nhds_unique hw1 hz]
    have f2 : (fc c)^[p] w2 = w2 := by
      obtain ⟨z, hz, hfix, -⟩ := dynRay_lands_periodic hcM hp hm2
      rwa [tendsto_nhds_unique hw2 hz]
    have : w1 = w2 :=
      eq_of_fixed_of_expand hμ (fun x y hx hy => hexp c hc0 x y hx hy) a1.le a2.le f1 f2
    exact ⟨fun _ => rfl, fun _ => this⟩
  · have hd : 0 < ‖z1 - z2‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    obtain ⟨δ1, hδ1, H1⟩ := landing_near hc1 hp hm1 hl1 hr1 (ε := ‖z1 - z2‖ / 2) (by linarith)
    obtain ⟨δ2, hδ2, H2⟩ := landing_near hc1 hp hm2 hl2 hr2 (ε := ‖z1 - z2‖ / 2) (by linarith)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
    intro c hcM hc w1 w2 hw1 hw2
    have a1 := (H1 c hcM (lt_of_lt_of_le hc (min_le_left _ _)) w1 hw1).1
    have a2 := (H2 c hcM (lt_of_lt_of_le hc (min_le_right _ _)) w2 hw2).1
    have hne : w1 ≠ w2 := by
      intro e
      subst e
      have : ‖z1 - z2‖ ≤ ‖w1 - z1‖ + ‖w1 - z2‖ := by
        calc ‖z1 - z2‖ = ‖(w1 - z2) - (w1 - z1)‖ := by ring_nf
          _ ≤ ‖w1 - z2‖ + ‖w1 - z1‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
    exact ⟨fun e => absurd e hne, fun e => absurd e h⟩

/-- A clopen dichotomy on a preconnected set. -/
lemma preconnected_dichotomy {T : Set ℂ} (hT : IsPreconnected T) (P Q : ℂ → Prop)
    (hPQ : ∀ c ∈ T, ¬ (P c ∧ Q c)) (hcov : ∀ c ∈ T, P c ∨ Q c)
    (hP : ∀ c ∈ T, P c → ∃ δ > 0, ∀ c' ∈ T, ‖c' - c‖ < δ → P c')
    (hQ : ∀ c ∈ T, Q c → ∃ δ > 0, ∀ c' ∈ T, ‖c' - c‖ < δ → Q c') :
    (∀ c ∈ T, P c) ∨ (∀ c ∈ T, Q c) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨b, hbT, hbP⟩, ⟨a, haT, haQ⟩⟩ := hcon
  have hbQ : Q b := (hcov b hbT).resolve_left hbP
  have haP : P a := (hcov a haT).resolve_right haQ
  choose! dP hdP hdPP using hP
  choose! dQ hdQ hdQQ using hQ
  set U : Set ℂ := ⋃ c ∈ {c | c ∈ T ∧ P c}, ball c (dP c) with hU
  set V : Set ℂ := ⋃ c ∈ {c | c ∈ T ∧ Q c}, ball c (dQ c) with hV
  have hUo : IsOpen U := isOpen_biUnion fun c _ => isOpen_ball
  have hVo : IsOpen V := isOpen_biUnion fun c _ => isOpen_ball
  have hcovUV : T ⊆ U ∪ V := by
    intro c hc
    rcases hcov c hc with h | h
    · left
      exact mem_biUnion (x := c) ⟨hc, h⟩ (mem_ball_self (hdP c hc h))
    · right
      exact mem_biUnion (x := c) ⟨hc, h⟩ (mem_ball_self (hdQ c hc h))
  have haU : a ∈ U := mem_biUnion (x := a) ⟨haT, haP⟩ (mem_ball_self (hdP a haT haP))
  have hbV : b ∈ V := mem_biUnion (x := b) ⟨hbT, hbQ⟩ (mem_ball_self (hdQ b hbT hbQ))
  obtain ⟨x, hxT, hxU, hxV⟩ := hT U V hUo hVo hcovUV ⟨a, haT, haU⟩ ⟨b, hbT, hbV⟩
  obtain ⟨u, ⟨huT, huP⟩, hxu⟩ := mem_iUnion₂.1 hxU
  obtain ⟨v, ⟨hvT, hvQ⟩, hxv⟩ := mem_iUnion₂.1 hxV
  have h1 : P x := hdPP u huT huP x hxT (by simpa [dist_eq_norm] using hxu)
  have h2 : Q x := hdQQ v hvT hvQ x hxT (by simpa [dist_eq_norm] using hxv)
  exact hPQ x hxT ⟨h1, h2⟩

/-- **Landing together on a preconnected set of non-parabolic parameters.** Let `T ⊆ M` be preconnected
and free of parameters at which `f_c^p` has a fixed point of multiplier `1`. Then two periodic rays of
period `p` land at the same point for every `c ∈ T`, or for no `c ∈ T`. -/
theorem landing_together_dichotomy {ϑ1 ϑ2 : ℝ} {p : ℕ} (hp : 1 ≤ p) {m1 m2 : ℤ}
    (hm1 : (2 : ℝ) ^ p * ϑ1 = ϑ1 + m1) (hm2 : (2 : ℝ) ^ p * ϑ2 = ϑ2 + m2) {T : Set ℂ}
    (hTM : T ⊆ MandelbrotSet)
    (hTF : ∀ c ∈ T, c ∉ {c : ℂ | ∃ z, (fc c)^[p] z = z ∧ deriv ((fc c)^[p]) z = 1})
    (hT : IsPreconnected T) :
    (∀ c ∈ T, ∃ z, Tendsto (fun s : ℝ => dynRay c ϑ1 s) (𝓝[>] 1) (𝓝 z) ∧
        Tendsto (fun s : ℝ => dynRay c ϑ2 s) (𝓝[>] 1) (𝓝 z)) ∨
      (∀ c ∈ T, ∀ z1 z2 : ℂ, Tendsto (fun s : ℝ => dynRay c ϑ1 s) (𝓝[>] 1) (𝓝 z1) →
        Tendsto (fun s : ℝ => dynRay c ϑ2 s) (𝓝[>] 1) (𝓝 z2) → z1 ≠ z2) := by
  set P : ℂ → Prop := fun c => ∀ w1 w2 : ℂ, Tendsto (fun s : ℝ => dynRay c ϑ1 s) (𝓝[>] 1) (𝓝 w1) →
    Tendsto (fun s : ℝ => dynRay c ϑ2 s) (𝓝[>] 1) (𝓝 w2) → w1 = w2 with hPdef
  set Q : ℂ → Prop := fun c => ∀ w1 w2 : ℂ, Tendsto (fun s : ℝ => dynRay c ϑ1 s) (𝓝[>] 1) (𝓝 w1) →
    Tendsto (fun s : ℝ => dynRay c ϑ2 s) (𝓝[>] 1) (𝓝 w2) → w1 ≠ w2 with hQdef
  have hex : ∀ c ∈ T, ∃ z1 z2 : ℂ, Tendsto (fun s : ℝ => dynRay c ϑ1 s) (𝓝[>] 1) (𝓝 z1) ∧
      Tendsto (fun s : ℝ => dynRay c ϑ2 s) (𝓝[>] 1) (𝓝 z2) ∧ 1 < ‖deriv ((fc c)^[p]) z1‖ ∧
      1 < ‖deriv ((fc c)^[p]) z2‖ := by
    intro c hc
    obtain ⟨z1, h1, -, r1⟩ := landing_repelling_of_not_parabolic (hTM hc) hp hm1 (hTF c hc)
    obtain ⟨z2, h2, -, r2⟩ := landing_repelling_of_not_parabolic (hTM hc) hp hm2 (hTF c hc)
    exact ⟨z1, z2, h1, h2, r1, r2⟩
  have hloc : ∀ c ∈ T, ∀ z1 z2 : ℂ, Tendsto (fun s : ℝ => dynRay c ϑ1 s) (𝓝[>] 1) (𝓝 z1) →
      Tendsto (fun s : ℝ => dynRay c ϑ2 s) (𝓝[>] 1) (𝓝 z2) → 1 < ‖deriv ((fc c)^[p]) z1‖ →
      1 < ‖deriv ((fc c)^[p]) z2‖ → ∃ δ > 0, ∀ c' ∈ T, ‖c' - c‖ < δ → ∀ w1 w2 : ℂ,
        Tendsto (fun s : ℝ => dynRay c' ϑ1 s) (𝓝[>] 1) (𝓝 w1) →
        Tendsto (fun s : ℝ => dynRay c' ϑ2 s) (𝓝[>] 1) (𝓝 w2) → (w1 = w2 ↔ z1 = z2) := by
    intro c hc z1 z2 h1 h2 r1 r2
    obtain ⟨δ, hδ, H⟩ := landing_together_locally_constant (hTM hc) hp hm1 hm2 h1 h2 r1 r2
    exact ⟨δ, hδ, fun c' hc' hd w1 w2 a b => H c' (hTM hc') hd w1 w2 a b⟩
  have key := preconnected_dichotomy hT P Q ?_ ?_ ?_ ?_
  · rcases key with h | h
    · left
      intro c hc
      obtain ⟨z1, z2, h1, h2, -, -⟩ := hex c hc
      have : z1 = z2 := h c hc z1 z2 h1 h2
      subst this
      exact ⟨z1, h1, h2⟩
    · right; exact h
  · intro c hc ⟨hp', hq'⟩
    obtain ⟨z1, z2, h1, h2, -, -⟩ := hex c hc
    exact hq' z1 z2 h1 h2 (hp' z1 z2 h1 h2)
  · intro c hc
    obtain ⟨z1, z2, h1, h2, -, -⟩ := hex c hc
    by_cases e : z1 = z2
    · left
      intro w1 w2 a b
      rw [tendsto_nhds_unique a h1, tendsto_nhds_unique b h2]; exact e
    · right
      intro w1 w2 a b
      rw [tendsto_nhds_unique a h1, tendsto_nhds_unique b h2]; exact e
  · intro c hc hPc
    obtain ⟨z1, z2, h1, h2, r1, r2⟩ := hex c hc
    have e : z1 = z2 := hPc z1 z2 h1 h2
    obtain ⟨δ, hδ, H⟩ := hloc c hc z1 z2 h1 h2 r1 r2
    refine ⟨δ, hδ, fun c' hc' hd w1 w2 a b => ?_⟩
    exact (H c' hc' hd w1 w2 a b).2 e
  · intro c hc hQc
    obtain ⟨z1, z2, h1, h2, r1, r2⟩ := hex c hc
    have e : z1 ≠ z2 := hQc z1 z2 h1 h2
    obtain ⟨δ, hδ, H⟩ := hloc c hc z1 z2 h1 h2 r1 r2
    refine ⟨δ, hδ, fun c' hc' hd w1 w2 a b => ?_⟩
    intro hw
    exact e ((H c' hc' hd w1 w2 a b).1 hw)

end

end MLC.Quadratic

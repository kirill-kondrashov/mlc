import Mlc.Foundations.FWindHolo
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Hurwitz's theorem

* `hurwitz_disc`: if analytic functions `F n` converge uniformly on the circle `|z - c| = R` to a
  function `f` analytic on the closed disc and zero-free on the circle, then eventually `F n` and
  `f` have the same number of zeros in the disc, counted with multiplicity (Rouché);
* `hurwitz_ne_zero`: a locally uniform limit of zero-free holomorphic functions on a connected
  open set is either identically zero or zero-free;
* `hurwitz_injOn`: a locally uniform limit of injective holomorphic functions on a connected open
  set is either injective or constant.

References: Ahlfors, *Complex analysis*, §5.5.1; Conway, *Functions of one complex variable I*,
VII.2.5 and VII.2.6.
-/

open Complex Set Topology Metric Filter
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- A zero of an analytic function, at which it does not vanish identically, has positive
order (positive divisor). -/
theorem divisor_pos_of_eq_zero {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) {z : ℂ}
    (hz : z ∈ U) (h0 : f z = 0) (hnt : meromorphicOrderAt f z ≠ ⊤) :
    0 < MeromorphicOn.divisor f U z := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hz, (hf z hz).meromorphicOrderAt_eq]
  rw [(hf z hz).meromorphicOrderAt_eq] at hnt
  have hm0 : analyticOrderAt f z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hf z hz, h0⟩
  have hmt : analyticOrderAt f z ≠ ⊤ := by
    intro h; rw [h] at hnt; exact hnt rfl
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hmt
  rw [← hk] at hm0 ⊢
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hm0; exact absurd rfl hm0
    · exact h
  simp only [ENat.map_coe, WithTop.untop₀_coe]
  exact_mod_cast hk0

/-- **Hurwitz's theorem on a disc.** -/
theorem hurwitz_disc {ι : Type*} {φ : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hF : ∀ n, AnalyticOnNhd ℂ (F n) (closedBall c R))
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hS : ∀ z ∈ sphere c R, f z ≠ 0)
    (hconv : TendstoUniformlyOn F f φ (sphere c R)) :
    ∀ᶠ n in φ, ∑ᶠ z, MeromorphicOn.divisor (F n) (closedBall c R) z =
      ∑ᶠ z, MeromorphicOn.divisor f (closedBall c R) z := by
  have hne : (sphere c R).Nonempty := NormedSpace.sphere_nonempty.mpr hR.le
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere c R).exists_isMinOn hne
    ((hf.continuousOn.mono sphere_subset_closedBall).norm)
  have hδ : 0 < ‖f z₀‖ := norm_pos_iff.mpr (hS z₀ hz₀)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv _ hδ] with n hn
  refine rouche_disc hR (hF n) hf (fun z hz => ?_)
  have h1 := hn z hz
  rw [dist_eq_norm, norm_sub_rev] at h1
  exact h1.trans_le (hmin hz)

/-- The number of zeros of a zero-free analytic function on a disc is `0`. -/
theorem finsum_divisor_eq_zero_of_ne_zero {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hg0 : ∀ z ∈ closedBall c R, g z ≠ 0) :
    ∑ᶠ z, MeromorphicOn.divisor g (closedBall c R) z = 0 := by
  have hmem : ∀ t, circleLoop c R 1 t ∈ closedBall c R := fun t => by
    rw [mem_closedBall, dist_eq_norm, norm_circleLoop_sub, abs_of_pos hR]
  let γ : C(𝕀, ℂ) := ⟨fun t => g (circleLoop c R 1 t),
    hg.continuousOn.comp_continuous (circleLoop c R 1).continuous hmem⟩
  rw [← argument_principle_disc hR hg (fun z hz => hg0 z (sphere_subset_closedBall hz)) γ
    (fun t => rfl)]
  rw [windingNumber_of_factor hR ∅ (fun _ => 0) (by simp) hg.continuousOn hg0 γ
    (fun t => by simp [γ])]
  simp

/-- **Hurwitz's theorem**: a locally uniform limit of zero-free holomorphic functions on a
connected open set is identically zero or zero-free. -/
theorem hurwitz_ne_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hF0 : ∀ n, ∀ z ∈ U, F n z ≠ 0) (hconv : TendstoLocallyUniformlyOn F f atTop U) :
    (∀ z ∈ U, f z = 0) ∨ (∀ z ∈ U, f z ≠ 0) := by
  have hfd : DifferentiableOn ℂ f U :=
    hconv.differentiableOn (Eventually.of_forall hF) hU
  have hfa : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨z₁, hz₁, hfz₁⟩, ⟨z₀, hz₀, hfz₀⟩⟩ := hcon
  rcases (hfa z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact hfz₁ (hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀ h hz₁)
  -- a small circle around `z₀` without zeros of `f`
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨ε', hε', hε'U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set R := min ε ε' / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRε : R < ε := by have := min_le_left ε ε'; linarith
  have hRε' : R < ε' := by have := min_le_right ε ε'; linarith
  have hBU : closedBall z₀ R ⊆ U := (closedBall_subset_ball hRε').trans hε'U
  have hFa : ∀ n, AnalyticOnNhd ℂ (F n) (closedBall z₀ R) := fun n =>
    ((hF n).analyticOnNhd hU).mono hBU
  have hS : ∀ z ∈ sphere z₀ R, f z ≠ 0 := fun z hz => by
    refine hεf (?_ : dist z z₀ < ε) (?_ : z ≠ z₀)
    · rw [mem_sphere] at hz; linarith
    · intro h; rw [h, mem_sphere, dist_self] at hz; linarith
  have hunif : TendstoUniformlyOn F f atTop (sphere z₀ R) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv _
      (sphere_subset_closedBall.trans hBU) (isCompact_sphere z₀ R)
  obtain ⟨n, hn⟩ := (hurwitz_disc hR hFa (hfa.mono hBU) hS hunif).exists
  rw [finsum_divisor_eq_zero_of_ne_zero hR (hFa n) (fun z hz => hF0 n z (hBU hz))] at hn
  -- but `f` has a zero of positive order at `z₀`
  have hnt : meromorphicOrderAt f z₀ ≠ ⊤ := by
    intro htop
    have h1 := meromorphicOrderAt_eq_top_iff.mp htop
    have h2 : ∀ᶠ z in 𝓝[≠] z₀, False := (h1.and h).mono fun z hz => hz.2 hz.1
    exact (NormedField.nhdsNE_neBot z₀).ne (eventually_false_iff_eq_bot.mp h2)
  have hpos := divisor_pos_of_eq_zero (hfa.mono hBU) (mem_closedBall_self hR.le) hfz₀ hnt
  have hfin := (MeromorphicOn.divisor f (closedBall z₀ R)).finiteSupport
    (isCompact_closedBall z₀ R)
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (by simp)] at hn
  have hle := Finset.single_le_sum (f := fun z => MeromorphicOn.divisor f (closedBall z₀ R) z)
    (fun z _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hfa.mono hBU) z)
    (show z₀ ∈ hfin.toFinset by simpa using hpos.ne')
  simp only at hle
  linarith

/-- **Hurwitz's theorem for injective functions**: a locally uniform limit of injective
holomorphic functions on a connected open set is injective or constant. -/
theorem hurwitz_injOn {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hinj : ∀ n, InjOn (F n) U) (hconv : TendstoLocallyUniformlyOn F f atTop U) :
    InjOn f U ∨ ∃ a, ∀ z ∈ U, f z = a := by
  have hfa : AnalyticOnNhd ℂ f U :=
    (hconv.differentiableOn (Eventually.of_forall hF) hU).analyticOnNhd hU
  by_contra hcon
  push_neg at hcon
  obtain ⟨hni, hnc⟩ := hcon
  obtain ⟨z₁, hz₁, z₂, hz₂, hf12, h12⟩ : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ = f z₂ ∧ z₁ ≠ z₂ := by
    simp only [InjOn, not_forall] at hni
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hni
    exact ⟨a, ha, b, hb, hab, hne⟩
  -- a disc around `z₂` inside `U` avoiding `z₁`
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU z₂ hz₂
  set r := min ε (dist z₁ z₂) with hr
  have hr0 : 0 < r := lt_min hε (dist_pos.mpr h12)
  have hV : ball z₂ r ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hεU
  have hz₁V : z₁ ∉ ball z₂ r := fun h => by
    rw [mem_ball] at h; have := min_le_right ε (dist z₁ z₂); linarith
  let G : ℕ → ℂ → ℂ := fun n z => F n z - F n z₁
  have hG : ∀ n, DifferentiableOn ℂ (G n) (ball z₂ r) := fun n =>
    ((hF n).mono hV).sub_const _
  have hG0 : ∀ n, ∀ z ∈ ball z₂ r, G n z ≠ 0 := fun n z hz h =>
    hz₁V ((hinj n (hV hz) hz₁ (sub_eq_zero.mp h)) ▸ hz)
  have hGconv : TendstoLocallyUniformlyOn G (fun z => f z - f z₁) atTop (ball z₂ r) :=
    (hconv.mono hV).fun_sub ((hconv.tendsto_at hz₁).tendstoUniformlyOn_const _
      |>.tendstoLocallyUniformlyOn)
  rcases hurwitz_ne_zero isOpen_ball (convex_ball z₂ r).isPreconnected hG hG0 hGconv with h | h
  · -- `f` is constant near `z₂`, hence on `U`
    have hev : f =ᶠ[𝓝 z₂] fun _ => f z₁ := by
      filter_upwards [ball_mem_nhds z₂ hr0] with z hz
      exact sub_eq_zero.mp (h z hz)
    obtain ⟨z, hz, hfz⟩ := hnc (f z₁)
    exact hfz (hfa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hz₂ hev hz)
  · exact h z₂ (mem_ball_self hr0) (by rw [hf12, sub_self])

end MLC.Foundations.Wind

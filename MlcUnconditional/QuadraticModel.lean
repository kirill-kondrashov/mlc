import MlcUnconditional.StraighteningLevel
import Mlc.Research.Wave.WDYFinite
import Mlc.Foundations.FRiemAut
import Mlc.Foundations.FRiemLog

/-!
# Straightening of quadratic-like maps

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* `not_three`, `order_critical`: the fibres of a quadratic-like map, from its degree.
* **`exists_square_root`**: a quadratic-like map `g` with a critical point `p` is `t ↦ t²` in conformal coordinates of its domain and its range. The formula of Riemann and Hurwitz is not used: the square root of `u ∘ g` is proper of degree one.
* **`exists_hybrid`**: so `g` is conjugate to `z² + c` near its filled Julia set by a quasiconformal map of the plane; the coefficient is `0` on this set. The conjugacy holds on a set that is mapped onto a neighbourhood of `{G_c < t₀}`. The bound of the coefficient and `t₀` depend only on the size `ρ` of the domain in the Riemann coordinate of the range.
-/

open Set Filter Topology Metric
open MLC.Foundations.Riem MLC.Research.WDY NoWanderingDomains MLC.Quadratic

namespace MLC.Qc

/-- One point of a fibre and the rest. -/
theorem finsum_split {T : Set ℂ} {o : ℂ → ℕ∞} (hfin : (T ∩ Function.support o).Finite) {z : ℂ} (hz : z ∈ T) : ∑ᶠ x ∈ T, o x = o z + ∑ᶠ x ∈ T \ {z}, o x := by
  conv_lhs => rw [← Set.insert_sdiff_self_of_mem hz]
  exact finsum_mem_insert' o (by simp) (hfin.subset (Set.inter_subset_inter_left _ Set.sdiff_subset))

variable (g : QuadraticLike)

/-- The points of a fibre. -/
def fib (w : ℂ) : Set ℂ := {z | z ∈ g.dom ∧ g.toFun z = w}

theorem fiber_finite {w : ℂ} (hw : w ∈ g.cod) : (fib g w ∩ Function.support fun z => analyticOrderAt (fun x => g.toFun x - w) z).Finite := by
  have h := g.degree w hw
  have hne : fiberMult g.toFun g.dom w ≠ 0 := by rw [h]; norm_num
  unfold fiberMult at hne
  have h1 := hasFiniteSupport_of_finsum_ne_zero (by rwa [finsum_mem_def] at hne)
  have h1' : (Function.support ((fib g w).indicator fun z => analyticOrderAt (fun x => g.toFun x - w) z)).Finite := h1
  rwa [Set.support_indicator] at h1'

theorem one_le_order {w z : ℂ} (hz : z ∈ fib g w) : 1 ≤ analyticOrderAt (fun x => g.toFun x - w) z := by
  rw [Order.one_le_iff_ne_zero, analyticOrderAt_ne_zero]
  exact ⟨(g.analyticAt hz.1).sub analyticAt_const, by rw [hz.2, sub_self]⟩

/-- A fibre has at most two points. -/
theorem not_three {w z₁ z₂ z₃ : ℂ} (hw : w ∈ g.cod) (h1 : z₁ ∈ fib g w) (h2 : z₂ ∈ fib g w) (h3 : z₃ ∈ fib g w) (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) : False := by
  have h := g.degree w hw
  have hf := fiber_finite g hw
  unfold fiberMult at h
  change ∑ᶠ z ∈ fib g w, _ = _ at h
  rw [finsum_split hf h1, finsum_split (hf.subset (inter_subset_inter_left _ sdiff_subset)) ⟨h2, h12.symm⟩, finsum_split (hf.subset (inter_subset_inter_left _ (sdiff_subset.trans sdiff_subset))) ⟨⟨h3, h13.symm⟩, h23.symm⟩] at h
  have : (3 : ℕ∞) ≤ 2 := by
    calc (3 : ℕ∞) = 1 + (1 + (1 + 0)) := by norm_num
      _ ≤ _ := add_le_add (one_le_order g h1) (add_le_add (one_le_order g h2) (add_le_add (one_le_order g h3) zero_le))
      _ = _ := by exact_mod_cast h
  exact absurd this (by decide)

/-- At a critical point the order is `2`, and it is alone in its fibre. -/
theorem order_critical {p : ℂ} (hp : p ∈ g.dom) (hd : deriv g.toFun p = 0) : analyticOrderAt (fun x => g.toFun x - g.toFun p) p = 2 ∧ ∀ z ∈ g.dom, g.toFun z = g.toFun p → z = p := by
  have hw : g.toFun p ∈ g.cod := g.mapsTo hp
  have hpf : p ∈ fib g (g.toFun p) := ⟨hp, rfl⟩
  have h2 : 2 ≤ analyticOrderAt (fun x => g.toFun x - g.toFun p) p := by
    rw [← (g.analyticAt hp).analyticOrderAt_deriv_add_one]
    have : 1 ≤ analyticOrderAt (deriv g.toFun) p := by
      rw [Order.one_le_iff_ne_zero, analyticOrderAt_ne_zero]
      exact ⟨(g.analyticAt hp).deriv, hd⟩
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ := add_le_add_left this 1
  have h := g.degree _ hw
  have hf := fiber_finite g hw
  unfold fiberMult at h
  change ∑ᶠ z ∈ fib g (g.toFun p), _ = _ at h
  rw [finsum_split hf hpf] at h
  refine ⟨le_antisymm (le_self_add.trans h.le) h2, fun z hz hzp => ?_⟩
  by_contra hne
  rw [finsum_split (hf.subset (inter_subset_inter_left _ sdiff_subset)) ⟨⟨hz, hzp⟩, hne⟩] at h
  have : (3 : ℕ∞) ≤ 2 := by
    calc (3 : ℕ∞) = 2 + (1 + 0) := by norm_num
      _ ≤ _ := add_le_add h2 (add_le_add (one_le_order g ⟨hz, hzp⟩) zero_le)
      _ = _ := by exact_mod_cast h
  exact absurd this (by decide)

/-- **A quadratic-like map with a critical point is a square in conformal coordinates.** For a Riemann map `u` of the range with `u (g p) = 0` there is a Riemann map `h` of the domain with `h² = u ∘ g`. -/
theorem exists_square_root {p : ℂ} (hp : p ∈ g.dom) (hd : deriv g.toFun p = 0) {u : ℂ → ℂ} (hu : IsConformalOntoDisc g.cod u) (hup : u (g.toFun p) = 0) :
    ∃ h : ℂ → ℂ, IsConformalOntoDisc g.dom h ∧ h p = 0 ∧ ∀ z ∈ g.dom, h z ^ 2 = u (g.toFun z) := by
  classical
  obtain ⟨hud, hui, huB⟩ := hu
  obtain ⟨ho, honly⟩ := order_critical g hp hd
  have hU := g.isOpen_dom
  have hV := g.isOpen_cod
  have hw : g.toFun p ∈ g.cod := g.mapsTo hp
  set F : ℂ → ℂ := u ∘ g.toFun with hF
  have hFd : DifferentiableOn ℂ F g.dom := hud.comp g.differentiableOn g.mapsTo
  have hFm : ∀ z ∈ g.dom, F z ∈ ball (0 : ℂ) 1 := fun z hz => huB ▸ mem_image_of_mem u (g.mapsTo hz)
  have hF0 : ∀ z ∈ g.dom, F z = 0 → z = p := fun z hz e => honly z hz (hui (g.mapsTo hz) hw (by rw [hup]; exact e))
  have hua : AnalyticAt ℂ u (g.toFun p) := hud.analyticAt (hV.mem_nhds hw)
  have hu' : deriv u (g.toFun p) ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hud hV hui hw
  have hFa : AnalyticAt ℂ F p := hFd.analyticAt (hU.mem_nhds hp)
  have hoF : analyticOrderAt F p = (2 : ℕ) := by
    rw [hF, hua.analyticOrderAt_comp (g.analyticAt hp), ho]
    have := hua.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hup hu'
    rw [this]; norm_num
  obtain ⟨e, he, he0, hev⟩ := hFa.analyticOrderAt_eq_natCast.mp hoF
  -- divide by the square
  set F₂ : ℂ → ℂ := fun z => if z = p then e p else F z / (z - p) ^ 2 with hF₂
  have hF₂e : F₂ =ᶠ[𝓝 p] e := by
    filter_upwards [hev] with z hz
    by_cases h : z = p
    · simp only [hF₂, h, ite_true]
    · have : (z - p) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h)
      simp only [hF₂, ite_eq_right h, hz, smul_eq_mul]
      field_simp
  have hF₂d : DifferentiableOn ℂ F₂ g.dom := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h : z = p
    · rw [h]; exact he.differentiableAt.congr_of_eventuallyEq hF₂e
    · have h1 : DifferentiableAt ℂ (fun z => F z / (z - p) ^ 2) z :=
        (hFd.differentiableAt (hU.mem_nhds hz)).fun_div (by fun_prop) (pow_ne_zero 2 (sub_ne_zero.mpr h))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      simp only [hF₂, ite_eq_right hy]
  have hF₂0 : ∀ z ∈ g.dom, F₂ z ≠ 0 := fun z hz => by
    by_cases h : z = p
    · simp only [hF₂, h, ite_true]; exact he0
    · simp only [hF₂, ite_eq_right h]
      exact div_ne_zero (fun e => h (hF0 z hz e)) (pow_ne_zero 2 (sub_ne_zero.mpr h))
  have hsc : IsSimplyConnected g.dom := g.simplyConnected_dom
  obtain ⟨r, hr, hrs⟩ := exists_sqrt_of_isSimplyConnected hU hsc hF₂d hF₂0
  set h : ℂ → ℂ := fun z => (z - p) * r z with hh
  have hhd : DifferentiableOn ℂ h g.dom := (by fun_prop : DifferentiableOn ℂ (fun z => z - p) g.dom).mul hr
  have hh0 : h p = 0 := by simp [hh]
  have hsq : ∀ z ∈ g.dom, h z ^ 2 = F z := fun z hz => by
    simp only [hh, mul_pow, hrs z hz]
    by_cases e : z = p
    · rw [e]; simp [hF, hup]
    · simp only [hF₂, ite_eq_right e]
      exact mul_div_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr e))
  have hhm : ∀ z ∈ g.dom, h z ∈ ball (0 : ℂ) 1 := fun z hz => by
    have h1 := hFm z hz
    rw [← hsq z hz, mem_ball_zero_iff, norm_pow] at h1
    rw [mem_ball_zero_iff]
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  -- the image is open and closed in the disc
  have hopen : IsOpen (h '' g.dom) := by
    rcases (hhd.analyticOnNhd hU).is_constant_or_isOpen g.isConnected_dom.isPreconnected with ⟨c, hc⟩ | ho
    · exfalso
      -- a constant square has order `⊤`
      have : F =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hp] with z hz
        rw [← hsq z hz, hc z hz, ← hc p hp, hh0]; ring
      rw [analyticOrderAt_congr this] at hoF
      have h3 : analyticOrderAt (fun _ : ℂ => (0 : ℂ)) p = ⊤ := analyticOrderAt_zero
      rw [h3] at hoF
      exact ENat.top_ne_natCast _ hoF
    · exact ho g.dom subset_rfl hU
  have hclosed : closure (h '' g.dom) ∩ ball (0 : ℂ) 1 ⊆ h '' g.dom := by
    rintro w ⟨hw1, hw2⟩
    rw [mem_ball_zero_iff] at hw2
    obtain ⟨t, ht1, ht2⟩ := exists_between hw2
    have ht0 : 0 ≤ t := (norm_nonneg w).trans ht1.le
    set v := Function.invFunOn u g.cod with hv
    have hvd : ContinuousOn v (ball 0 1) := by rw [← huB]; exact (hud.invFunOn hV hui).continuousOn
    have hK : IsCompact (v '' closedBall 0 (t ^ 2)) := (isCompact_closedBall _ _).image_of_continuousOn (hvd.mono (closedBall_subset_ball (by nlinarith)))
    have hKV : v '' closedBall 0 (t ^ 2) ⊆ g.cod := by
      rintro _ ⟨x, hx, rfl⟩
      exact Function.invFunOn_mem (huB.symm ▸ closedBall_subset_ball (by nlinarith) hx : x ∈ u '' g.cod)
    have hC := (g.proper _ hKV hK).image_of_continuousOn (hhd.continuousOn.mono inter_subset_left)
    have hsub : h '' g.dom ∩ ball 0 t ⊆ h '' (g.dom ∩ g.toFun ⁻¹' (v '' closedBall 0 (t ^ 2))) := by
      rintro _ ⟨⟨z, hz, rfl⟩, h2⟩
      refine ⟨z, ⟨hz, F z, ?_, hui.leftInvOn_invFunOn (g.mapsTo hz)⟩, rfl⟩
      rw [mem_closedBall_zero_iff, ← hsq z hz, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp h2).le 2
    have h3 : w ∈ closure (h '' g.dom ∩ ball 0 t) := by
      rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨mem_ball_zero_iff.mpr ht1, hw1⟩
    exact image_mono inter_subset_left (hC.isClosed.closure_subset_iff.mpr hsub h3)
  have himg : h '' g.dom = ball 0 1 := by
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hhm z hz) ?_
    exact (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hopen ⟨0, mem_ball_self one_pos, p, hp, hh0⟩ hclosed
  have hz0 : ∀ z ∈ g.dom, h z = 0 → z = p := fun z hz e => hF0 z hz (by rw [← hsq z hz, e]; ring)
  refine ⟨h, ⟨hhd, fun z₁ h1 z₂ h2 e => ?_, himg⟩, hh0, hsq⟩
  by_contra hne
  by_cases h10 : h z₁ = 0
  · exact hne ((hz0 _ h1 h10).trans (hz0 _ h2 (e ▸ h10)).symm)
  · obtain ⟨z₃, h3, e3⟩ : -h z₁ ∈ h '' g.dom := by
      rw [himg, mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp (hhm z₁ h1)
    have hn3 : h z₁ ≠ -h z₁ := fun e' => h10 (by linear_combination (1 / 2 : ℂ) * e')
    have hg : ∀ z ∈ g.dom, h z ^ 2 = h z₁ ^ 2 → z ∈ fib g (g.toFun z₁) := fun z hz e' =>
      ⟨hz, hui (g.mapsTo hz) (g.mapsTo h1) (by change F z = F z₁; rw [← hsq z hz, ← hsq z₁ h1, e'])⟩
    exact not_three g (g.mapsTo h1) (hg z₁ h1 rfl) (hg z₂ h2 (by rw [e])) (hg z₃ h3 (by rw [e3]; ring)) hne
      (fun e' => hn3 (by rw [← e3, ← e'])) (fun e' => hn3 (by rw [← e3, ← e', ← e]))

/-- **The straightening theorem for quadratic-like maps.** `u` is the Riemann map of the range with `u (g p) = 0`, `p` the critical point, in the filled Julia set, and the domain is in `|u| < ρ`. The conjugacy `W ∘ u` holds on a neighbourhood `D` of the filled Julia set, and `D` is mapped to a set that contains `{G_c < t₀}`.
The bound `k` of the coefficient and `t₀` depend only on `ρ`. -/
theorem exists_hybrid {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ∃ k t₀ : ℝ, k < 1 ∧ 0 < t₀ ∧ ∀ (g : QuadraticLike) (p : ℂ) (u : ℂ → ℂ), p ∈ g.filled → deriv g.toFun p = 0 → IsConformalOntoDisc g.cod u → u (g.toFun p) = 0 → (∀ z ∈ g.dom, ‖u z‖ < ρ) →
    ∃ (W : ℂ → ℂ) (b : BeltramiCoeff) (c : ℂ) (D : Set ℂ), c ∈ MandelbrotSet ∧ IsQCAnalytic W b ∧ (∀ z, ‖b.μ z‖ ≤ k) ∧ W (u p) = 0 ∧ (∀ z ∈ g.filled, b.μ (u z) = 0) ∧ (∀ z ∈ g.cod, z ∈ g.filled ↔ W (u z) ∈ K c) ∧
      IsOpen D ∧ D ⊆ g.dom ∧ g.filled ⊆ D ∧ (∀ z ∈ D, W (u (g.toFun z)) = fc c (W (u z))) ∧ {w | green_function c w < t₀} ⊆ (W ∘ u) '' D := by
  set s : ℝ := √((1 + ρ) / 2) with hs
  have hs2 : s ^ 2 = (1 + ρ) / 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : s < 1 := by rw [hs, Real.sqrt_lt' one_pos]; linarith
  have hρs : ρ < s ^ 2 := by rw [hs2]; linarith
  obtain ⟨k, hk, H⟩ := exists_straightening hρ0 hs0 hs1 hρs
  obtain ⟨t₀, ht₀, HL⟩ := exists_level hρ0 hρs hk
  refine ⟨k, t₀, hk, ht₀, fun g p u hpf hd hu hup hρ => ?_⟩
  have hp : p ∈ g.dom := hpf.1
  obtain ⟨h, ⟨hhd, hhi, hhB⟩, hh0, hsq⟩ := exists_square_root g hp hd hu hup
  obtain ⟨hud, hui, huB⟩ := hu
  set ψ := Function.invFunOn h g.dom with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := by rw [← hhB]; exact hhd.invFunOn g.isOpen_dom hhi
  have hψm : MapsTo ψ (ball 0 1) g.dom := fun t ht => Function.invFunOn_mem (hhB.symm ▸ ht : t ∈ h '' g.dom)
  have hhψ : ∀ t ∈ ball (0 : ℂ) 1, h (ψ t) = t := fun t ht => Function.invFunOn_eq (hhB.symm ▸ ht : t ∈ h '' g.dom)
  have hψh : ∀ z ∈ g.dom, ψ (h z) = z := fun z hz => hhi.leftInvOn_invFunOn hz
  have hhm : ∀ z ∈ g.dom, h z ∈ ball (0 : ℂ) 1 := fun z hz => hhB ▸ mem_image_of_mem h hz
  have hmh : ∀ z ∈ g.dom, (u ∘ ψ) (h z) = u z := fun z hz => by rw [Function.comp_apply, hψh z hz]
  obtain ⟨W, b, c, hW, hb, hW0, hconj, hb0, ⟨Q, hQ, hesc⟩, hfill⟩ := H (u ∘ ψ) (hud.comp hψd (hψm.mono_right g.dom_subset_cod)) (fun a ha b hb e => by
      have := hui (g.dom_subset_cod (hψm ha)) (g.dom_subset_cod (hψm hb)) e
      rw [← hhψ a ha, this, hhψ b hb]) (fun t ht => mem_ball_zero_iff.mpr (hρ _ (hψm ht)))
  have hW0' : W (u p) = 0 := by rw [← hW0, ← hh0, hmh p hp]
  -- the points that stay
  have hstay : ∀ z ∈ g.cod, z ∈ g.filled ↔ ∃ t : ℕ → ℂ, (u ∘ ψ) (t 0) = u z ∧ ∀ n, ‖t n‖ < 1 ∧ (u ∘ ψ) (t (n + 1)) = t n ^ 2 := by
    intro z hz
    rw [PolynomialLike.mem_filled_iff]
    constructor
    · intro hf
      refine ⟨fun n => h (g.toFun^[n] z), hmh _ (hf 0), fun n => ⟨mem_ball_zero_iff.mp (hhm _ (hf n)), ?_⟩⟩
      rw [hmh _ (hf (n + 1)), hsq _ (hf n), Function.iterate_succ_apply']
    · rintro ⟨t, h0, ht⟩
      have hm : ∀ n, t n ∈ ball (0 : ℂ) 1 := fun n => mem_ball_zero_iff.mpr (ht n).1
      have key : ∀ n, g.toFun^[n] z = ψ (t n) := by
        intro n
        induction n with
        | zero => exact (hui (g.dom_subset_cod (hψm (hm 0))) hz h0).symm
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          refine hui (g.mapsTo (hψm (hm n))) (g.dom_subset_cod (hψm (hm (n + 1)))) ?_
          rw [← hsq _ (hψm (hm n)), hhψ _ (hm n)]
          exact (ht n).2.symm
      exact fun n => key n ▸ hψm (hm n)
  have hKf : ∀ z ∈ g.cod, z ∈ g.filled ↔ W (u z) ∈ K c := fun z hz => (hstay z hz).trans (hfill _)
  have hcM : c ∈ MandelbrotSet := by
    have h1 := (hKf p (g.dom_subset_cod hp)).mp hpf
    rw [hW0'] at h1
    exact h1
  have himg : u ∘ ψ '' ball 0 s = u '' (g.dom ∩ h ⁻¹' ball 0 s) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht1 : t ∈ ball (0 : ℂ) 1 := ball_subset_ball hs1.le ht
      exact ⟨ψ t, ⟨hψm ht1, by rw [mem_preimage, hhψ t ht1]; exact ht⟩, rfl⟩
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨h z, hz2, hmh z hz1⟩
  refine ⟨W, b, c, g.dom ∩ h ⁻¹' ball 0 s, hcM, hW, hb, hW0', fun z hz => hb0 _ ((hstay z (g.dom_subset_cod hz.1)).mp hz), hKf, hhd.continuousOn.isOpen_inter_preimage g.isOpen_dom isOpen_ball, inter_subset_left, fun z hz => ⟨hz.1, ?_⟩, fun z hz => ?_, fun w hw => ?_⟩
  · have h1 := hρ _ (hz.2 1)
    rw [Function.iterate_one, ← hsq z hz.1, norm_pow] at h1
    exact mem_ball_zero_iff.mpr (lt_of_pow_lt_pow_left₀ 2 hs0.le (h1.trans hρs))
  · have h1 := hconj (h z) (mem_ball_zero_iff.mp hz.2).le
    rw [hsq z hz.1, hmh z hz.1] at h1
    exact h1
  · obtain ⟨x, hx, hxw⟩ := HL (u ∘ ψ '' ball 0 s) W Q b c ((u ∘ ψ) 0) hcM hW hb (hρ _ (hψm (mem_ball_self one_pos))).le hW0 hQ hesc (fun z hz => by
      obtain ⟨t, h0, ht⟩ := (hfill z).mpr hz
      rw [← h0]
      exact (hρ _ (hψm (mem_ball_zero_iff.mpr (ht 0).1))).le) w hw
    rw [himg] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, hz, hxw⟩

end MLC.Qc

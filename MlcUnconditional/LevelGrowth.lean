import MlcUnconditional.QuadraticModel
import MlcUnconditional.EnergyTransport
import Mlc.Research.RenormalizationPeriod
import Mlc.FilledJuliaConnected

/-!
# The energies grow at most exponentially with the level

For stage 9 of `docs/plans/bounded_satellites.md` (Proposition 2.7 of Dudko and Lyubich, in the language of cut-off functions). No code of Kurik, no result of Jaswal.

* `Thick c p V τ E`: `V` is a thickening for the period `p` of `c` (see `RenormalizationPeriod.lean`), below the level `τ` of the Green function, with a cut-off function of energy less than `E` between the small Julia set and `V`.
* `isPreconnected_filled`: the filled Julia set of a quadratic-like map whose critical point does not escape is connected.
* `Thick.pull`: the pull-back by the return map halves the level and doubles the energy.
* `IsConj.comp_eq`, **`exists_step`**: a thickening for the straightening `c'` of the first level gives one for `c`, and the energy grows by a factor that depends only on the modulus of the first level.
* **`exists_growth`**: on a set of parameters that have first levels with one bound and that is closed under straightening, the energy at the `n`-th level is at most `Δⁿ E₀`.

That the infinitely renormalizable parameters of bounded type are in such a set is not proved here.
-/

open Set Filter Topology Metric NoWanderingDomains MeasureTheory
open MLC.Quadratic MLC.Research.WDY MLC.Foundations.Riem
open scoped ENNReal

namespace MLC.Qc

/-- The component of `0` in the preimage of `V` under `f_c^p`. -/
noncomputable def comp (c : ℂ) (p : ℕ) (V : Set ℂ) : Set ℂ := connectedComponentIn ((fc c)^[p] ⁻¹' V) 0

/-- The points whose orbit under `f_c^p` stays in this component. -/
def stay (c : ℂ) (p : ℕ) (V : Set ℂ) : Set ℂ := {z | ∀ k, (fc c)^[p * k] z ∈ comp c p V}

/-- `V` is a thickening for the period `p`, below the level `τ`, with a cut-off function of energy less than `E`. -/
structure Thick (c : ℂ) (p : ℕ) (V : Set ℂ) (τ : ℝ) (E : ℝ≥0∞) : Prop where
  open' : IsOpen V
  simply : IsSimplyConnected V
  bounded : Bornology.IsBounded V
  crit : ∀ j, 0 < j → j < p → (fc c)^[j] 0 ∉ V
  closure_subset : closure (comp c p V) ⊆ V
  zero_mem : (0 : ℂ) ∈ stay c p V
  level : ∀ z ∈ V, green_function c z < τ
  cap : CapLt (stay c p V) V E

variable {c : ℂ} {p : ℕ} {V : Set ℂ} {τ : ℝ} {E : ℝ≥0∞}

theorem comp_subset (c : ℂ) (p : ℕ) (V : Set ℂ) : comp c p V ⊆ (fc c)^[p] ⁻¹' V := connectedComponentIn_subset _ _

/-- A limit point of the component at which the iterate is still in `V` is in the component. -/
theorem mem_comp_of_closure {z : ℂ} (h0 : (0 : ℂ) ∈ comp c p V) (hz : z ∈ closure (comp c p V)) (hzV : (fc c)^[p] z ∈ V) : z ∈ comp c p V := by
  have h1 : IsPreconnected (insert z (comp c p V)) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ h0) (insert_subset hzV (comp_subset c p V)) (mem_insert _ _)

/-- The quadratic-like map of a thickening. -/
theorem Thick.exists_quadraticLike (h : Thick c p V τ E) (hp : 1 ≤ p) : ∃ g : QuadraticLike, g.dom = comp c p V ∧ g.cod = V ∧ g.toFun = (fc c)^[p] ∧ g.filled = stay c p V ∧ deriv g.toFun 0 = 0 := by
  have h0 : (0 : ℂ) ∈ comp c p V := h.zero_mem 0
  obtain ⟨g, h1, h2, h3⟩ := MLC.Quadratic.exists_quadraticLike hp h.open' h.simply h.bounded h.crit (comp_subset c p V h0) h.closure_subset
  refine ⟨g, h1, h2, h3, ?_, ?_⟩
  · ext z
    rw [PolynomialLike.mem_filled_iff, h1, h3]
    simp only [← Function.iterate_mul]
    rfl
  · rw [h3, deriv_iterate_fc_eq_zero_iff]
    exact ⟨0, by omega, rfl⟩

/-- The domain is compactly in the range, also in the Riemann coordinate. -/
theorem exists_radius (g : QuadraticLike) {u : ℂ → ℂ} (hu : IsConformalOntoDisc g.cod u) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z ∈ g.dom, ‖u z‖ < ρ := by
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hK : IsCompact (u '' closure g.dom) := g.isCompact_closure_dom.image_of_continuousOn (hu1.continuousOn.mono g.closure_dom_subset)
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ((g.dom_nonempty.mono subset_closure).image u) continuous_norm.continuousOn
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp (hu3 ▸ image_mono g.closure_dom_subset hx)
  refine ⟨(1 + ‖x‖) / 2, by positivity, by linarith, fun z hz => ?_⟩
  have : ‖u z‖ ≤ ‖x‖ := hmax (mem_image_of_mem u (subset_closure hz))
  linarith

/-- **The filled Julia set is connected**, by the straightening theorem. -/
theorem isPreconnected_filled (g : QuadraticLike) {q : ℂ} (hq : q ∈ g.filled) (hd : deriv g.toFun q = 0) (hb : g.cod ≠ univ) : IsPreconnected g.filled := by
  have hqc : g.toFun q ∈ g.cod := g.mapsTo hq.1
  obtain ⟨u, hu1, hu2, hu3, hu4, -⟩ := riemann_mapping g.isOpen_cod g.simplyConnected_cod hb hqc
  have hu : IsConformalOntoDisc g.cod u := ⟨hu1, hu2, hu3⟩
  obtain ⟨ρ, h0, h1, hρ⟩ := exists_radius g hu
  obtain ⟨k, t₀, -, ht₀, H⟩ := exists_hybrid h0 h1
  obtain ⟨W, b, c, D, hc, hW, -, -, -, hKf, -, hDd, -, -, hDt⟩ := H g q u hq hd hu hu4 hρ
  have hsub : K c ⊆ (W ∘ u) '' D := fun w hw => hDt (show green_function c w < t₀ by rw [(green_function_eq_zero_iff_mem_K c w).mpr hw]; exact ht₀)
  set v := Function.invFunOn u g.cod with hv
  have hvu : ∀ z ∈ g.cod, v (u z) = z := fun z hz => hu2.leftInvOn_invFunOn hz
  have hvc : ContinuousOn v (ball 0 1) := by rw [← hu3]; exact (hu1.invFunOn g.isOpen_cod hu2).continuousOn
  have hWK : W ⁻¹' K c ⊆ ball 0 1 := fun x hx => by
    obtain ⟨z, hz, e⟩ := hsub hx
    rw [← hW.1.1.injective e, ← hu3]
    exact mem_image_of_mem u (g.dom_subset_cod (hDd hz))
  have hcon : IsPreconnected (W ⁻¹' K c) := (hW.1.1.homeomorph W).isPreconnected_preimage.mpr (filled_julia_set_connected_proved hc).isPreconnected
  have e : g.filled = v '' (W ⁻¹' K c) := by
    ext z
    constructor
    · intro hz
      have hz' := g.dom_subset_cod hz.1
      exact ⟨u z, (hKf z hz').mp hz, hvu z hz'⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ : x ∈ u '' g.cod := by rw [hu3]; exact hWK hx
      rw [hvu z hz]
      exact (hKf z hz).mpr hx
  rw [e]
  exact hcon.image _ (hvc.mono hWK)

/-- A set without three points has at most two. -/
theorem encard_le_two {S : Set ℂ} (h : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a ≠ b → a ≠ d → b ≠ d → False) : S.encard ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · by_cases h1 : ∃ b ∈ S, a ≠ b
    · obtain ⟨b, hb, hab⟩ := h1
      refine (encard_le_encard (t := {a, b}) fun d hd => ?_).trans (encard_pair hab).le
      by_contra hn
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
      exact h a ha b hb d hd hab (Ne.symm hn.1) (Ne.symm hn.2)
    · push Not at h1
      refine (encard_le_encard (t := {a}) fun d hd => (h1 d hd).symm).trans ?_
      rw [encard_singleton]; exact one_le_two

/-- **One pull-back**: the level is halved, the energy is doubled. -/
theorem Thick.pull (h : Thick c p V τ E) (hp : 1 ≤ p) : Thick c p (comp c p V) (τ / 2) (2 * E) := by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := h.exists_quadraticLike hp
  have hgc : g.cod ≠ univ := by rw [h2]; exact fun e => NormedSpace.unbounded_univ ℂ ℂ (e ▸ h.bounded)
  have h0f : (0 : ℂ) ∈ g.filled := by rw [h4]; exact h.zero_mem
  have hFc : IsPreconnected (stay c p V) := h4 ▸ isPreconnected_filled g h0f h5 hgc
  set U := comp c p V with hU
  have h0 : (0 : ℂ) ∈ U := h.zero_mem 0
  have hUV : U ⊆ V := subset_closure.trans h.closure_subset
  have hUo : IsOpen U := h1 ▸ g.isOpen_dom
  have hd : Differentiable ℂ ((fc c)^[p]) := (MLC.Quadratic.differentiable_fc c).iterate p
  have hstep : ∀ z ∈ stay c p V, (fc c)^[p] z ∈ stay c p V := fun z hz k => by
    rw [← Function.iterate_add_apply, show p * k + p = p * (k + 1) by ring]
    exact hz (k + 1)
  have hFU : stay c p V ⊆ U := fun z hz => hz 0
  have hU'U : comp c p U ⊆ U := isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hFU (hstep 0 h.zero_mem))) ((comp_subset c p U).trans (preimage_mono hUV))
  have hFU' : stay c p V ⊆ comp c p U := hFc.subset_connectedComponentIn h.zero_mem fun z hz => hFU (hstep z hz)
  have hcl : closure (comp c p U) ⊆ U := fun z hz => by
    have hz1 : z ∈ closure U := closure_mono hU'U hz
    refine mem_comp_of_closure h0 hz1 (h.closure_subset ?_)
    exact map_mem_closure hd.continuous hz fun y hy => comp_subset c p U hy
  refine ⟨hUo, h1 ▸ g.simplyConnected_dom, h.bounded.subset hUV, fun j h1 h2 h3 => h.crit j h1 h2 (hUV h3), hcl, fun k => hFU' fun i => ?_, fun z hz => ?_, ?_⟩
  · rw [← Function.iterate_add_apply, ← mul_add]
    exact h.zero_mem _
  · have h6 := h.level _ (comp_subset c p V hz)
    rw [green_iterate] at h6
    have h7 : (2 : ℝ) ≤ 2 ^ p := by calc (2 : ℝ) = 2 ^ 1 := by norm_num
                                      _ ≤ 2 ^ p := pow_le_pow_right₀ one_le_two hp
    have h8 := green_function_nonneg c z
    rw [lt_div_iff₀ two_pos]
    nlinarith
  · obtain ⟨v, hv, hvc, hv01, hvK, hvO, hE⟩ := h.cap
    have hK : IsCompact (U ∩ (fc c)^[p] ⁻¹' tsupport v) := by
      have := g.proper _ (h2.symm ▸ hvO) hvc.isCompact
      rwa [h1, h3] at this
    have hts := Covering.tsupport_pull_subset hK
    refine ⟨Covering.pull U ((fc c)^[p]) v, Covering.contDiff_pull hUo hd.differentiableOn hv hK, hK.of_isClosed_subset (isClosed_tsupport _) hts, fun z => ?_, ?_, hts.trans inter_subset_left, ?_⟩
    · by_cases h' : z ∈ U
      · rw [Covering.pull_of_mem h']; exact hv01 _
      · rw [Covering.pull, indicator_of_notMem h']; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨N, hN, hKN, hN1⟩ := eventually_nhdsSet_iff_exists.mp hvK
      refine eventually_nhdsSet_iff_exists.mpr ⟨U ∩ (fc c)^[p] ⁻¹' N, hUo.inter (hN.preimage hd.continuous), fun z hz => ⟨hU'U (hz 0), hKN ?_⟩, fun z hz => ?_⟩
      · exact fun k => by
          rw [← Function.iterate_add_apply, show p * k + p = p * (k + 1) by ring]
          exact hU'U (hz (k + 1))
      · rw [Covering.pull_of_mem hz.1]
        exact hN1 _ hz.2
    · refine (Covering.energy_pull_le (d := 2) hUo hd.differentiableOn hv hK fun y => ?_).trans_lt ?_
      · have hm : ∀ z, z ∈ U ∧ (fc c)^[p] z = y → z ∈ fib g y := fun z hz => ⟨h1.symm ▸ hz.1, by rw [h3]; exact hz.2⟩
        have hle : {z | z ∈ U ∧ (fc c)^[p] z = y}.encard ≤ 2 := encard_le_two fun a ha b hb d hd' hab had hbd => by
          have hy : y ∈ g.cod := by rw [h2, ← ha.2]; exact comp_subset c p V ha.1
          exact not_three g hy (hm a ha) (hm b hb) (hm d hd') hab had hbd
        exact_mod_cast hle
      · exact_mod_cast ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hE

theorem Thick.stay_subset (h : Thick c p V τ E) : stay c p V ⊆ V := fun _ hz => h.closure_subset (subset_closure (hz 0))

theorem Thick.isPreconnected_stay (h : Thick c p V τ E) (hp : 1 ≤ p) : IsPreconnected (stay c p V) := by
  obtain ⟨g, -, h2, -, h4, h5⟩ := h.exists_quadraticLike hp
  exact h4 ▸ isPreconnected_filled g (h4 ▸ h.zero_mem) h5 (by rw [h2]; exact fun e => NormedSpace.unbounded_univ ℂ ℂ (e ▸ h.bounded))

/-- The small Julia set does not change under a pull-back. -/
theorem Thick.stay_pull (h : Thick c p V τ E) (hp : 1 ≤ p) : stay c p (comp c p V) = stay c p V ∧ comp c p (comp c p V) ⊆ comp c p V := by
  have h0 := h.zero_mem 0
  have hV : comp c p V ⊆ V := subset_closure.trans h.closure_subset
  have hstep : ∀ z ∈ stay c p V, (fc c)^[p] z ∈ stay c p V := fun z hz k => by
    rw [← Function.iterate_add_apply, show p * k + p = p * (k + 1) by ring]; exact hz (k + 1)
  have h1 : comp c p (comp c p V) ⊆ comp c p V := isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn ((hstep 0 h.zero_mem) 0)) ((comp_subset c p _).trans (preimage_mono hV))
  have h2 : stay c p V ⊆ comp c p (comp c p V) := (h.isPreconnected_stay hp).subset_connectedComponentIn h.zero_mem fun z hz => hstep z hz 0
  refine ⟨Subset.antisymm (fun z hz k => h1 (hz k)) fun z hz k => h2 fun i => ?_, h1⟩
  rw [← Function.iterate_add_apply, ← mul_add]; exact hz _

/-- `j` pull-backs. -/
theorem Thick.exists_pull (h : Thick c p V τ E) (hp : 1 ≤ p) (j : ℕ) : ∃ V' ⊆ V, Thick c p V' (τ / 2 ^ j) (2 ^ j * E) ∧ stay c p V' = stay c p V := by
  induction j with
  | zero => exact ⟨V, Subset.rfl, by simpa using h, rfl⟩
  | succ j ih =>
    obtain ⟨V', hV', h', hs⟩ := ih
    have := h'.pull hp
    rw [div_div, ← pow_succ, ← mul_assoc, ← pow_succ'] at this
    exact ⟨_, (subset_closure.trans h'.closure_subset).trans hV', this, (h'.stay_pull hp).1.trans hs⟩

/-- **A conjugacy** of `f_c^q` on `D ⊆ V₁` to `f_c'`, by a map `h` that is injective on `V₁`, onto a neighbourhood of `{G < t₀}`. -/
structure IsConj (c c' : ℂ) (q : ℕ) (V₁ D : Set ℂ) (h : ℂ → ℂ) (t₀ : ℝ) : Prop where
  pos : 0 < t₀
  inj : InjOn h V₁
  sub : D ⊆ V₁
  maps : ∀ z ∈ D, (fc c)^[q] z ∈ V₁
  conj : ∀ z ∈ D, h ((fc c)^[q] z) = fc c' (h z)
  surj : {w | green_function c' w < t₀} ⊆ h '' D
  zero_mem : (0 : ℂ) ∈ V₁
  zero : h 0 = 0

variable {c' : ℂ} {q p' : ℕ} {V₁ D V'' : Set ℂ} {h : ℂ → ℂ} {t₀ : ℝ}

theorem IsConj.mem_dom (H : IsConj c c' q V₁ D h t₀) {z : ℂ} (hz : z ∈ V₁) (hG : green_function c' (h z) < t₀) : z ∈ D := by
  obtain ⟨d, hd, e⟩ := H.surj hG
  rwa [← H.inj (H.sub hd) hz e]

/-- The iterates, as long as the orbit is below the level `t₀`. -/
theorem IsConj.iterate (H : IsConj c c' q V₁ D h t₀) {z : ℂ} (hz : z ∈ V₁) {n : ℕ} (hG : ∀ i < n, 2 ^ i * green_function c' (h z) < t₀) :
    (fc c)^[q * n] z ∈ V₁ ∧ h ((fc c)^[q * n] z) = (fc c')^[n] (h z) := by
  induction n with
  | zero => exact ⟨hz, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hG i (by omega)
    have h3 : (fc c)^[q * n] z ∈ D := H.mem_dom h1 (by rw [h2, green_iterate]; exact hG n (by omega))
    rw [show q * (n + 1) = q + q * n by ring, Function.iterate_add_apply]
    exact ⟨H.maps _ h3, by rw [H.conj _ h3, h2, Function.iterate_succ_apply']⟩

/-- The iterates of a point of the filled Julia set. -/
theorem IsConj.iterate_of_zero (H : IsConj c c' q V₁ D h t₀) {z : ℂ} (hz : z ∈ V₁) (hG : green_function c' (h z) = 0) (n : ℕ) :
    (fc c)^[q * n] z ∈ V₁ ∧ h ((fc c)^[q * n] z) = (fc c')^[n] (h z) :=
  H.iterate hz fun i _ => by rw [hG, mul_zero]; exact H.pos

/-- Points that stay have bounded orbits. -/
theorem Thick.green_eq_zero (h : Thick c p V τ E) (hp : 1 ≤ p) {z : ℂ} (hz : z ∈ stay c p V) : green_function c z = 0 := by
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (green_function_nonneg c z)
  have hτ : 0 < τ := (green_function_nonneg c _).trans_lt (h.level _ (h.closure_subset (subset_closure (hz 0))))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (τ / ε) one_lt_two
  have h1 := h.level _ (h.closure_subset (subset_closure (hz n)))
  rw [green_iterate] at h1
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ (p * n) := pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left n hp)
  rw [div_lt_iff₀ hε] at hn
  rw [zero_add]
  by_contra h3
  have := mul_le_mul h2 (not_lt.mp h3) hε.le (by positivity)
  linarith

/-- On the closure of the component the orbit stays below the level. -/
theorem Thick.green_le (h : Thick c p V τ E) {z : ℂ} (hz : z ∈ closure (comp c p V)) : 2 ^ p * green_function c z ≤ τ := by
  have hc : Continuous fun z => 2 ^ p * green_function c z := continuous_const.mul (continuous_green_function c)
  have hcl : IsClosed {z | 2 ^ p * green_function c z ≤ τ} := isClosed_le hc continuous_const
  refine hcl.closure_subset_iff.mpr (fun y hy => ?_) hz
  have := h.level _ (comp_subset c p V hy)
  rw [green_iterate] at this
  exact this.le

/-- The inverse of the conjugacy. -/
theorem preimage_eq_image (H : InjOn h V₁) {A : Set ℂ} (hA : A ⊆ h '' V₁) : V₁ ∩ h ⁻¹' A = Function.invFunOn h V₁ '' A := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h z, h2, H.leftInvOn_invFunOn h1⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hA hw
    rw [H.leftInvOn_invFunOn hy]
    exact ⟨hy, hw⟩

/-- **The component of a pulled back thickening.** -/
theorem IsConj.comp_eq (H : IsConj c c' q V₁ D h t₀) (hV₁ : IsOpen V₁) (hh : ContinuousOn h V₁) (hv : ContinuousOn (Function.invFunOn h V₁) (h '' V₁)) (hT : Thick c' p' V'' τ E) (hτ : τ ≤ t₀) :
    comp c (q * p') (V₁ ∩ h ⁻¹' V'') = V₁ ∩ h ⁻¹' comp c' p' V'' ∧ closure (V₁ ∩ h ⁻¹' comp c' p' V'') ⊆ V₁ ∩ h ⁻¹' closure (comp c' p' V'') := by
  set U := comp c' p' V'' with hU
  have h0U : (0 : ℂ) ∈ U := hT.zero_mem 0
  have hVi : V'' ⊆ h '' V₁ := fun w hw => (image_mono H.sub) (H.surj ((hT.level w hw).trans_le hτ))
  have hcU : closure U ⊆ h '' V₁ := hT.closure_subset.trans hVi
  -- the orbit of a point over the closure of `U`
  have hit : ∀ z ∈ V₁, h z ∈ closure U → (fc c)^[q * p'] z ∈ V₁ ∧ h ((fc c)^[q * p'] z) = (fc c')^[p'] (h z) := fun z hz hzU => H.iterate hz fun i hi => by
    have h1 := hT.green_le hzU
    have h2 : (2 : ℝ) ^ i * 2 ≤ 2 ^ p' := by rw [← pow_succ]; exact pow_le_pow_right₀ one_le_two hi
    have h3 := green_function_nonneg c' (h z)
    have h4 := H.pos
    nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  have hbd : Bornology.IsBounded U := hT.bounded.subset (subset_closure.trans hT.closure_subset)
  have hC : IsCompact (V₁ ∩ h ⁻¹' closure U) := by
    rw [preimage_eq_image H.inj hcU]
    exact hbd.isCompact_closure.image_of_continuousOn (hv.mono hcU)
  have hcl : closure (V₁ ∩ h ⁻¹' U) ⊆ V₁ ∩ h ⁻¹' closure U := closure_minimal (inter_subset_inter_right _ (preimage_mono subset_closure)) hC.isClosed
  refine ⟨?_, hcl⟩
  have h0X : (0 : ℂ) ∈ V₁ ∩ h ⁻¹' U := ⟨H.zero_mem, by rw [mem_preimage, H.zero]; exact h0U⟩
  have hXsub : V₁ ∩ h ⁻¹' U ⊆ (fc c)^[q * p'] ⁻¹' (V₁ ∩ h ⁻¹' V'') := fun z hz => by
    obtain ⟨h1, h2⟩ := hit z hz.1 (subset_closure hz.2)
    exact ⟨h1, by rw [mem_preimage, h2]; exact comp_subset c' p' V'' hz.2⟩
  have hUo : IsOpen U := (hT.open'.preimage (((MLC.Quadratic.differentiable_fc c').iterate p').continuous)).connectedComponentIn
  have hXo : IsOpen (V₁ ∩ h ⁻¹' U) := hh.isOpen_inter_preimage hV₁ hUo
  have hXc : IsPreconnected (V₁ ∩ h ⁻¹' U) := by
    rw [preimage_eq_image H.inj (subset_closure.trans hcU)]
    exact isPreconnected_connectedComponentIn.image _ (hv.mono (subset_closure.trans hcU))
  refine Subset.antisymm ?_ (hXc.subset_connectedComponentIn h0X hXsub)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hXo ⟨0, mem_connectedComponentIn (hXsub h0X), h0X⟩ ?_
  rintro z ⟨hz1, hz2⟩
  obtain ⟨h1, h2⟩ := hcl hz1
  refine ⟨h1, mem_comp_of_closure h0U h2 ?_⟩
  rw [← (hit z h1 h2).2]
  exact (comp_subset c (q * p') _ hz2).2

/-- **Transport of a thickening by a conjugacy**, without the energy. -/
theorem IsConj.stay_subset (H : IsConj c c' q V₁ D h t₀) (hV₁ : IsOpen V₁) (hh : ContinuousOn h V₁) (hv : ContinuousOn (Function.invFunOn h V₁) (h '' V₁)) (hT : Thick c' p' V'' τ E) (hp' : 1 ≤ p') (hτ : τ ≤ t₀) :
    stay c (q * p') (V₁ ∩ h ⁻¹' V'') ⊆ V₁ ∩ h ⁻¹' stay c' p' V'' ∧ (0 : ℂ) ∈ stay c (q * p') (V₁ ∩ h ⁻¹' V'') := by
  obtain ⟨e, -⟩ := H.comp_eq hV₁ hh hv hT hτ
  constructor
  · intro z hz
    have h1 : ∀ k, (fc c)^[q * p' * k] z ∈ V₁ ∩ h ⁻¹' comp c' p' V'' := fun k => e ▸ hz k
    have h2 : ∀ k, h ((fc c)^[q * p' * k] z) = (fc c')^[p' * k] (h z) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h3 := hT.green_le (subset_closure (h1 k).2)
        have h4 := (H.iterate (h1 k).1 (n := p') fun i hi => by
          have h5 : (2 : ℝ) ^ i * 2 ≤ 2 ^ p' := by rw [← pow_succ]; exact pow_le_pow_right₀ one_le_two hi
          have h6 := green_function_nonneg c' (h ((fc c)^[q * p' * k] z))
          have h7 := H.pos
          nlinarith [mul_le_mul_of_nonneg_right h5 h6]).2
        rw [show q * p' * (k + 1) = q * p' + q * p' * k by ring, Function.iterate_add_apply, h4, ih, ← Function.iterate_add_apply]
        congr 1; ring
    exact ⟨(h1 0).1, fun k => by rw [← h2]; exact (h1 k).2⟩
  · intro k
    rw [e]
    have hG : green_function c' (h 0) = 0 := by rw [H.zero]; exact hT.green_eq_zero hp' hT.zero_mem
    obtain ⟨h1, h2⟩ := H.iterate_of_zero H.zero_mem hG (p' * k)
    rw [mul_assoc]
    exact ⟨h1, by rw [mem_preimage, h2, H.zero]; exact hT.zero_mem k⟩

/-- `h` conjugates `f_c^q` on a part of the thickening `V₁` to `f_c'`, and takes the small Julia set to the filled Julia set. -/
def StraightBy (c c' : ℂ) (q : ℕ) (V₁ : Set ℂ) (h : ℂ → ℂ) : Prop :=
  ∃ (D : Set ℂ) (t₀ : ℝ), IsConj c c' q V₁ D h t₀ ∧ IsOpen D ∧ ContinuousOn h V₁ ∧ ContinuousOn (Function.invFunOn h V₁) (h '' V₁) ∧ (∀ z ∈ V₁, z ∈ stay c q V₁ ↔ h z ∈ K c') ∧
    ∀ O ⊆ V₁, IsOpen O → IsOpen (h '' O) ∧ (IsSimplyConnected O → IsSimplyConnected (h '' O))

/-- `c'` is a straightening of `f_c^q` on the thickening `V₁`. -/
def IsStraightening (c c' : ℂ) (q : ℕ) (V₁ : Set ℂ) : Prop := c' ∈ MandelbrotSet ∧ ∃ h, StraightBy c c' q V₁ h

/-- The small Julia sets of a pulled back thickening. -/
theorem IsConj.stay_eq (H : IsConj c c' q V₁ D h t₀) (hV₁ : IsOpen V₁) (hh : ContinuousOn h V₁) (hv : ContinuousOn (Function.invFunOn h V₁) (h '' V₁)) (hT : Thick c' p' V'' τ E) (hp' : 1 ≤ p') (hτ : τ ≤ t₀) :
    stay c (q * p') (V₁ ∩ h ⁻¹' V'') = V₁ ∩ h ⁻¹' stay c' p' V'' := by
  refine Subset.antisymm (H.stay_subset hV₁ hh hv hT hp' hτ).1 fun z hz k => ?_
  rw [(H.comp_eq hV₁ hh hv hT hτ).1, mul_assoc]
  obtain ⟨h1, h2⟩ := H.iterate_of_zero hz.1 (hT.green_eq_zero hp' hz.2) (p' * k)
  exact ⟨h1, by rw [mem_preimage, h2]; exact hz.2 k⟩

/-- **The step of the induction.** Let `V₁` be a thickening for the first period `q` of `c`, with the component of `0` in `|u| < ρ` in the Riemann coordinate `u` of `V₁`. Then there is `c' ∈ M` such that every thickening for a period `p'` of `c'` gives one for the period `q p'` of `c`, inside `V₁`, and the energy grows at most by a factor `Δ` that depends only on `ρ`. -/
theorem exists_step {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ∃ Δ : ℝ≥0∞, Δ ≠ ⊤ ∧ ∀ (c : ℂ) (q : ℕ) (V₁ : Set ℂ) (τ₁ : ℝ) (E₁ : ℝ≥0∞) (u : ℂ → ℂ), 1 ≤ q → Thick c q V₁ τ₁ E₁ → IsConformalOntoDisc V₁ u → u ((fc c)^[q] 0) = 0 → (∀ z ∈ comp c q V₁, ‖u z‖ < ρ) → (∀ j, ¬ q ∣ j → (fc c)^[j] 0 ∉ V₁) →
    ∃ c' h, c' ∈ MandelbrotSet ∧ StraightBy c c' q V₁ h ∧ ∀ (p' : ℕ) (V' : Set ℂ) (E : ℝ≥0∞), 1 ≤ p' → Thick c' p' V' 1 E → ∃ V ⊆ V₁ ∩ h ⁻¹' V', Thick c (q * p') V τ₁ (Δ * E) ∧ stay c (q * p') V = V₁ ∩ h ⁻¹' stay c' p' V' := by
  obtain ⟨k, t₀, hk1, ht₀, HY⟩ := exists_hybrid hρ0 hρ1
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / t₀) one_lt_two
  have hj' : 1 / 2 ^ j ≤ t₀ := by
    rw [div_lt_iff₀ ht₀] at hj
    rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨ENNReal.ofReal ((1 + k) / (1 - k)) * 2 ^ j, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num), fun c q V₁ τ₁ E₁ u hq hT₁ hu hu0 huρ hcrit => ?_⟩
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := hT₁.exists_quadraticLike hq
  obtain ⟨W, b, c', D, hc', hW, hb, hW0, -, hfK, hDo, hDd, -, hDc, hDt⟩ := HY g 0 u (by rw [g4]; exact hT₁.zero_mem) g5 (g2.symm ▸ hu) (by rw [g3]; exact hu0) (by rw [g1]; exact huρ)
  rw [g1] at hDd
  rw [g3] at hDc
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hWc := hW.1.1.continuous
  have hWi := hW.1.1.injective
  have hDV : D ⊆ V₁ := hDd.trans (subset_closure.trans hT₁.closure_subset)
  have H : IsConj c c' q V₁ D (W ∘ u) t₀ := ⟨ht₀, hWi.comp_injOn hu2, hDV, fun z hz => comp_subset c q V₁ (hDd hz), hDc, hDt, hT₁.closure_subset (subset_closure (hT₁.zero_mem 0)), hW0⟩
  have hV₁ := hT₁.open'
  have hh : ContinuousOn (W ∘ u) V₁ := hWc.comp_continuousOn hu1.continuousOn
  -- the inverse
  set v := Function.invFunOn u V₁ with hv
  have hvd : DifferentiableOn ℂ v (ball 0 1) := by rw [← hu3]; exact hu1.invFunOn hV₁ hu2
  set G : ℂ → ℂ := ⇑(hW.1.1.homeomorph W).symm with hG
  have hGc : Continuous G := (hW.1.1.homeomorph W).continuous_symm
  have hGW : ∀ x, G (W x) = x := fun x => (hW.1.1.homeomorph W).symm_apply_apply x
  have hinv : EqOn (Function.invFunOn (W ∘ u) V₁) (v ∘ G) ((W ∘ u) '' V₁) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [H.inj.leftInvOn_invFunOn hz, Function.comp_apply, Function.comp_apply, hGW]
    exact (hu2.leftInvOn_invFunOn hz).symm
  have hvc : ContinuousOn (Function.invFunOn (W ∘ u) V₁) ((W ∘ u) '' V₁) := by
    refine (hvd.continuousOn.comp hGc.continuousOn ?_).congr hinv
    rintro _ ⟨z, hz, rfl⟩
    rw [Function.comp_apply, hGW, ← hu3]
    exact mem_image_of_mem u hz
  refine ⟨c', W ∘ u, hc', ⟨D, t₀, H, hDo, hh, hvc, fun z hz => by rw [← g4]; exact hfK z (g2.symm ▸ hz), fun O hO hOo => ?_⟩, fun p' V' E hp' hT' => ?_⟩
  · have h1 : DifferentiableOn ℂ u O := hu1.mono hO
    have h2 : InjOn u O := hu2.mono hO
    rw [image_comp]
    refine ⟨hW.1.1.isOpenMap _ (TauCeti.isOpen_image_of_differentiableOn_of_injOn hOo h1 h2), fun hs => ?_⟩
    exact ((hW.1.1.homeomorph W).isSimplyConnected_image).mpr (TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hOo hs h1 h2)
  obtain ⟨V'', hV'', hT, hTs⟩ := hT'.exists_pull hp' j
  obtain ⟨e, hcl⟩ := H.comp_eq hV₁ hh hvc hT hj'
  obtain ⟨hst, h0⟩ := H.stay_subset hV₁ hh hvc hT hp' hj'
  have hVi : V'' ⊆ (W ∘ u) '' V₁ := fun w hw => (image_mono H.sub) (H.surj ((hT.level w hw).trans_le hj'))
  have hWV : W ⁻¹' V'' ⊆ ball 0 1 := fun x hx => by
    obtain ⟨z, hz, e⟩ := hVi hx
    rw [← hWi e, ← hu3]; exact mem_image_of_mem u hz
  have hVeq : V₁ ∩ (W ∘ u) ⁻¹' V'' = v '' (W ⁻¹' V'') := by
    have h1 : W ⁻¹' V'' ⊆ u '' V₁ := hu3 ▸ hWV
    rw [preimage_comp]; exact preimage_eq_image hu2 h1
  obtain ⟨g', g1', g2', -, g4', -⟩ := hT.exists_quadraticLike hp'
  have hKc : IsCompact (W ⁻¹' stay c' p' V'') := (hW.1.1.homeomorph W).isCompact_preimage.mpr (g4' ▸ g'.isCompact_filled)
  refine ⟨V₁ ∩ (W ∘ u) ⁻¹' V'', inter_subset_inter_right _ (preimage_mono hV''), ⟨hh.isOpen_inter_preimage hV₁ hT.open', ?_, hT₁.bounded.subset inter_subset_left, fun i hi0 hi hiV => ?_, ?_, h0, fun z hz => hT₁.level z hz.1, ?_⟩, by rw [← hTs]; exact H.stay_eq hV₁ hh hvc hT hp' hj'⟩
  · -- simply connected
    rw [hVeq]
    refine TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn (hT.open'.preimage hWc) ?_ (hvd.mono hWV) fun x hx y hy exy => ?_
    · have : IsSimplyConnected ((hW.1.1.homeomorph W) ⁻¹' V'') := (Homeomorph.isSimplyConnected_preimage _).mpr hT.simply
      exact this
    · have hx' := hWV hx
      have hy' := hWV hy
      rw [← hu3] at hx' hy'
      rw [← Function.invFunOn_eq hx', ← Function.invFunOn_eq hy']
      exact congrArg u exy
  · -- the critical orbit
    by_cases hqi : q ∣ i
    · obtain ⟨n, rfl⟩ := hqi
      have hG0 : green_function c' ((W ∘ u) 0) = 0 := by rw [H.zero]; exact hT.green_eq_zero hp' hT.zero_mem
      have h2 := (H.iterate_of_zero H.zero_mem hG0 n).2
      rw [H.zero] at h2
      refine hT.crit n (Nat.pos_of_mul_pos_left hi0) (Nat.lt_of_mul_lt_mul_left hi) ?_
      rw [← h2]; exact hiV.2
    · exact hcrit i hqi hiV.1
  · rw [e]
    exact hcl.trans (inter_subset_inter_right _ (preimage_mono hT.closure_subset))
  · -- the energy
    have h1 : CapLt (W '' (W ⁻¹' stay c' p' V'')) (W '' (W ⁻¹' V'')) (2 ^ j * E) := by
      rw [image_preimage_eq _ hW.1.1.surjective, image_preimage_eq _ hW.1.1.surjective]; exact hT.cap
    have h2 := CapLt.pull hW hk1 hb hKc (hT.open'.preimage hWc) h1
    rw [← mul_assoc] at h2
    refine CapLt.pull_conformal hV₁ hu1 hu2 (hst.trans inter_subset_left) inter_subset_left (h2.mono ?_ ?_ le_rfl)
    · rintro _ ⟨z, hz, rfl⟩
      exact (hst hz).2
    · intro x hx
      obtain ⟨z, hz, rfl⟩ : x ∈ u '' V₁ := by rw [hu3]; exact hWV hx
      exact ⟨z, ⟨hz, hx⟩, rfl⟩

/-- A cut-off function in the disc. -/
theorem exists_capLt_ball {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ∃ E₀ : ℝ≥0∞, E₀ ≠ ⊤ ∧ CapLt (closedBall 0 ρ) (ball 0 1) E₀ := by
  let χ : ContDiffBump (0 : ℂ) := ⟨(1 + 2 * ρ) / 3, (2 + ρ) / 3, by positivity, by linarith⟩
  have hc : ContDiff ℝ 1 (χ : ℂ → ℝ) := χ.contDiff
  have hf : Covering.energy χ ≠ ⊤ := by
    have := (Covering.integrable_energy hc χ.hasCompactSupport).lintegral_lt_top
    exact this.ne
  refine ⟨Covering.energy χ + 1, ENNReal.add_ne_top.mpr ⟨hf, ENNReal.one_ne_top⟩, χ, hc, χ.hasCompactSupport, fun z => ⟨χ.nonneg, χ.le_one⟩, ?_, ?_, ENNReal.lt_add_right hf one_ne_zero⟩
  · refine eventually_nhdsSet_iff_exists.mpr ⟨ball 0 ((1 + 2 * ρ) / 3), isOpen_ball, closedBall_subset_ball (by linarith), fun z hz => χ.one_of_mem_closedBall (ball_subset_closedBall hz)⟩
  · rw [χ.tsupport_eq]
    exact closedBall_subset_ball (show (2 + ρ) / 3 < 1 by linarith)

/-- **A first level of modulus at least that of `ρ < |u| < 1`.** -/
structure FirstLevel (ρ : ℝ) (c : ℂ) (q : ℕ) (V₁ : Set ℂ) (u : ℂ → ℂ) : Prop where
  two_le : 2 ≤ q
  thick : ∃ E, Thick c q V₁ 1 E
  conformal : IsConformalOntoDisc V₁ u
  zero : u ((fc c)^[q] 0) = 0
  small : ∀ z ∈ comp c q V₁, ‖u z‖ < ρ
  crit : ∀ j, ¬ q ∣ j → (fc c)^[j] 0 ∉ V₁

/-- A first level has a cut-off function with an energy that depends only on `ρ`. -/
theorem FirstLevel.thick_of_cap {ρ : ℝ} {u : ℂ → ℂ} (h : FirstLevel ρ c q V₁ u) {E₀ : ℝ≥0∞} (hcap : CapLt (closedBall 0 ρ) (ball 0 1) E₀) : Thick c q V₁ 1 E₀ := by
  obtain ⟨E, hT⟩ := h.thick
  obtain ⟨hu1, hu2, hu3⟩ := h.conformal
  refine { hT with cap := CapLt.pull_conformal hT.open' hu1 hu2 hT.stay_subset Subset.rfl (hcap.mono ?_ hu3.ge le_rfl) }
  rintro _ ⟨z, hz, rfl⟩
  exact mem_closedBall_zero_iff.mpr (h.small z (hz 0)).le

/-- **The energies grow at most exponentially with the level.** `S` is a set of parameters that have a first level with one bound `ρ` and that is closed under straightening. Then for every `n` and `c ∈ S` there is a thickening for a period `p ≥ 2ⁿ⁺¹` of `c`, below the level `1`, with a cut-off function of energy less than `Δⁿ E₀`; `Δ` and `E₀` depend only on `ρ`. -/
theorem exists_growth {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ∃ Δ E₀ : ℝ≥0∞, Δ ≠ ⊤ ∧ E₀ ≠ ⊤ ∧ ∀ S : Set ℂ, (∀ c ∈ S, ∃ q V₁ u, FirstLevel ρ c q V₁ u ∧ ∀ c', IsStraightening c c' q V₁ → c' ∈ S) →
    ∀ (n : ℕ), ∀ c ∈ S, ∃ (p : ℕ) (V : Set ℂ), 2 ^ (n + 1) ≤ p ∧ Thick c p V 1 (Δ ^ n * E₀) := by
  obtain ⟨Δ, hΔ, H⟩ := exists_step hρ0 hρ1
  obtain ⟨E₀, hE₀, hcap⟩ := exists_capLt_ball hρ0 hρ1
  refine ⟨Δ, E₀, hΔ, hE₀, fun S hS n => ?_⟩
  induction n with
  | zero =>
    intro c hc
    obtain ⟨q, V₁, u, h, -⟩ := hS c hc
    exact ⟨q, V₁, by simpa using h.two_le, by rw [pow_zero, one_mul]; exact h.thick_of_cap hcap⟩
  | succ n ih =>
    intro c hc
    obtain ⟨q, V₁, u, h, hcl⟩ := hS c hc
    obtain ⟨E, hT⟩ := h.thick
    obtain ⟨c', h', hc', hs, hstep⟩ := H c q V₁ 1 E u (by linarith [h.two_le]) hT h.conformal h.zero h.small h.crit
    obtain ⟨p', V', hp', hT'⟩ := ih c' (hcl c' ⟨hc', h', hs⟩)
    obtain ⟨V, -, hV, -⟩ := hstep p' V' _ (Nat.one_le_two_pow.trans hp') hT'
    refine ⟨q * p', V, ?_, ?_⟩
    · rw [pow_succ']; exact Nat.mul_le_mul h.two_le hp'
    · rw [pow_succ', mul_assoc]; exact hV

end MLC.Qc

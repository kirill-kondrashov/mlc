import MlcUnconditional.HoleCollars
import MlcUnconditional.SubdomainCover

/-!
# The classes of arcs in a domain and in a smaller one

For stage 7 of `docs/plans/bounded_satellites.md`; Corollary "classes correspond" of `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

* `Begins`: a path in the half plane begins in the collar `m`; by `exists_mark_at_end'` (`PathLift.lean`) every path whose image tends to a hole does so.
* `isDiscCov_part`: a component of the preimage of the smaller domain, in its own coordinates, is a covering of the smaller domain; `exists_inclusion`: the inverse of the lifted inclusion, on this component.
* `exists_begins_image`: the lifted inclusion and its inverse take all paths that begin in one collar to paths that begin in one collar.
* `SameLifts`: two paths have lifts that begin in one collar and end in one collar; that is, they are of one class.
* **`sameLifts_iff`**: two paths in the smaller domain are of one class there if and only if they are of one class in the larger domain.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Foundations.Riem MLC.Covering

/-- The path `σ` begins in the collar of `m`. -/
def Begins (σ : ℝ → ℂ) (m : Moebius) : Prop := ∀ θ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), σ t ∈ sector m θ

variable {P P' P₁ P₁' : ℂ → ℂ} {Y Y' K : Set ℂ} {l l' : ℝ}

/-- `m` is a coordinate at the hole of `P₁`. -/
def Coord (P P₁ : ℂ → ℂ) (m : Moebius) : Prop := ∀ z ∈ upper, (P ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z

/-- Powers of the dilation. -/
lemma dil_zpow (hK : RingEnd (P₁ ∘ uncayley) Y K l) (n : ℤ) {z : ℂ} (hz : z ∈ upper) : (P₁ ∘ uncayley) (((l ^ n : ℝ) : ℂ) * z) = (P₁ ∘ uncayley) z := by
  have hl0 : 0 < l := by linarith [hK.one_lt]
  have hup : ∀ n : ℤ, ((l ^ n : ℝ) : ℂ) * z ∈ upper := fun n => by
    show 0 < (((l ^ n : ℝ) : ℂ) * z).im
    rw [im_ofReal_mul]; exact mul_pos (zpow_pos hl0 n) hz
  have hstep : ∀ n : ℤ, (P₁ ∘ uncayley) (((l ^ (n + 1) : ℝ) : ℂ) * z) = (P₁ ∘ uncayley) (((l ^ n : ℝ) : ℂ) * z) := fun n => by
    have e : ((l ^ (n + 1) : ℝ) : ℂ) * z = (l : ℂ) * (((l ^ n : ℝ) : ℂ) * z) := by rw [zpow_add_one₀ hl0.ne']; push_cast; ring
    rw [e]; exact hK.dil _ (hup n)
  induction n with
  | zero => simp
  | succ n ih => rw [hstep, ih]
  | pred n ih => rw [← ih, ← hstep, sub_add_cancel]

/-- A point of small argument is close to its modulus. -/
lemma dist_norm_le {w : ℂ} (hw : w ∈ upper) : dist w (‖w‖ : ℂ) ≤ ‖w‖ * arg w := by
  have h0 : 0 ≤ arg w := arg_nonneg_iff.2 (le_of_lt hw)
  have h2 : w - (‖w‖ : ℂ) = (‖w‖ : ℂ) * (exp (arg w * I) - 1) := by linear_combination -norm_mul_exp_arg_mul_I w
  have h3 : ‖exp (arg w * I) - 1‖ ≤ |arg w| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := arg w)
    rwa [mul_comm I, Real.norm_eq_abs] at this
  rw [abs_of_nonneg h0] at h3
  rw [dist_eq_norm, h2, norm_mul, norm_real, norm_norm]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

/-- Points of small argument are over points close to the hole. -/
lemma exists_low_near (hK : RingEnd (P₁ ∘ uncayley) Y K l) {ε : ℝ} (hε : 0 < ε) : ∃ θ > 0, ∀ z ∈ upper, arg z < θ → infDist ((P₁ ∘ uncayley) z) K < ε := by
  have hl := hK.one_lt
  have hl0 : 0 < l := by linarith
  -- near every point of the fundamental interval
  have hcpt : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc 1 l) := isCompact_Icc.image continuous_ofReal
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ x ∈ Icc (1 : ℝ) l, ∀ z ∈ upper, dist z (x : ℂ) < δ → infDist ((P₁ ∘ uncayley) z) K < ε := by
    by_contra hno
    push Not at hno
    choose x hx z hz hd hge using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨x₀, hx₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hx
    have h1 : Tendsto (fun n => z (φ n)) atTop (𝓝 (x₀ : ℂ)) := by
      have h2 : Tendsto (fun n => dist (z (φ n)) (x (φ n) : ℂ)) atTop (𝓝 0) :=
        squeeze_zero (fun _ => dist_nonneg) (fun n => (hd (φ n)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      have h3 : Tendsto (fun n => (x (φ n) : ℂ)) atTop (𝓝 (x₀ : ℂ)) := (continuous_ofReal.tendsto _).comp hlim
      exact (tendsto_iff_of_dist h2).2 h3
    have h4 : Tendsto (fun n => infDist ((P₁ ∘ uncayley) (z (φ n))) K) atTop (𝓝 0) :=
      (hK.lim x₀ (by linarith [hx₀.1])).comp (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall fun n => hz _⟩)
    obtain ⟨n, hn⟩ := (h4.eventually (gt_mem_nhds hε)).exists
    exact absurd hn (not_lt.2 (hge _))
  refine ⟨δ / (l + 1), by positivity, fun z hz ha => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun e => by simp [e, upper] at hz
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hz0 hl
  set w : ℂ := ((l ^ (-n) : ℝ) : ℂ) * z with hw
  have hpos : 0 < l ^ (-n) := zpow_pos hl0 _
  have hwu : w ∈ upper := by show 0 < w.im; rw [hw, im_ofReal_mul]; exact mul_pos hpos hz
  have hwn : ‖w‖ = l ^ (-n) * ‖z‖ := by rw [hw, norm_mul, norm_real, Real.norm_of_nonneg hpos.le]
  have hw1 : ‖w‖ ∈ Icc (1 : ℝ) l := by
    rw [hwn, zpow_neg]
    have h1 : 0 < l ^ n := zpow_pos hl0 n
    refine ⟨?_, ?_⟩
    · rw [inv_mul_eq_div, one_le_div h1]; exact hn1
    · rw [inv_mul_eq_div, div_le_iff₀ h1]; rw [zpow_add_one₀ hl0.ne'] at hn2; linarith
  rw [← dil_zpow hK (-n) hz]
  refine hδ' ‖w‖ hw1 w hwu ?_
  -- a point of small argument is close to its modulus
  have harg : arg w = arg z := by rw [hw, arg_real_mul _ hpos]
  have h0 : 0 ≤ arg w := arg_nonneg_iff.2 (le_of_lt hwu)
  have h4 : arg z * (l + 1) < δ := (lt_div_iff₀ (by linarith)).1 ha
  have h5 : 0 ≤ arg z := harg ▸ h0
  calc dist w (‖w‖ : ℂ) ≤ ‖w‖ * arg w := dist_norm_le hwu
    _ ≤ l * arg z := by rw [harg]; exact mul_le_mul_of_nonneg_right hw1.2 h5
    _ < δ := by nlinarith

lemma arg_mul_cos_add_sin_mul_I_aux {r a : ℝ} (hr : 0 < r) (h0 : 0 < a) (hpi : a < Real.pi) : arg ((r : ℂ) * exp (a * I)) = a := by
  rw [exp_mul_I]; exact arg_mul_cos_add_sin_mul_I hr ⟨by linarith, hpi.le⟩

/-- A sector is connected. -/
lemma isPreconnected_sector (m : Moebius) (θ : ℝ) : IsPreconnected (sector m θ) := by
  refine IsPreconnected.image ?_ _ ((continuousOn_onPlane m).mono fun z hz => hz.1)
  -- the image of a rectangle under polar coordinates
  have e : {z : ℂ | z ∈ upper ∧ arg z < θ} = (fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) '' (Ioi 0 ×ˢ (Ioo 0 Real.pi ∩ Iio θ)) := by
    ext z; constructor
    · rintro ⟨hz, ha⟩
      have hz' : 0 < z.im := hz
      have hz0 : z ≠ 0 := fun e => by rw [e] at hz'; simp at hz'
      refine ⟨(‖z‖, arg z), ⟨norm_pos_iff.2 hz0, ⟨?_, ?_⟩, ha⟩, norm_mul_exp_arg_mul_I z⟩
      · refine lt_of_le_of_ne (arg_nonneg_iff.2 hz'.le) fun e => ?_
        have := (arg_eq_zero_iff.1 e.symm).2; linarith
      · exact lt_of_le_of_ne (arg_le_pi z) fun e => by have := (arg_eq_pi_iff.1 e).2; linarith
    · rintro ⟨⟨r, a⟩, ⟨hr, ⟨h0, hpi⟩, ha⟩, rfl⟩
      have hr' : 0 < r := hr
      refine ⟨?_, ?_⟩
      · show 0 < ((r : ℂ) * exp (a * I)).im
        rw [im_ofReal_mul, exp_ofReal_mul_I_im]; exact mul_pos hr' (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
      · show arg ((r : ℂ) * exp (a * I)) < θ
        rw [arg_mul_cos_add_sin_mul_I_aux hr' h0 hpi]; exact ha
  rw [e]
  exact ((convex_Ioi (0 : ℝ)).prod ((convex_Ioo 0 Real.pi).inter (convex_Iio θ))).isPreconnected.image _ (by fun_prop)

lemma sector_mono (m : Moebius) {θ θ' : ℝ} (h : θ ≤ θ') : sector m θ ⊆ sector m θ' := image_mono fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

lemma sector_nonempty (m : Moebius) {θ : ℝ} (hθ : 0 < θ) : (sector m θ).Nonempty := by
  set a := min (θ / 2) (Real.pi / 2) with ha
  have h0 : 0 < a := lt_min (half_pos hθ) (half_pos Real.pi_pos)
  have h1 : a < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  refine ⟨_, (1 : ℝ) * exp (a * I), ⟨?_, ?_⟩, rfl⟩
  · show 0 < (((1 : ℝ) : ℂ) * exp (a * I)).im
    rw [im_ofReal_mul, exp_ofReal_mul_I_im]; exact mul_pos one_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1)
  · rw [arg_mul_cos_add_sin_mul_I_aux one_pos h0 h1]; exact (min_le_left _ _).trans_lt (by linarith)

/-- Collars that are equal at one angle are equal at all smaller ones. -/
lemma sector_eq_of_eq {R Q : ℂ → ℂ} {θ₀ θ : ℝ} (hsep : ∀ z ∈ upper, ∀ w ∈ upper, arg z < θ₀ → arg w < θ₀ → R z = R w → arg z = arg w) {m m' : Moebius} (hm : ∀ z ∈ upper, Q (m.onPlane z) = R z) (hm' : ∀ z ∈ upper, Q (m'.onPlane z) = R z) (h : sector m θ₀ = sector m' θ₀) (h0 : 0 < θ) (hθ : θ ≤ θ₀) : sector m θ = sector m' θ := by
  refine (sector_eq_or_disjoint hsep hθ hm hm').resolve_right fun hd => ?_
  obtain ⟨_, u, ⟨hu, hua⟩, rfl⟩ := sector_nonempty m h0
  have h1 : m.onPlane u ∈ sector m' θ₀ := h ▸ ⟨u, ⟨hu, hua.trans_le hθ⟩, rfl⟩
  obtain ⟨w, ⟨hw, hwa⟩, e⟩ := h1
  have h2 : arg w = arg u := hsep w hw u hu hwa (hua.trans_le hθ) (by rw [← hm' w hw, e, hm u hu])
  exact disjoint_left.1 hd ⟨u, ⟨hu, hua⟩, rfl⟩ ⟨w, ⟨hw, by rw [h2]; exact hua⟩, e⟩

/-- **Paths that begin in one collar are taken to paths that begin in one collar.** `k` is defined on a set `D` that contains a collar of `m'`, and takes points of small collars to points over a neighbourhood of the hole. -/
theorem exists_begins_of_near (hP : IsDiscCov P (ball 0 1) Y) (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hK : RingEnd (P₁ ∘ uncayley) Y K l)
    {k : ℂ → ℂ} {D : Set ℂ} (hk : ContinuousOn k D) (hku : MapsTo k D upper) {m' : Moebius} {θ₁ : ℝ} (hθ₁ : 0 < θ₁) (hD : sector m' θ₁ ⊆ D) (hnear : ∀ ε > 0, ∃ θ > 0, ∀ z ∈ sector m' θ, z ∈ D → infDist ((P ∘ uncayley) (k z)) K < ε) : ∃ m : Moebius, Coord P P₁ m ∧ ∀ σ : ℝ → ℂ, Begins σ m' → Begins (k ∘ σ) m := by
  obtain ⟨θ₂, hθ₂, hsep⟩ := hK.sep
  obtain ⟨θ₃, hθ₃, hsec⟩ := exists_sector hP hP₁ hY hYc hK
  set θ₀ := min θ₂ θ₃ with hθ₀
  have hθ₀0 : 0 < θ₀ := lt_min hθ₂ hθ₃
  have hsep' : ∀ z ∈ upper, ∀ w ∈ upper, arg z < θ₀ → arg w < θ₀ → (P₁ ∘ uncayley) z = (P₁ ∘ uncayley) w → arg z = arg w := fun z hz w hw h1 h2 => hsep z hz w hw (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))
  -- the image of a small collar
  have key : ∀ θ ∈ Ioc 0 θ₀, ∃ θ' > 0, ∃ m : Moebius, Coord P P₁ m ∧ θ' ≤ θ₁ ∧ k '' sector m' θ' ⊆ sector m θ := fun θ hθ => by
    obtain ⟨ε, hε, h1⟩ := hsec θ ⟨hθ.1, hθ.2.trans (min_le_right _ _)⟩
    obtain ⟨θ', hθ', h2⟩ := hnear ε hε
    have hsub : sector m' (min θ' θ₁) ⊆ D := (sector_mono m' (min_le_right _ _)).trans hD
    obtain ⟨m, hm, h3, -⟩ := h1 (k '' sector m' (min θ' θ₁)) (by rintro _ ⟨z, hz, rfl⟩; exact hku (hsub hz)) ((isPreconnected_sector _ _).image _ (hk.mono hsub)) ((sector_nonempty _ (lt_min hθ' hθ₁)).image _) (by
      rintro _ ⟨z, hz, rfl⟩
      exact h2 z (sector_mono m' (min_le_left _ _) hz) (hsub hz))
    exact ⟨_, lt_min hθ' hθ₁, m, hm, min_le_right _ _, h3⟩
  obtain ⟨θ', hθ', m, hm, hle, hsub⟩ := key θ₀ ⟨hθ₀0, le_rfl⟩
  refine ⟨m, hm, fun σ hσ θ hθ => ?_⟩
  -- the same collar for smaller angles
  have hθm : 0 < min θ θ₀ := lt_min hθ hθ₀0
  obtain ⟨θ'', hθ'', m₂, hm₂, hle₂, hsub₂⟩ := key (min θ θ₀) ⟨hθm, min_le_right _ _⟩
  have heq : sector m θ₀ = sector m₂ θ₀ := by
    refine (sector_eq_or_disjoint hsep' le_rfl hm hm₂).resolve_right fun hd => ?_
    obtain ⟨z, hz⟩ := sector_nonempty m' (lt_min hθ' hθ'')
    exact disjoint_left.1 hd (hsub ⟨z, sector_mono _ (min_le_left _ _) hz, rfl⟩) (sector_mono _ (min_le_right _ _) (hsub₂ ⟨z, sector_mono _ (min_le_right _ _) hz, rfl⟩))
  have heq' := sector_eq_of_eq hsep' hm hm₂ heq hθm (min_le_right _ _)
  filter_upwards [hσ θ'' hθ''] with t ht
  have h5 : (k ∘ σ) t ∈ sector m (min θ θ₀) := by rw [heq']; exact hsub₂ ⟨_, ht, rfl⟩
  exact sector_mono m (min_le_left θ θ₀) h5

/-- The same for a map `k` over the identity: `k` is a lift of the inclusion, or of its inverse, defined on a set `D` that contains a collar of `m'`. The primed objects belong to the source. -/
theorem exists_begins_image (hP : IsDiscCov P (ball 0 1) Y) (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hK : RingEnd (P₁ ∘ uncayley) Y K l)
    (hK' : RingEnd (P₁' ∘ uncayley) Y' K l') {k : ℂ → ℂ} {D : Set ℂ} (hk : ContinuousOn k D) (hku : MapsTo k D upper) (hkQ : ∀ z ∈ D, (P ∘ uncayley) (k z) = (P' ∘ uncayley) z)
    {m' : Moebius} (hm' : Coord P' P₁' m') {θ₁ : ℝ} (hθ₁ : 0 < θ₁) (hD : sector m' θ₁ ⊆ D) : ∃ m : Moebius, Coord P P₁ m ∧ ∀ σ : ℝ → ℂ, Begins σ m' → Begins (k ∘ σ) m := by
  refine exists_begins_of_near hP hP₁ hY hYc hK hk hku hθ₁ hD fun ε hε => ?_
  obtain ⟨θ, hθ, h2⟩ := exists_low_near hK' hε
  refine ⟨θ, hθ, fun z hz hzD => ?_⟩
  rw [hkQ z hzD]
  obtain ⟨w, ⟨hw, hwa⟩, rfl⟩ := hz
  rw [hm' w hw]; exact h2 w hw hwa

/-- A component of the preimage of the smaller domain, in its coordinates, is a covering of the smaller domain. -/
theorem isDiscCov_part (hP : IsDiscCov P (ball 0 1) Y) (hsub : Y' ⊆ Y) {z₀ : ℂ} {Φ Ψ : ℂ → ℂ} (hI : Iso (part (P ∘ uncayley) Y' z₀) upper Φ Ψ) : IsDiscCov ((P ∘ uncayley) ∘ Ψ ∘ cayley 1) (ball 0 1) Y' := by
  set Q := P ∘ uncayley with hQ
  set X := part Q Y' z₀ with hX
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have hCd := differentiableOn_cayley (ζ₁ := 1) norm_one
  have hXu : X ⊆ upper := part_subset.trans inter_subset_left
  have hm : MapsTo (Ψ ∘ cayley 1) (ball 0 1) X := hI.maps'.comp hC.mapsTo
  have hin : DifferentiableOn ℂ (Ψ ∘ cayley 1) (ball 0 1) := hI.holo'.comp hCd hC.mapsTo
  have hinj : InjOn (Ψ ∘ cayley 1) (ball 0 1) := hI.symm.injOn.comp hC.injOn hC.mapsTo
  refine ⟨isOpen_ball, hP.halfPlane.1.comp hin fun z hz => hXu (hm hz), fun z hz => (part_subset (hm hz)).2, fun z hz => ?_, fun f hf hfm a ha b hb e => ?_⟩
  · have h1 : DifferentiableAt ℂ (Ψ ∘ cayley 1) z := hin.differentiableAt (isOpen_ball.mem_nhds hz)
    have h2 : DifferentiableAt ℂ Q ((Ψ ∘ cayley 1) z) := hP.halfPlane.1.differentiableAt (isOpen_upper.mem_nhds (hXu (hm hz)))
    rw [show Q ∘ Ψ ∘ cayley 1 = Q ∘ (Ψ ∘ cayley 1) from rfl, deriv_comp z h2 h1]
    exact mul_ne_zero (hP.halfPlane.2.2.1 _ (hXu (hm hz))) (TauCeti.deriv_ne_zero_of_injOn hin isOpen_ball hinj hz)
  · -- the lift to the large half plane stays in the component
    obtain ⟨F, F1, F2, F3, F4⟩ := hP.lift f hf (fun z hz => hsub (hfm hz)) a ha (uncayley ((Ψ ∘ cayley 1) b)) (uncayley_mem (hXu (hm hb))) e
    set G : ℂ → ℂ := cayley 1 ∘ F with hG
    have hGu : MapsTo G (ball 0 1) upper := hC.mapsTo.comp F2
    have hGd : DifferentiableOn ℂ G (ball 0 1) := hCd.comp F1 F2
    have hGQ : ∀ z ∈ ball (0 : ℂ) 1, Q (G z) = f z := fun z hz => by
      rw [hQ, hG, Function.comp_apply, Function.comp_apply, uncayley_cayley (F2 hz)]; exact F3 z hz
    have hGa : G a = (Ψ ∘ cayley 1) b := by rw [hG, Function.comp_apply, F4, cayley_uncayley (hXu (hm hb))]
    have hGX : MapsTo G (ball 0 1) X := fun z hz => by
      have h1 : IsPreconnected (G '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _ hGd.continuousOn
      have h2 : G a ∈ X := by rw [hGa]; exact hm hb
      have h3 : G '' ball 0 1 ⊆ upper ∩ Q ⁻¹' Y' := by rintro _ ⟨w, hw, rfl⟩; exact ⟨hGu hw, by rw [mem_preimage, hGQ w hw]; exact hfm hw⟩
      have h4 := h1.subset_connectedComponentIn ⟨a, ha, rfl⟩ h3
      rw [hX, part, connectedComponentIn_eq h2]
      exact h4 ⟨z, hz, rfl⟩
    have hund : DifferentiableOn ℂ uncayley upper := fun z hz => by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * I * w + 1) / (2 * I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
      exact h1.differentiableWithinAt
    refine ⟨uncayley ∘ Φ ∘ G, hund.comp (hI.holo.comp hGd hGX) (hI.maps.comp hGX), fun z hz => uncayley_mem (hI.maps (hGX hz)), fun z hz => ?_, ?_⟩
    · simp only [Function.comp_apply]
      rw [cayley_uncayley (hI.maps (hGX hz)), hI.left _ (hGX hz)]; exact hGQ z hz
    · simp only [Function.comp_apply]
      rw [hGa, Function.comp_apply, hI.right _ (hC.mapsTo hb), uncayley_cayley hb]

/-- **The inclusion, as an injective map of the half planes** onto a component `X` of the preimage of `Y'`, with its inverse `i`. -/
theorem exists_inclusion (hP : IsDiscCov P (ball 0 1) Y) (hP' : IsDiscCov P' (ball 0 1) Y') (hY : IsOpen Y) (hY' : IsOpen Y') (hYc' : IsPreconnected Y') (hsub : Y' ⊆ Y) (hesc : Escapes Y Y') {z₀ : ℂ} (hz₀ : z₀ ∈ upper) (hz₀' : (P ∘ uncayley) z₀ ∈ Y') :
    ∃ i : ℂ → ℂ, ContinuousOn i (part (P ∘ uncayley) Y' z₀) ∧ MapsTo i (part (P ∘ uncayley) Y' z₀) upper ∧ ∀ x ∈ part (P ∘ uncayley) Y' z₀, (P' ∘ uncayley) (i x) = (P ∘ uncayley) x := by
  obtain ⟨Φ, Ψ, hI⟩ := exists_iso_part hP hY hY' hesc hz₀ hz₀'
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  obtain ⟨g, hg, hgP⟩ := exists_aut hP' (isDiscCov_part hP hsub hI) hY' hYc'
  have h1 : MapsTo (fun x => uncayley (Φ x)) (part (P ∘ uncayley) Y' z₀) (ball 0 1) := fun x hx => uncayley_mem (hI.maps hx)
  have hun : ContinuousOn uncayley upper := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * I * w + 1) / (2 * I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
    exact h1.continuousAt.continuousWithinAt
  refine ⟨fun x => cayley 1 (g (uncayley (Φ x))), (differentiableOn_cayley norm_one).continuousOn.comp (hg.differentiableOn.continuousOn.comp (hun.comp hI.holo.continuousOn hI.maps) h1) (hg.mapsTo.comp h1), fun x hx => hC.mapsTo (hg.mapsTo (h1 hx)), fun x hx => ?_⟩
  have h2 := h1 hx
  show P' (uncayley (cayley 1 (g (uncayley (Φ x))))) = _
  rw [uncayley_cayley (hg.mapsTo h2), hgP _ h2]
  simp only [Function.comp_apply]
  rw [cayley_uncayley (hI.maps hx), hI.left x hx]

/-- The reversed path. -/
def rev (σ : ℝ → ℂ) : ℝ → ℂ := fun t => σ (1 - t)

/-- `σ` is a lift of the path `γ` on `(0, 1)`. -/
structure IsLift (P : ℂ → ℂ) (γ σ : ℝ → ℂ) : Prop where
  cont : ContinuousOn σ (Ioo 0 1)
  maps : MapsTo σ (Ioo 0 1) upper
  eq : ∀ t ∈ Ioo (0 : ℝ) 1, (P ∘ uncayley) (σ t) = γ t

/-- **Two paths of one class**: they have lifts that begin in one collar and end in one collar. -/
def SameLifts (P P₁ P₂ : ℂ → ℂ) (γ₁ γ₂ : ℝ → ℂ) : Prop := ∃ (σ₁ σ₂ : ℝ → ℂ) (m n : Moebius), IsLift P γ₁ σ₁ ∧ IsLift P γ₂ σ₂ ∧ Coord P P₁ m ∧ Coord P P₂ n ∧ Begins σ₁ m ∧ Begins σ₂ m ∧ Begins (rev σ₁) n ∧ Begins (rev σ₂) n

/-- A path that begins in a collar has points in it. -/
lemma Begins.exists_mem {σ : ℝ → ℂ} {m : Moebius} (h : Begins σ m) {θ : ℝ} (hθ : 0 < θ) : ∃ t ∈ Ioo (0 : ℝ) 1, σ t ∈ sector m θ := by
  obtain ⟨t, h1, h2⟩ := ((h θ hθ).and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  exact ⟨t, h2, h1⟩

variable {P₂ P₂' : ℂ → ℂ} {K₂ : Set ℂ} {l₂ l₂' : ℝ}

/-- **The classes in the smaller domain and in the larger one are the same.** `K` and `K₂` are two holes of both domains, at a positive distance from `Y ∖ Y'`; `γ₁`, `γ₂` are paths in the smaller domain. -/
theorem sameLifts_iff (hP : IsDiscCov P (ball 0 1) Y) (hP' : IsDiscCov P' (ball 0 1) Y') (hY : IsOpen Y) (hY' : IsOpen Y') (hYc : IsPreconnected Y) (hYc' : IsPreconnected Y') (hsub : Y' ⊆ Y) (hesc : Escapes Y Y')
    (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hP₂ : IsDiscCov P₂ (ball 0 1) Y) (hP₁' : IsDiscCov P₁' (ball 0 1) Y') (hP₂' : IsDiscCov P₂' (ball 0 1) Y')
    (hK : RingEnd (P₁ ∘ uncayley) Y K l) (hK₂ : RingEnd (P₂ ∘ uncayley) Y K₂ l₂) (hK' : RingEnd (P₁' ∘ uncayley) Y' K l') (hK₂' : RingEnd (P₂' ∘ uncayley) Y' K₂ l₂') {ε : ℝ} (hε : 0 < ε) (hfar : ∀ y ∈ Y, infDist y K < ε ∨ infDist y K₂ < ε → y ∈ Y')
    {γ₁ γ₂ : ℝ → ℂ} (h1 : MapsTo γ₁ (Ioo 0 1) Y') (h2 : MapsTo γ₂ (Ioo 0 1) Y') : SameLifts P' P₁' P₂' γ₁ γ₂ ↔ SameLifts P P₁ P₂ γ₁ γ₂ := by
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have hCd := differentiableOn_cayley (ζ₁ := 1) norm_one
  have hun : ContinuousOn uncayley upper := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * I * w + 1) / (2 * I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
    exact h1.continuousAt.continuousWithinAt
  constructor
  · rintro ⟨σ₁, σ₂, m, n, l1, l2, hm, hn, b1, b2, b3, b4⟩
    -- the lift of the inclusion
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    obtain ⟨b, hb, e⟩ := hP.surjOn hY hYc ⟨0, h0⟩ (hsub (hP'.maps h0))
    obtain ⟨J, J1, J2, J3, -⟩ := hP.lift P' hP'.holo (fun z hz => hsub (hP'.maps hz)) 0 h0 b hb e
    set j : ℂ → ℂ := fun z => cayley 1 (J (uncayley z)) with hj
    have j1 : ContinuousOn j upper := hCd.continuousOn.comp (J1.continuousOn.comp hun fun z hz => uncayley_mem hz) fun z hz => J2 (uncayley_mem hz)
    have j2 : MapsTo j upper upper := fun z hz => hC.mapsTo (J2 (uncayley_mem hz))
    have j3 : ∀ z ∈ upper, (P ∘ uncayley) (j z) = (P' ∘ uncayley) z := fun z hz => by
      show P (uncayley (cayley 1 (J (uncayley z)))) = _
      rw [uncayley_cayley (J2 (uncayley_mem hz)), J3 _ (uncayley_mem hz)]; rfl
    have hsu : ∀ (q : Moebius), sector q 1 ⊆ upper := fun q => by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
    obtain ⟨M, hM, hM'⟩ := exists_begins_image hP hP₁ hY hYc hK hK' j1 j2 j3 hm one_pos (hsu m)
    obtain ⟨N, hN, hN'⟩ := exists_begins_image hP hP₂ hY hYc hK₂ hK₂' j1 j2 j3 hn one_pos (hsu n)
    have hlift : ∀ {γ σ : ℝ → ℂ}, IsLift P' γ σ → IsLift P γ (j ∘ σ) := fun h => ⟨j1.comp h.cont h.maps, j2.comp h.maps, fun t ht => by
      show (P ∘ uncayley) (j _) = _
      rw [j3 _ (h.maps ht)]; exact h.eq t ht⟩
    exact ⟨j ∘ σ₁, j ∘ σ₂, M, N, hlift l1, hlift l2, hM, hN, hM' _ b1, hM' _ b2, hN' _ b3, hN' _ b4⟩
  · rintro ⟨σ₁, σ₂, m, n, l1, l2, hm, hn, b1, b2, b3, b4⟩
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    set z₀ := σ₁ (1 / 2) with hz₀
    have hz₀u : z₀ ∈ upper := l1.maps hhalf
    have hz₀Y : (P ∘ uncayley) z₀ ∈ Y' := by rw [l1.eq _ hhalf]; exact h1 hhalf
    set X := part (P ∘ uncayley) Y' z₀ with hX
    -- connected sets over `Y'` that meet the component are in it
    have hin : ∀ A : Set ℂ, IsPreconnected A → A ⊆ upper → (∀ z ∈ A, (P ∘ uncayley) z ∈ Y') → (A ∩ X).Nonempty → A ⊆ X := fun A hA hAu hAY ⟨z, hz, hzX⟩ => by
      rw [hX, part, connectedComponentIn_eq hzX]
      exact hA.subset_connectedComponentIn hz fun w hw => ⟨hAu hw, hAY w hw⟩
    have hpath : ∀ {γ σ : ℝ → ℂ}, IsLift P γ σ → MapsTo γ (Ioo 0 1) Y' → (σ '' Ioo 0 1 ∩ X).Nonempty → MapsTo σ (Ioo 0 1) X := fun {γ σ} h hγ hne t ht =>
      hin _ (isPreconnected_Ioo.image _ h.cont) (image_subset_iff.2 h.maps) (by rintro _ ⟨s, hs, rfl⟩; rw [h.eq s hs]; exact hγ hs) hne ⟨t, ht, rfl⟩
    have hσ₁ : MapsTo σ₁ (Ioo 0 1) X := hpath l1 h1 ⟨z₀, ⟨_, hhalf, rfl⟩, mem_connectedComponentIn ⟨hz₀u, hz₀Y⟩⟩
    -- small collars are in the component
    have hcollar : ∀ {R : ℂ → ℂ} {L : Set ℂ} {s : ℝ} (hR : RingEnd (R ∘ uncayley) Y L s) (hL : ∀ y ∈ Y, infDist y L < ε → y ∈ Y') {q : Moebius} (hq : Coord P R q) {τ : ℝ → ℂ} (hτ : MapsTo τ (Ioo 0 1) X) (hb : Begins τ q), ∃ θ > 0, sector q θ ⊆ X := fun {R L s} hR hL {q} hq {τ} hτ hb => by
      obtain ⟨θ, hθ, h3⟩ := exists_low_near hR hε
      have hqu : sector q θ ⊆ upper := by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
      refine ⟨θ, hθ, hin _ (isPreconnected_sector q θ) hqu ?_ ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        refine hL _ (hP.halfPlane.2.1 (Moebius.onPlane_im hz.1)) ?_
        rw [hq z hz.1]; exact h3 z hz.1 hz.2
      · obtain ⟨t, ht, ht'⟩ := hb.exists_mem hθ
        exact ⟨_, ht', hτ ht⟩
    obtain ⟨θ₁, hθ₁, c1⟩ := hcollar hK (fun y hy h => hfar y hy (.inl h)) hm hσ₁ b1
    have hσ₂ : MapsTo σ₂ (Ioo 0 1) X := hpath l2 h2 (by
      obtain ⟨t, ht, ht'⟩ := b2.exists_mem hθ₁
      exact ⟨_, ⟨t, ht, rfl⟩, c1 ht'⟩)
    have hrev : MapsTo (rev σ₁) (Ioo 0 1) X := fun t ht => hσ₁ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨θ₂, hθ₂, c2⟩ := hcollar hK₂ (fun y hy h => hfar y hy (.inr h)) hn hrev b3
    obtain ⟨i, i1, i2, i3⟩ := exists_inclusion hP hP' hY hY' hYc' hsub hesc hz₀u hz₀Y
    obtain ⟨M, hM, hM'⟩ := exists_begins_image hP' hP₁' hY' hYc' hK' hK i1 i2 i3 hm hθ₁ c1
    obtain ⟨N, hN, hN'⟩ := exists_begins_image hP' hP₂' hY' hYc' hK₂' hK₂ i1 i2 i3 hn hθ₂ c2
    have hlift : ∀ {γ σ : ℝ → ℂ}, IsLift P γ σ → MapsTo σ (Ioo 0 1) X → IsLift P' γ (i ∘ σ) := fun h hX => ⟨i1.comp h.cont hX, i2.comp hX, fun t ht => by
      show (P' ∘ uncayley) (i _) = _
      rw [i3 _ (hX ht)]; exact h.eq t ht⟩
    exact ⟨i ∘ σ₁, i ∘ σ₂, M, N, hlift l1 hσ₁, hlift l2 hσ₂, hM, hN, hM' _ b1, hM' _ b2, hN' _ b3, hN' _ b4⟩

end MLC.Waves

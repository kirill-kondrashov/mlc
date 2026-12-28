import MlcUnconditional.BoundedChains
import MlcUnconditional.RingEnergy
import Mlc.Foundations.FDynExteriorLanding

/-!
# The rings of the levels and their widths

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; the measurable Riemann mapping theorem is that of `NoWanderingDomains` (Li and Luo).

* `isPreconnected_sdiff`: a connected collar gives a connected ring.
* `isPreconnected_band`, `isPreconnected_sublevel`, `exists_sublevel_subset`: bands and sublevel sets of the Green function for `c ∈ M`.
* `Thick.exists_coordinate`: the straightening of a thickening as a coordinate of the whole range.
* **`Thick.exists_ring`**: every neighbourhood of a small Julia set contains a filled neighbourhood that is the inner set of a ring (`InnerSet`): a sublevel set of the Green function of the straightening.
* **`Thick.exists_ring_width`**: so the range contains a ring around the small Julia set whose width is less than the energy.
-/

open Set Filter Topology Metric Complex
open MLC.Quadratic MLC.Research.WDY MLC.Foundations.Riem MLC.Waves
open scoped ENNReal

namespace MLC.Qc

/-- **A connected collar gives a connected ring.** Let `H ⊆ O ⊆ B`, with `B` and `O` open, `B` connected and `O ∖ H` connected. Then `B ∖ H` is connected. -/
theorem isPreconnected_sdiff {B H O : Set ℂ} (hBo : IsOpen B) (hB : IsPreconnected B) (hH : IsClosed H) (hHne : H.Nonempty) (hO : IsOpen O) (hHO : H ⊆ O) (hOB : O ⊆ B) (hC : IsPreconnected (O \ H)) (hCne : (O \ H).Nonempty) :
    IsPreconnected (B \ H) := by
  obtain ⟨x₀, hx₀⟩ := hCne
  have hsub : O \ H ⊆ B \ H := sdiff_subset_sdiff_left hOB
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  set Y := connectedComponentIn (B \ H) y with hY
  have hYo : IsOpen Y := (hBo.sdiff hH).connectedComponentIn
  have hYs : Y ⊆ B \ H := connectedComponentIn_subset _ _
  have hyY : y ∈ Y := mem_connectedComponentIn hy
  have hmeet : (Y ∩ (O \ H)).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hdis : Disjoint Y O := disjoint_left.mpr fun z hz hzO => by
      have : z ∈ Y ∩ (O \ H) := ⟨hz, hzO, (hYs hz).2⟩
      rw [hne] at this; exact this
    have hBY : B ⊆ Y := hB.subset_of_closure_inter_subset hYo ⟨y, hy.1, hyY⟩ (by
      intro z hz
      have hzO : z ∉ O := fun h => disjoint_left.mp (hdis.closure_left hO) hz.1 h
      have hzBH : z ∈ B \ H := ⟨hz.2, fun h => hzO (hHO h)⟩
      have h1 : IsPreconnected (insert z Y) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hz.1 subset_closure)
      exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hyY) (insert_subset hzBH hYs) (mem_insert _ _))
    obtain ⟨x, hx⟩ := hHne
    exact (hYs (hBY (hOB (hHO hx)))).2 hx
  obtain ⟨x, hx1, hx2⟩ := hmeet
  have hCY : O \ H ⊆ Y := by
    rw [hY, connectedComponentIn_eq hx1]
    exact hC.subset_connectedComponentIn hx2 hsub
  exact ⟨Y, hYs, hCY hx₀, hyY, isPreconnected_connectedComponentIn⟩

variable {c : ℂ}

/-- The part of the plane between two levels of the Green function, by the Böttcher coordinate. -/
theorem band_eq {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) {A : Set ℝ} (hA : A ⊆ Ioi 0) : {z | green_function c z ∈ A} = (fun s => ψ (exp s)) '' (re ⁻¹' A) := by
  ext z
  constructor
  · intro hz
    have h0 : 0 < green_function c z := hA hz
    have hzK : z ∉ K c := fun h1 => h0.ne' ((green_function_eq_zero_iff_mem_K c z).mpr h1)
    obtain ⟨w, hw, rfl⟩ := h.surj z hzK
    have hw0 : w ≠ 0 := fun e => by rw [e, norm_zero] at hw; linarith
    refine ⟨log w, ?_, by simp only [exp_log hw0]⟩
    rw [mem_preimage, log_re, ← h.green w hw]; exact hz
  · rintro ⟨s, hs, rfl⟩
    have h0 : 0 < s.re := hA hs
    have h1 : 1 < ‖exp s‖ := by rw [norm_exp]; exact Real.one_lt_exp_iff.mpr h0
    change green_function c (ψ (exp s)) ∈ A
    rw [h.green _ h1, norm_exp, Real.log_exp]; exact hs

theorem continuousOn_bottcher_exp {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) : ContinuousOn (fun s => ψ (exp s)) (re ⁻¹' Ioi 0) :=
  h.diff.continuousOn.comp continuous_exp.continuousOn fun s hs => by
    change 1 < ‖exp s‖
    rw [norm_exp]; exact Real.one_lt_exp_iff.mpr hs

/-- **Bands of the Green function are connected.** -/
theorem isPreconnected_band (hc : c ∈ MandelbrotSet) {a b : ℝ} (ha : 0 ≤ a) : IsPreconnected {z | green_function c z ∈ Ioo a b} := by
  obtain ⟨ψ, h⟩ := exists_isInvBottcher hc
  have hA : Ioo a b ⊆ Ioi 0 := fun x hx => ha.trans_lt hx.1
  rw [band_eq h hA]
  have hconv : Convex ℝ (re ⁻¹' Ioo a b) := (convex_Ioo a b).is_linear_preimage reLm.isLinear
  exact hconv.isPreconnected.image _ ((continuousOn_bottcher_exp h).mono (preimage_mono hA))

/-- Closed sublevel sets of the Green function are connected. -/
theorem isPreconnected_sublevel (hc : c ∈ MandelbrotSet) {a : ℝ} (ha : 0 < a) : IsPreconnected {z | green_function c z ≤ a} := by
  obtain ⟨ψ, h⟩ := exists_isInvBottcher hc
  have h1 : IsPreconnected {z : ℂ | green_function c z < a} :=
    isPreconnected_sublevel_green (by rw [(green_function_eq_zero_iff_mem_K c 0).mpr hc]; exact ha)
  refine h1.subset_closure (fun z (hz : green_function c z < a) => hz.le) fun z hz => ?_
  rcases lt_or_eq_of_le (show green_function c z ≤ a from hz) with h2 | h2
  · exact subset_closure h2
  · obtain ⟨s, hs, rfl⟩ : z ∈ (fun s => ψ (exp s)) '' (re ⁻¹' {a}) := by
      rw [← band_eq h (by simpa using ha)]; exact h2
    have hs' : s.re = a := hs
    have h3 : ContinuousAt (fun s => ψ (exp s)) s := (continuousOn_bottcher_exp h).continuousAt ((isOpen_Ioi.preimage continuous_re).mem_nhds (show 0 < s.re by rw [hs']; exact ha))
    have h4 : s ∈ closure (re ⁻¹' Ioo 0 a) := by
      rw [closure_preimage_re, closure_Ioo ha.ne]
      exact ⟨by rw [hs']; exact ha.le, hs'.le⟩
    have h5 := h3.continuousWithinAt.mem_closure_image h4
    refine closure_mono ?_ h5
    rw [← band_eq h fun x (hx : x ∈ Ioo 0 a) => hx.1]
    exact fun z hz => hz.2

/-- Small sublevel sets are near the filled Julia set. -/
theorem exists_sublevel_subset {N : Set ℂ} (hN : IsOpen N) (hK : K c ⊆ N) : ∃ b : ℝ, 0 < b ∧ {z | green_function c z ≤ b} ⊆ N := by
  have hc := continuous_green_function c
  have hcl : ∀ n : ℕ, IsClosed {z | green_function c z ≤ 1 / ((n : ℝ) + 1)} := fun n => isClosed_le hc continuous_const
  have hcpt : ∀ n : ℕ, IsCompact {z | green_function c z ≤ 1 / ((n : ℝ) + 1)} := fun n =>
    Metric.isCompact_of_isClosed_isBounded (hcl n) (isBounded_iff_forall_norm_le.mpr ⟨_, fun z hz => norm_le_of_green_le c hz⟩)
  have hanti : Antitone fun n : ℕ => {z | green_function c z ≤ 1 / ((n : ℝ) + 1)} := fun m n hmn z hz =>
    le_trans (show green_function c z ≤ 1 / ((n : ℝ) + 1) from hz) (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn))
  have hint : ⋂ n : ℕ, {z | green_function c z ≤ 1 / ((n : ℝ) + 1)} ⊆ N := fun z hz => hK ((green_function_eq_zero_iff_mem_K c z).mp (le_antisymm
    (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => mem_iInter.mp hz n) (green_function_nonneg c z)))
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (directed_of_isDirected_le hanti) hcpt hcl (hN.mem_nhdsSet.mpr hint)
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

variable {p : ℕ} {V : Set ℂ} {τ : ℝ} {E : ℝ≥0∞}

/-- **The straightening of a thickening as a coordinate of the whole range.** -/
theorem Thick.exists_coordinate (h : Thick c p V τ E) (hp : 1 ≤ p) : ∃ (c' : ℂ) (X : ℂ → ℂ), c' ∈ MandelbrotSet ∧ InjOn X V ∧ ContinuousOn X V ∧ ContinuousOn (Function.invFunOn X V) (X '' V) ∧ (∀ O ⊆ V, IsOpen O → IsOpen (X '' O)) ∧
    K c' ⊆ X '' V ∧ (∀ z ∈ V, z ∈ stay c p V ↔ X z ∈ K c') ∧ X 0 = 0 := by
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := h.exists_quadraticLike hp
  have h0 : (0 : ℂ) ∈ g.filled := g4 ▸ h.zero_mem
  obtain ⟨u, hu1, hu2, hu3, hu4, -⟩ := riemann_mapping g.isOpen_cod g.simplyConnected_cod (by rw [g2]; exact fun e => NormedSpace.unbounded_univ ℂ ℂ (e ▸ h.bounded)) (g.mapsTo h0.1)
  have hu : IsConformalOntoDisc g.cod u := ⟨hu1, hu2, hu3⟩
  obtain ⟨ρ, r0, r1, hρ⟩ := exists_radius g hu
  obtain ⟨k, t₀, -, ht₀, H⟩ := exists_hybrid r0 r1
  obtain ⟨W, b, c', D, hc', hW, -, hW0, -, hKf, -, hDd, -, -, hDt⟩ := H g 0 u h0 g5 hu hu4 hρ
  have hWc := hW.1.1.continuous
  have hWi := hW.1.1.injective
  rw [g2] at hu1 hu2 hu3 hKf
  rw [g4] at hKf
  have hVo := h.open'
  have hvd : DifferentiableOn ℂ (Function.invFunOn u V) (ball 0 1) := by rw [← hu3]; exact hu1.invFunOn hVo hu2
  set G : ℂ → ℂ := ⇑(hW.1.1.homeomorph W).symm with hG
  have hGW : ∀ x, G (W x) = x := fun x => (hW.1.1.homeomorph W).symm_apply_apply x
  have hinj : InjOn (W ∘ u) V := hWi.comp_injOn hu2
  refine ⟨c', W ∘ u, hc', hinj, hWc.comp_continuousOn hu1.continuousOn, ?_, fun O hO hOo => ?_, fun w hw => ?_, hKf, hW0⟩
  · refine (hvd.continuousOn.comp (hW.1.1.homeomorph W).continuous_symm.continuousOn (s := (W ∘ u) '' V) ?_).congr ?_
    · rintro _ ⟨z, hz, rfl⟩
      change G (W (u z)) ∈ _
      rw [hGW, ← hu3]; exact mem_image_of_mem u hz
    · rintro _ ⟨z, hz, rfl⟩
      rw [hinj.leftInvOn_invFunOn hz]
      change z = Function.invFunOn u V (G (W (u z)))
      rw [hGW, hu2.leftInvOn_invFunOn hz]
  · rw [image_comp]
    exact hW.1.1.isOpenMap _ (TauCeti.isOpen_image_of_differentiableOn_of_injOn hOo (hu1.mono hO) (hu2.mono hO))
  · obtain ⟨z, hz, e⟩ := hDt (show green_function c' w < t₀ by rw [(green_function_eq_zero_iff_mem_K c' w).mpr hw]; exact ht₀)
    exact ⟨z, by rw [← g2]; exact g.dom_subset_cod (hDd hz), e⟩

/-- **The rings of the levels.** Every neighbourhood `N` of the small Julia set contains a filled neighbourhood, which is the inner set `H` of a ring in the Riemann coordinate `u` of `V`, `u 0 = 0`. -/
theorem Thick.exists_ring (h : Thick c p V τ E) (hp : 1 ≤ p) {N : Set ℂ} (hN : IsOpen N) (hsN : stay c p V ⊆ N) :
    ∃ (u : ℂ → ℂ) (r : ℝ) (H : Set ℂ), IsConformalOntoDisc V u ∧ u 0 = 0 ∧ InnerSet r H ∧ u '' stay c p V ⊆ H ∧ H ⊆ u '' (V ∩ N) := by
  have h0V : (0 : ℂ) ∈ V := h.stay_subset h.zero_mem
  have hVne : V ≠ univ := fun e => NormedSpace.unbounded_univ ℂ ℂ (e ▸ h.bounded)
  obtain ⟨u, hu1, hu2, hu3, hu4, -⟩ := riemann_mapping h.open' h.simply hVne h0V
  obtain ⟨c', X, hc', hXi, hXc, hZc, hXo, hKX, hKf, hX0⟩ := h.exists_coordinate hp
  set Z := Function.invFunOn X V with hZ
  have hZX : ∀ z ∈ V, Z (X z) = z := fun z hz => hXi.leftInvOn_invFunOn hz
  -- a sublevel set in the image of `N`
  have hN' : IsOpen (X '' (V ∩ N)) := hXo _ inter_subset_left (h.open'.inter hN)
  obtain ⟨b, hb, hbN⟩ := exists_sublevel_subset hN' fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hKX hw
    exact mem_image_of_mem X ⟨hz, hsN ((hKf z hz).mpr hw)⟩
  have hbV : {w | green_function c' w ≤ b} ⊆ X '' V := hbN.trans (image_mono inter_subset_left)
  have hGc := continuous_green_function c'
  have hG0 : green_function c' 0 = 0 := (green_function_eq_zero_iff_mem_K c' 0).mpr hc'
  set H₁ : Set ℂ := {w | green_function c' w ≤ b / 2} with hH₁
  have hH₁b : H₁ ⊆ {w | green_function c' w ≤ b} := fun w (hw : green_function c' w ≤ b / 2) => by
    change green_function c' w ≤ b; linarith
  have hH₁c : IsCompact H₁ := Metric.isCompact_of_isClosed_isBounded (isClosed_le hGc continuous_const) (isBounded_iff_forall_norm_le.mpr ⟨_, fun z hz => norm_le_of_green_le c' hz⟩)
  have hring : IsPreconnected (X '' V \ H₁) := by
    have hdiff : {w | green_function c' w < b} \ H₁ = {w | green_function c' w ∈ Ioo (b / 2) b} := by
      ext w
      exact ⟨fun h => ⟨not_le.mp h.2, h.1⟩, fun h => ⟨h.2, not_le.mpr h.1⟩⟩
    refine isPreconnected_sdiff (O := {w | green_function c' w < b}) (hXo V Subset.rfl h.open') (h.simply.isPathConnected.isConnected.isPreconnected.image X hXc) hH₁c.isClosed ⟨0, by change green_function c' 0 ≤ b / 2; rw [hG0]; positivity⟩
      (isOpen_lt hGc continuous_const) (fun w (hw : green_function c' w ≤ b / 2) => by change green_function c' w < b; linarith) (fun w (hw : green_function c' w < b) => hbV hw.le) (hdiff ▸ isPreconnected_band hc' (by positivity)) ?_
    rw [hdiff]
    obtain ⟨ψ, hψ⟩ := exists_isInvBottcher hc'
    rw [band_eq hψ fun x (hx : x ∈ Ioo (b / 2) b) => (half_pos hb).trans hx.1]
    exact ⟨_, mem_image_of_mem _ (show (((3 * b / 4 : ℝ) : ℂ)) ∈ re ⁻¹' Ioo (b / 2) b from by simp only [mem_preimage, ofReal_re, mem_Ioo]; constructor <;> linarith)⟩
  -- the coordinate change
  set θ : ℂ → ℂ := u ∘ Z with hθ
  have hZV : ∀ w ∈ X '' V, Z w ∈ V := by rintro _ ⟨z, hz, rfl⟩; rw [hZX z hz]; exact hz
  have hθc : ContinuousOn θ (X '' V) := hu1.continuousOn.comp hZc hZV
  have hθX : ∀ z ∈ V, θ (X z) = u z := fun z hz => by rw [hθ, Function.comp_apply, hZX z hz]
  have hθi : InjOn θ (X '' V) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [hθX a ha, hθX b hb] at e
    rw [hu2 ha hb e]
  have hθB : θ '' (X '' V) = ball 0 1 := by
    rw [image_image, ← hu3]; exact image_congr hθX
  have hH₁V : H₁ ⊆ X '' V := hH₁b.trans hbV
  -- a disc around `0`
  have hop : IsOpen (u '' (V ∩ X ⁻¹' {w | green_function c' w < b / 2})) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn (hXc.isOpen_inter_preimage h.open' (isOpen_lt hGc continuous_const)) (hu1.mono inter_subset_left) (hu2.mono inter_subset_left)
  have h0op : (0 : ℂ) ∈ u '' (V ∩ X ⁻¹' {w | green_function c' w < b / 2}) := ⟨0, ⟨h0V, by change green_function c' (X 0) < b / 2; rw [hX0, hG0]; positivity⟩, hu4⟩
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hop.mem_nhds h0op)
  refine ⟨u, r, θ '' H₁, ⟨hu1, hu2, hu3⟩, hu4, ⟨hr, fun t ht => ?_, ?_, (hH₁c.image_of_continuousOn (hθc.mono hH₁V)).isClosed, (isPreconnected_sublevel hc' (half_pos hb)).image _ (hθc.mono hH₁V), ?_⟩, ?_, ?_⟩
  · obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := hrs ht
    exact ⟨X z, le_of_lt (show green_function c' (X z) < b / 2 from hz'), hθX z hz⟩
  · rw [← hθB]; exact image_mono hH₁V
  · have e : ball (0 : ℂ) 1 \ θ '' H₁ = θ '' (X '' V \ H₁) := by
      rw [← hθB]
      ext t
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hn⟩
        exact ⟨w, ⟨hw, fun h => hn (mem_image_of_mem θ h)⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
        refine ⟨mem_image_of_mem θ hw, fun ⟨w', hw', e⟩ => hn ?_⟩
        rwa [← hθi (hH₁V hw') hw e]
    rw [e]
    exact hring.image _ (hθc.mono sdiff_subset)
  · rintro _ ⟨z, hz, rfl⟩
    have hzV := h.stay_subset hz
    refine ⟨X z, ?_, hθX z hzV⟩
    change green_function c' (X z) ≤ b / 2
    rw [(green_function_eq_zero_iff_mem_K c' _).mpr ((hKf z hzV).mp hz)]; positivity
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hbN (hH₁b hw)
    exact ⟨z, hz, (hθX z hz.1).symm⟩

/-- **The widths of the levels.** A thickening with a cut-off function of energy less than `E` contains a ring around the small Julia set whose width `1 / h` is less than `E`. -/
theorem Thick.exists_ring_width (h : Thick c p V τ E) (hp : 1 ≤ p) :
    ∃ (u : ℂ → ℂ) (r : ℝ) (H : Set ℂ), IsConformalOntoDisc V u ∧ u 0 = 0 ∧ InnerSet r H ∧ u '' stay c p V ⊆ H ∧ ∃ (a : ℝ) (ψ : ℂ → ℂ), 0 < a ∧ DifferentiableOn ℂ ψ (cover H) ∧ BijOn ψ (cover H) (strip a) ∧ (∀ z ∈ cover H, ψ (z + 1) = ψ z + 1) ∧ ENNReal.ofReal (1 / a) < E := by
  obtain ⟨v, hv, hvc, hv01, hvK, hvV, hE⟩ := h.cap
  obtain ⟨N, hN, hKN, hN1⟩ := eventually_nhdsSet_iff_exists.mp hvK
  obtain ⟨u, r, H, ⟨hu1, hu2, hu3⟩, hu0, hr, hsH, hHN⟩ := h.exists_ring hp hN hKN
  obtain ⟨a, ha, ψ, h1, h2, h3⟩ := exists_strip hr
  refine ⟨u, r, H, ⟨hu1, hu2, hu3⟩, hu0, hr, hsH, a, ψ, ha, h1, h2, h3, ?_⟩
  -- the cut-off function in the coordinate `u`
  set w := Function.invFunOn u V with hw
  have hwd : DifferentiableOn ℂ w (ball 0 1) := by rw [← hu3]; exact hu1.invFunOn h.open' hu2
  have hwu : ∀ z ∈ V, w (u z) = z := fun z hz => hu2.leftInvOn_invFunOn hz
  have hwi : InjOn w (ball 0 1) := by
    rw [← hu3]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [hwu x hx, hwu y hy] at e; rw [e]
  have hcap : CapLt (w '' H) (w '' ball 0 1) E := by
    refine ⟨v, hv, hvc, hv01, eventually_nhdsSet_iff_exists.mpr ⟨N, hN, ?_, hN1⟩, fun z hz => ?_, hE⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hHN ht
      rw [hwu z hz.1]; exact hz.2
    · exact ⟨u z, by rw [← hu3]; exact mem_image_of_mem u (hvV hz), hwu z (hvV hz)⟩
  obtain ⟨v', a1, -, -, a4, a5, a6⟩ := CapLt.pull_conformal isOpen_ball hwd hwi hr.sub Subset.rfl hcap
  exact (inv_height_le_energy hr h1 h2 h3 a1 a4 a5).trans_lt a6

end MLC.Qc

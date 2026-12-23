import Mlc.Research.CardioidRetraction

/-!
# Lemma T at the cusp `1/4` of the main cardioid

**`M` has arbitrarily small open connected neighbourhoods at `1/4`** (`exists_open_connected_quarter`), so Lemma T holds there
(`nonempty_parameterRealization_quarter`). This is the root of the main cardioid: the fixed point `1/2` has the multiplier `1`. The local connectivity
of `M` at `1/4` is classical.

Proof. Let `σ` be the retraction of `M` onto the closed main cardioid (`cardioidMap`). If `|λ| > 1` for the multiplier `λ = mult c` of `α`, and
`σ(c) = 1`, then a logarithm `L` of `λ` satisfies the inequality of Yoccoz `|L|² ≤ 2 log 2 · Re L`. This implies `Re λ > 1` (`one_lt_re_exp_of_yoccoz`),
but `Re λ ≤ 1`, as `λ = 1 - √(1 - 4c)`. So no limb is attached at `1/4` (`cardioidMap_ne_one`), and the fibre of `1` is one point. The preimage of a
small disc about `1` is then small, by compactness, and connected (`isPreconnected_preimage_of_retraction`), since `M` is connected.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

open MLC.Research.WG1

noncomputable section

/-! ## No limb at the cusp -/

/-- The inequality of Yoccoz with the trivial root of unity forces `Re λ > 1`. -/
theorem one_lt_re_exp_of_yoccoz {L : ℂ} (h0 : 0 < L.re) (h : ‖L‖ ^ 2 ≤ 2 * Real.log 2 * L.re) : 1 < (exp L).re := by
  have h1 : ‖L‖ ^ 2 = L.re ^ 2 + L.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1] at h
  have h2 := Real.log_two_lt_d9
  have h3 : 1 - L.im ^ 2 / 2 ≤ Real.cos L.im := Real.one_sub_sq_div_two_le_cos
  have h4 : 1 + L.re + L.re ^ 2 / 2 ≤ Real.exp L.re := Real.quadratic_le_exp_of_nonneg h0.le
  have h5 : 1 - 0.7 * L.re + L.re ^ 2 / 2 ≤ Real.cos L.im := by nlinarith
  have h6 : 0 < 1 - 0.7 * L.re + L.re ^ 2 / 2 := by nlinarith [sq_nonneg (L.re - 0.7)]
  rw [Complex.exp_re]
  calc (1 : ℝ) < (1 + L.re + L.re ^ 2 / 2) * (1 - 0.7 * L.re + L.re ^ 2 / 2) := by nlinarith [pow_pos h0 2, pow_pos h0 3, pow_pos h0 4]
    _ ≤ _ := by gcongr

lemma mult_re_le_one (c : ℂ) : (mult c).re ≤ 1 := by
  rw [mult, Complex.sub_re, Complex.one_re, Complex.cpow_inv_two_re]
  linarith [Real.sqrt_nonneg ((‖1 - 4 * c‖ + (1 - 4 * c).re) / 2)]

/-- **No limb is attached at the cusp.** -/
theorem cardioidMap_ne_one {c : MandelbrotSet} (h : 1 < ‖mult c‖) : cardioidMap c ≠ 1 := by
  intro e
  have h1 : 1 < ‖deriv ((fc c)^[1]) (mult c / 2)‖ := by rwa [deriv_iterate_one_alpha]
  obtain ⟨θ, m, w, hm, hper, hmin, hl, hw, hx⟩ := cycleRoot_cycleMap (ζ := fun c => mult c / 2) h1 (alpha_fixed c).1 (alpha_fixed c).2
  have h2 := (rayTurn_spec c.2 (alpha_fixed c).1 h1 hm hper hmin hl hw).2
  have e : cycleMap (fun c => mult c / 2) 1 c = 1 := e
  rw [e, deriv_iterate_one_alpha, Complex.exp_neg] at hx
  rw [deriv_iterate_one_alpha] at h2
  have hL : exp (w / m) = mult c := by
    have := Complex.exp_ne_zero (w / m)
    field_simp at hx; exact hx
  have hre : Real.log ‖mult c‖ = (w / m).re := by rw [← hL, Complex.norm_exp, Real.log_exp]
  have h3 : 0 < (w / m).re := hre ▸ Real.log_pos h
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : ‖w / m‖ ^ 2 ≤ 2 * Real.log 2 * (w / m).re := by
    rw [← hre, norm_div, Complex.norm_natCast, div_pow, div_le_iff₀ (by positivity)]
    have h5 : 0 ≤ 2 * Real.log 2 * Real.log ‖mult c‖ := mul_nonneg (by positivity) (Real.log_nonneg h.le)
    calc ‖w‖ ^ 2 ≤ 2 * Real.log 2 * Real.log ‖mult c‖ * m := by push_cast at h2; linarith
      _ ≤ _ := by gcongr; nlinarith
  have h6 := one_lt_re_exp_of_yoccoz h3 h4
  rw [hL] at h6
  exact absurd h6 (not_lt.2 (mult_re_le_one c))

/-! ## Connected neighbourhoods -/

/-- **Preimages under a retraction that is locally constant off the retract.** Let `X` be connected, `σ` continuous and locally constant off `W`, and let
every fibre over `V` have exactly one point in `W`. If `W ∩ σ⁻¹(V)` is connected, so is `σ⁻¹(V)`. -/
theorem isPreconnected_preimage_of_retraction {X Y : Type*} [TopologicalSpace X] [NormalSpace X] [PreconnectedSpace X] [TopologicalSpace Y]
    [T1Space Y] {σ : X → Y} (hσ : Continuous σ) {W : Set X} {V : Set Y} (hWV : IsPreconnected (W ∩ σ ⁻¹' V))
    (hloc : ∀ x ∉ W, ∀ᶠ y in 𝓝 x, σ y = σ x) (hfib : ∀ x, σ x ∈ V → ∃ w ∈ W, σ w = σ x ∧ ∀ w' ∈ W, σ w' = σ x → w' = w) :
    IsPreconnected (σ ⁻¹' V) := by
  -- the fibres are connected
  have hfc : ∀ x, σ x ∈ V → IsPreconnected (σ ⁻¹' {σ x}) := by
    intro x hx
    obtain ⟨w, hw, hwx, huniq⟩ := hfib x hx
    have hT : IsClosed (σ ⁻¹' {σ x}) := isClosed_singleton.preimage hσ
    have key : ∀ u v : Set X, IsClosed u → IsClosed v → σ ⁻¹' {σ x} ⊆ u ∪ v → Disjoint u v → w ∈ u → σ ⁻¹' {σ x} ⊆ u := by
      intro u v hu hv huv hd hwu
      have hB : IsClopen (σ ⁻¹' {σ x} ∩ v) := by
        refine ⟨hT.inter hv, isOpen_iff_mem_nhds.2 fun b ⟨hb1, hb2⟩ => ?_⟩
        have hbu : b ∉ u := fun h => disjoint_left.1 hd h hb2
        have hbW : b ∉ W := fun h => hbu (huniq b h hb1 ▸ hwu)
        filter_upwards [hloc b hbW, hu.isOpen_compl.mem_nhds hbu] with y h1 h2
        have h3 : y ∈ σ ⁻¹' {σ x} := h1.trans hb1
        exact ⟨h3, (huv h3).resolve_left h2⟩
      rcases isClopen_iff.1 hB with h | h
      · exact fun y hy => (huv hy).resolve_right fun hyv => (h ▸ (⟨hy, hyv⟩ : y ∈ σ ⁻¹' {σ x} ∩ v) : y ∈ (∅ : Set X))
      · exact absurd (h ▸ mem_univ w : w ∈ σ ⁻¹' {σ x} ∩ v).2 (disjoint_left.1 hd hwu)
    refine (isPreconnected_iff_subset_of_fully_disjoint_closed hT).2 fun u v hu hv huv hd => ?_
    rcases huv (show w ∈ σ ⁻¹' {σ x} from hwx) with h | h
    · exact Or.inl (key u v hu hv huv hd h)
    · exact Or.inr (key v u hv hu (by rwa [union_comm]) hd.symm h)
  rcases (σ ⁻¹' V).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he]; exact isPreconnected_empty
  obtain ⟨w₀, hw₀, hw₀x, -⟩ := hfib x₀ hx₀
  have hw₀N : w₀ ∈ W ∩ σ ⁻¹' V := ⟨hw₀, by rw [mem_preimage, hw₀x]; exact hx₀⟩
  refine isPreconnected_of_forall w₀ fun y hy => ?_
  obtain ⟨w, hw, hwy, -⟩ := hfib y hy
  refine ⟨W ∩ σ ⁻¹' V ∪ σ ⁻¹' {σ y}, union_subset inter_subset_right ?_, Or.inl hw₀N, Or.inr rfl,
    hWV.union w ⟨hw, by rw [mem_preimage, hwy]; exact hy⟩ hwy (hfc y hy)⟩
  rintro x (hx : σ x = σ y); rw [mem_preimage, hx]; exact hy

/-- Small connected neighbourhoods at the point `l` of the closed main cardioid, if the retraction takes the value `l` only there. -/
theorem exists_open_connected_cardioid {l : ℂ} (hl : ‖l‖ ≤ 1) (hroot : ∀ c : MandelbrotSet, 1 < ‖mult c‖ → cardioidMap c ≠ l) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ paramOfMultiplier l ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball (paramOfMultiplier l) ε := by
  have : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.1 isCompact_mandelbrot
  have : PreconnectedSpace MandelbrotSet := isPreconnected_iff_preconnectedSpace.1 isConnected_mandelbrot_set.isPreconnected
  set P : {l : ℂ // ‖l‖ ≤ 1} → MandelbrotSet := fun l => ⟨paramOfMultiplier l, paramOfMultiplier_mem l.2⟩ with hP
  have hPm : ∀ l, mult (P l) = l := fun l => mult_paramOfMultiplier l.2
  have hσP : ∀ l, cardioidMap (P l) = l := fun l => by rw [cardioidMap_of_le (by rw [hPm]; exact l.2), hPm]
  have hPu : ∀ c : MandelbrotSet, ∀ h : ‖mult c‖ ≤ 1, c = P ⟨mult c, h⟩ := fun c h => Subtype.ext (paramOfMultiplier_mult c).symm
  set c₀ := P ⟨l, hl⟩ with hc₀
  -- the fibre of `l` is one point
  have hfib : ∀ c, cardioidMap c = l → c = c₀ := fun c e => by
    rcases lt_or_ge 1 ‖mult c‖ with h | h
    · exact absurd e (hroot c h)
    · rw [cardioidMap_of_le h] at e
      rw [hPu c h, hc₀]; congr 1; exact Subtype.ext e
  -- a small preimage
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ c : MandelbrotSet, dist (cardioidMap c) l < δ → (c : ℂ) ∈ ball (paramOfMultiplier l) ε := by
    have hK : IsClosed (cardioidMap '' {c : MandelbrotSet | ε ≤ dist (c : ℂ) (paramOfMultiplier l)}) :=
      ((isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)).isCompact.image continuous_cardioidMap).isClosed
    have hlK : l ∈ (cardioidMap '' {c : MandelbrotSet | ε ≤ dist (c : ℂ) (paramOfMultiplier l)})ᶜ := by
      rintro ⟨c, hc, e⟩
      have h1 : ε ≤ dist (c : ℂ) (paramOfMultiplier l) := hc
      rw [hfib c e] at h1
      exact absurd h1 (not_le.2 (by simpa [hc₀, hP] using hε))
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl l hlK
    exact ⟨δ, hδ, fun c hc => by
      by_contra h1
      exact h hc ⟨c, (not_lt.1 h1 : ε ≤ dist (c : ℂ) (paramOfMultiplier l)), rfl⟩⟩
  set V : Set ℂ := ball l δ ∩ closedBall 0 1 with hV
  have hNeq : cardioidMap ⁻¹' V = cardioidMap ⁻¹' ball l δ := by
    ext c; exact ⟨fun h => h.1, fun h => ⟨h, by simpa using norm_cardioidMap_le c⟩⟩
  have hNc : IsPreconnected (cardioidMap ⁻¹' V) := by
    refine isPreconnected_preimage_of_retraction (W := {c : MandelbrotSet | ‖mult c‖ ≤ 1}) continuous_cardioidMap ?_
      (fun c hc => cardioidMap_eventually_eq (not_le.1 hc)) fun c hc => ?_
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have e : (Subtype.val '' ({c : MandelbrotSet | ‖mult c‖ ≤ 1} ∩ cardioidMap ⁻¹' V) : Set ℂ) = paramOfMultiplier '' V := by
        ext x; constructor
        · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
          exact ⟨mult c, by rw [← cardioidMap_of_le h1]; exact h2, paramOfMultiplier_mult c⟩
        · rintro ⟨y, hy, rfl⟩
          have hy1 : ‖y‖ ≤ 1 := by simpa using hy.2
          exact ⟨P ⟨y, hy1⟩, ⟨by show ‖mult (P ⟨y, hy1⟩)‖ ≤ 1; rw [hPm]; exact hy1, by rw [mem_preimage, hσP]; exact hy⟩, rfl⟩
      rw [e]
      exact ((convex_ball l δ).inter (convex_closedBall 0 1)).isPreconnected.image _ continuous_paramOfMultiplier.continuousOn
    · refine ⟨P ⟨cardioidMap c, norm_cardioidMap_le c⟩, by show ‖mult (P _)‖ ≤ 1; rw [hPm]; exact norm_cardioidMap_le c, hσP _, fun c' h1 h2 => ?_⟩
      have h1 : ‖mult c'‖ ≤ 1 := h1
      rw [hPu c' h1]; congr 1; exact Subtype.ext ((cardioidMap_of_le h1).symm.trans h2)
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 (isOpen_ball.preimage continuous_cardioidMap : IsOpen (cardioidMap ⁻¹' ball l δ))
  have hc₀N : c₀ ∈ cardioidMap ⁻¹' ball l δ := by rw [mem_preimage, hσP]; exact mem_ball_self hδ
  have hc₀O : (c₀ : ℂ) ∈ O := by rw [← hON] at hc₀N; exact hc₀N
  have hcap : O ∩ ball (paramOfMultiplier l) ε ∩ MandelbrotSet = Subtype.val '' (cardioidMap ⁻¹' V) := by
    rw [hNeq]; ext x; constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨x, h2⟩, hON ▸ h1, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨by rw [← hON] at hc; exact hc, hsmall c hc⟩, c.2⟩
  refine ⟨O ∩ ball (paramOfMultiplier l) ε, hO.inter isOpen_ball, ⟨hc₀O, mem_ball_self hε⟩, ⟨⟨c₀, ⟨hc₀O, mem_ball_self hε⟩, c₀.2⟩, ?_⟩, inter_subset_right⟩
  rw [hcap]; exact hNc.image _ continuous_subtype_val.continuousOn

/-- **Small connected neighbourhoods at the cusp.** -/
theorem exists_open_connected_quarter {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ (1 / 4 : ℂ) ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball (1 / 4 : ℂ) ε := by
  have h := exists_open_connected_cardioid (l := 1) (by simp) (fun _ h => cardioidMap_ne_one h) hε
  rwa [show paramOfMultiplier 1 = 1 / 4 by unfold paramOfMultiplier; norm_num] at h

/-- **Lemma T at the cusp `1/4`.** -/
theorem nonempty_parameterRealization_quarter (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (1 / 4) b) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis (fun _ hε => exists_open_connected_quarter hε) b

end

end MLC.Quadratic

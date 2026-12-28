import MlcUnconditional.RingSystem

/-!
# The Wave Lemma for a covering of rings

Stage 3 of `docs/plans/bounded_satellites.md`, after Lemma 5.1 of Dudko and Lyubich (arXiv:2309.02107): the hypothesis `Lift` of the Wave Lemma from the dynamics, with no given coordinates. Nothing of the external project is imported.

* `RingSystem.exists_bounds`: away from the two ends the height is away from `0` and `h`.
* **`RingSystem.exists_lift`**: a system of rings gives a `Lift` for every interval of the line, by the map `G = ψ ∘ J ∘ φ⁻¹` of the strip, where `J` is the lift of the inclusion.
* **`exists_ringSystem`**: an iterate that is a covering of degree at most `D` between the rings, and takes the circle to the circle, gives a system with `n ≤ D`.
* **`RingSystem.width_above_le`**: the Wave Lemma: the arcs above each side have width at most `56 n / h + 3 h`, where `1 / h` is the width of `V ∖ T`.

What is left for the sides of the small Julia sets is one statement on angles: that each side contains two parts that are mapped to sides, not both in one interval shorter than a period (`land₁`, `land₂`, `hull`).
-/

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Waves

open MLC.Foundations

noncomputable section

namespace RingSystem

variable {r r' h : ℝ} {H H' : Set ℂ} {θ Λ ψ φ : ℂ → ℂ} {n : ℕ} (S : RingSystem r r' h H H' θ Λ ψ φ n)
include S

/-- **Away from the ends** the height is away from `0` and `h`. -/
lemma exists_bounds {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ cover H, ρ ≤ infDist (exp (2 * π * I * z)) H → η ≤ z.im → c ≤ (ψ z).im ∧ (ψ z).im ≤ h - c := by
  have hpi := Real.two_pi_pos
  have hne : H.Nonempty := ⟨0, S.inner.ball (mem_closedBall_self S.inner.pos.le)⟩
  set y₀ : ℝ := -(Real.log r / (2 * π)) with hy₀
  have hbd : ∀ z ∈ cover H, z.im ≤ y₀ := fun z hz => by
    by_contra h1
    refine hz.2 (S.inner.ball (mem_closedBall_zero_iff.2 ?_))
    rw [norm_exp_two_pi, ← Real.le_log_iff_exp_le S.inner.pos]
    have h2 : y₀ * (2 * π) ≤ z.im * (2 * π) := mul_le_mul_of_nonneg_right (not_le.1 h1).le hpi.le
    have h3 : y₀ * (2 * π) = -Real.log r := by rw [hy₀]; field_simp
    linarith
  set A : Set ℂ := (Icc (0 : ℝ) 1 ×ℂ Icc η y₀) ∩ {z | ρ ≤ infDist (exp (2 * π * I * z)) H} with hA
  have hAc : IsCompact A := (isCompact_Icc.reProdIm isCompact_Icc).inter_right (isClosed_le continuous_const ((continuous_infDist_pt H).comp continuous_exp_two_pi))
  have hAs : A ⊆ cover H := fun z hz => ⟨mem_ball_zero_iff.2 (norm_exp_lt_one (hη.trans_le hz.1.2.1)), fun h1 => by
    have h2 : ρ ≤ infDist (exp (2 * π * I * z)) H := hz.2
    rw [infDist_zero_of_mem h1] at h2
    linarith⟩
  -- every point moves into `A`
  have hmove : ∀ z ∈ cover H, ρ ≤ infDist (exp (2 * π * I * z)) H → η ≤ z.im → ∃ x ∈ A, (ψ x).im = (ψ z).im := fun z hz h1 h2 => by
    refine ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [add_re, intCast_re]; push_cast; linarith [Int.floor_le z.re]
    · simp only [add_re, intCast_re]; push_cast; linarith [Int.lt_floor_add_one z.re]
    · simpa using ⟨h2, hbd z hz⟩
    · rw [mem_ofPred_eq, mul_add, exp_add, mul_comm (2 * π * I : ℂ) ((-⌊z.re⌋ : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
      exact h1
    · rw [strip_add_int S.add hz]
      simp
  rcases A.eq_empty_or_nonempty with he | hAne
  · refine ⟨1, one_pos, fun z hz h1 h2 => ?_⟩
    obtain ⟨x, hx, -⟩ := hmove z hz h1 h2
    rw [he] at hx
    exact hx.elim
  have hcont : ContinuousOn (fun z => (ψ z).im) A := Complex.continuous_im.comp_continuousOn (S.hol.continuousOn.mono hAs)
  obtain ⟨x₁, hx₁, hmin⟩ := hAc.exists_isMinOn hAne hcont
  obtain ⟨x₂, hx₂, hmax⟩ := hAc.exists_isMaxOn hAne hcont
  have h1 := (S.bij.mapsTo (hAs hx₁)).1
  have h2 := (S.bij.mapsTo (hAs hx₂)).2
  refine ⟨min (ψ x₁).im (h - (ψ x₂).im), lt_min h1 (by linarith), fun z hz h3 h4 => ?_⟩
  obtain ⟨x, hx, e⟩ := hmove z hz h3 h4
  have a1 : (ψ x₁).im ≤ (ψ x).im := hmin hx
  have a2 : (ψ x).im ≤ (ψ x₂).im := hmax hx
  rw [← e]
  exact ⟨(min_le_left _ _).trans a1, by linarith [min_le_right (ψ x₁).im (h - (ψ x₂).im)]⟩

/-- Near the upper side of the strip the height after the iterate is near `h`. -/
lemma near_top {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ cover H, h - c < (ψ z).im → h - δ < level φ θ H' h (exp (2 * π * I * z)) := by
  have hh := S.h_pos
  have hHc : IsCompact H := Metric.isCompact_of_isClosed_isBounded S.inner.closed (isBounded_ball.subset S.inner.sub)
  have hO : IsOpen {t | h - δ < level φ θ H' h t} := isOpen_lt continuous_const S.continuous_level
  obtain ⟨ρ, hρ, hρ2⟩ := hHc.exists_thickening_subset_open hO fun t ht => by rw [mem_ofPred_eq, level_of_mem (S.sub ht)]; linarith
  obtain ⟨η, hη, hlow⟩ := exists_low S.inner S.hol S.bij S.add (half_pos hh)
  obtain ⟨c, hc, hb⟩ := S.exists_bounds hρ hη
  have hne : H.Nonempty := ⟨0, S.inner.ball (mem_closedBall_self S.inner.pos.le)⟩
  refine ⟨min c (h / 2), lt_min hc (half_pos hh), fun z hz h1 => ?_⟩
  by_cases h2 : infDist (exp (2 * π * I * z)) H < ρ
  · exact hρ2 ((mem_thickening_iff_infDist_lt hne).2 h2)
  · exfalso
    have h3 : η ≤ z.im := by
      by_contra h4
      have := (hlow z (cover_im_pos hz) (not_le.1 h4)).2
      linarith [min_le_right c (h / 2)]
    linarith [(hb z hz (not_lt.1 h2) h3).2, min_le_left c (h / 2)]

/-- Near the line the height after the iterate is near `0`. -/
lemma near_line {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ cover H, (ψ z).im < c → level φ θ H' h (exp (2 * π * I * z)) < δ := by
  have hh := S.h_pos
  have hpi := Real.two_pi_pos
  have hK := S.isCompact_le_level hδ
  -- the superlevel set is in a smaller disc
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 < m ∧ m < 1 ∧ ∀ t, δ ≤ level φ θ H' h t → ‖t‖ ≤ m := by
    rcases {t | δ ≤ level φ θ H' h t}.eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun t ht => ((he ▸ (show t ∈ {t | δ ≤ level φ θ H' h t} from ht) : t ∈ (∅ : Set ℂ))).elim⟩
    obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have h1 : ‖t₀‖ < 1 := by
      rcases S.level_cases t₀ with ⟨⟨s, hs, e⟩, -⟩ | ⟨z, hz, e, -⟩ | ⟨-, e⟩
      · rw [← e]; exact mem_ball_zero_iff.1 (S.disc.maps (S.inner'.sub hs))
      · rw [← e]; exact mem_ball_zero_iff.1 (S.disc.maps hz.1)
      · rw [mem_ofPred_eq, e] at ht₀; linarith
    obtain ⟨m, hm1, hm2⟩ := exists_between h1
    exact ⟨m, (norm_nonneg _).trans_lt hm1, hm2, fun t ht => (hmax ht).trans hm1.le⟩
  set η : ℝ := -Real.log m / (2 * π) with hη
  have hηp : 0 < η := div_pos (neg_pos.2 (Real.log_neg hm0 hm1)) hpi
  obtain ⟨ρ, hρ, hhigh⟩ := exists_high S.inner S.hol S.bij S.add (half_pos hh) (by linarith)
  obtain ⟨c, hc, hb⟩ := S.exists_bounds hρ (half_pos hηp)
  refine ⟨min c (h / 2), lt_min hc (half_pos hh), fun z hz h1 => ?_⟩
  by_contra h2
  have h3 := hm _ (not_lt.1 h2)
  have h4 : η / 2 ≤ z.im := by
    rw [norm_exp_two_pi, ← Real.le_log_iff_exp_le hm0] at h3
    have h5 : η * (2 * π) = -Real.log m := by rw [hη]; field_simp
    have h6 : η * (2 * π) ≤ z.im * (2 * π) := by linarith
    linarith [le_of_mul_le_mul_right h6 hpi]
  have h7 : ρ ≤ infDist (exp (2 * π * I * z)) H := by
    by_contra h8
    have := hhigh z hz (not_le.1 h8)
    linarith [min_le_right c (h / 2)]
  linarith [(hb z hz h7 h4).1, min_le_left c (h / 2)]

/-- The part of the disc where the height after the iterate is more than `κ`, with `H'`, is connected. -/
lemma isPreconnected_highPart {κ : ℝ} (hκ : 0 ≤ κ) (hκh : κ < h) : IsPreconnected (highPart φ H' κ) := by
  set R : Set ℂ := (fun z => exp (2 * π * I * z)) '' {z | z ∈ cover H' ∧ κ < (φ z).im} with hR
  have hRp : IsPreconnected R := by
    refine IsPreconnected.image ?_ _ continuous_exp_two_pi.continuousOn
    set ω := Function.invFunOn φ (cover H') with hω
    have hωd : ContinuousOn ω (strip h) := by
      have := (S.hol'.invFunOn (isOpen_cover S.inner') S.bij'.injOn).continuousOn
      rwa [S.bij'.image_eq] at this
    have he : {z | z ∈ cover H' ∧ κ < (φ z).im} = ω '' {w | κ < w.im ∧ w.im < h} := by
      ext z
      constructor
      · rintro ⟨hz, h1⟩
        exact ⟨φ z, ⟨h1, (S.bij'.mapsTo hz).2⟩, S.bij'.injOn.leftInvOn_invFunOn hz⟩
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        have hw : w ∈ strip h := ⟨hκ.trans_lt h1, h2⟩
        exact ⟨Function.invFunOn_mem (S.bij'.surjOn hw), by rw [Function.invFunOn_eq (S.bij'.surjOn hw)]; exact h1⟩
    rw [he]
    exact ((convex_halfSpace_im_gt κ).inter (convex_halfSpace_im_lt h)).isPreconnected.image _ (hωd.mono fun w hw => ⟨hκ.trans_lt hw.1, hw.2⟩)
  have hopen := S.isOpen_highPart hκh
  change IsPreconnected (H' ∪ R)
  change IsOpen (H' ∪ R) at hopen
  by_cases hlim : ∃ p ∈ H', p ∈ closure R
  · obtain ⟨p, hp, hpc⟩ := hlim
    have h1 : IsPreconnected (insert p R) := hRp.subset_closure (subset_insert _ _) (insert_subset hpc subset_closure)
    have h2 := IsPreconnected.union p hp (mem_insert p R) S.inner'.conn h1
    rwa [union_insert, insert_eq_of_mem (show p ∈ H' ∪ R from .inl hp)] at h2
  · push Not at hlim
    exfalso
    have hHo : IsOpen H' := by
      have : H' = (H' ∪ R) \ closure R := by
        ext p
        exact ⟨fun h => ⟨.inl h, hlim p h⟩, fun h => h.1.resolve_right fun h' => h.2 (subset_closure h')⟩
      rw [this]
      exact hopen.sdiff isClosed_closure
    have hne : H'.Nonempty := ⟨0, S.inner'.ball (mem_closedBall_self S.inner'.pos.le)⟩
    have huniv := (isClopen_iff.1 ⟨S.inner'.closed, hHo⟩).resolve_left hne.ne_empty
    have := S.inner'.sub (huniv ▸ mem_univ (1 : ℂ))
    simp at this

omit S in
/-- The height after the iterate in the coordinate of the strip, continued by `h` above the strip. -/
def height (φ θ ψ : ℂ → ℂ) (H H' : Set ℂ) (h : ℝ) (w : ℂ) : ℝ := by
  classical
  exact if w.im < h then level φ θ H' h (exp (2 * π * I * Function.invFunOn ψ (cover H) w)) else h

lemma height_psi {z : ℂ} (hz : z ∈ cover H) : height φ θ ψ H H' h (ψ z) = level φ θ H' h (exp (2 * π * I * z)) := by
  rw [height, ite_eq_left (S.bij.mapsTo hz).2, S.bij.injOn.leftInvOn_invFunOn hz]

omit S in
lemma height_of_le {w : ℂ} (hw : h ≤ w.im) : height φ θ ψ H H' h w = h := by rw [height, ite_eq_right (not_lt.2 hw)]

lemma height_le (w : ℂ) : height φ θ ψ H H' h w ≤ h := by
  rw [height]
  split_ifs
  exacts [(S.level_mem _).2, le_rfl]

/-- The points of the strip are values of `ψ`. -/
lemma exists_psi_eq {w : ℂ} (hw0 : 0 < w.im) (hw : w.im < h) : ∃ z ∈ cover H, ψ z = w := S.bij.surjOn ⟨hw0, hw⟩

lemma continuousOn_height : ContinuousOn (height φ θ ψ H H' h) upper := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_ge w.im h with h1 | h1
  · have hs : w ∈ strip h := ⟨hw, h1⟩
    have hχ : ContinuousAt (Function.invFunOn ψ (cover H)) w := by
      have := (S.hol.invFunOn (isOpen_cover S.inner) S.bij.injOn).continuousOn
      rw [S.bij.image_eq] at this
      exact this.continuousAt ((isOpen_strip h).mem_nhds hs)
    have h2 : ContinuousAt (fun w => level φ θ H' h (exp (2 * π * I * Function.invFunOn ψ (cover H) w))) w := (S.continuous_level.comp continuous_exp_two_pi).continuousAt.comp hχ
    refine h2.congr ?_
    filter_upwards [(isOpen_strip h).mem_nhds hs] with x hx
    rw [height, ite_eq_left hx.2]
  · rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨c, hc, hc2⟩ := S.near_top hε
    have hO : IsOpen {x : ℂ | max 0 (h - c) < x.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hO.mem_nhds (show max 0 (h - c) < w.im from max_lt hw (by linarith))] with x hx
    have hx' : max 0 (h - c) < x.im := hx
    rw [height_of_le h1, Real.dist_eq, abs_lt]
    have h3 := S.height_le x
    refine ⟨?_, by linarith⟩
    rcases lt_or_ge x.im h with h4 | h4
    · obtain ⟨z, hz, rfl⟩ := S.exists_psi_eq ((le_max_left _ _).trans_lt hx') h4
      rw [S.height_psi hz]
      linarith [hc2 z hz ((le_max_right _ _).trans_lt hx')]
    · rw [height_of_le h4]; linarith

lemma tendsto_height (x : ℝ) : Tendsto (height φ θ ψ H H' h) (𝓝[upper] (x : ℂ)) (𝓝 0) := by
  have hh := S.h_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, hc2⟩ := S.near_line hε
  have hO : IsOpen {w : ℂ | w.im < min c h} := isOpen_lt Complex.continuous_im continuous_const
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (show (x : ℂ).im < min c h by rw [ofReal_im]; exact lt_min hc hh)), self_mem_nhdsWithin] with w hw hw0
  have hw' : w.im < min c h := hw
  obtain ⟨z, hz, rfl⟩ := S.exists_psi_eq hw0 (hw'.trans_le (min_le_right _ _))
  rw [S.height_psi hz, Real.dist_eq, sub_zero, abs_of_nonneg (S.level_mem _).1]
  exact hc2 z hz (hw'.trans_le (min_le_left _ _))

/-- **The upper part is connected.** -/
lemma isPreconnected_height {κ : ℝ} (hκ : 0 < κ) (hκh : κ < h) : IsPreconnected {w | w ∈ upper ∧ κ < height φ θ ψ H H' h w} := by
  have hh := S.h_pos
  set W : Set ℂ := {w | w ∈ upper ∧ κ < height φ θ ψ H H' h w} with hW
  -- the points near and above the upper side
  obtain ⟨c, hc, hc2⟩ := S.near_top (sub_pos.2 hκh)
  set y : ℝ := max (h / 2) (h - c) with hy
  have hyh : y < h := max_lt (by linarith) (by linarith)
  have hy0 : 0 < y := (half_pos hh).trans_le (le_max_left _ _)
  have htop : {w : ℂ | y < w.im} ⊆ W := fun w hw => by
    have hw' : y < w.im := hw
    have hw0 : 0 < w.im := hy0.trans hw'
    refine ⟨hw0, ?_⟩
    rcases lt_or_ge w.im h with h1 | h1
    · obtain ⟨z, hz, rfl⟩ := S.exists_psi_eq hw0 h1
      rw [S.height_psi hz]
      have := hc2 z hz ((le_max_right _ _).trans_lt hw')
      linarith
    · rw [height_of_le h1]; exact hκh
  have htopc : IsPreconnected {w : ℂ | y < w.im} := (convex_halfSpace_im_gt y).isPreconnected
  -- the open set of the disc
  set X : Set ℂ := {t | κ < level φ θ H' h t} with hX
  have hXo : IsOpen X := isOpen_lt continuous_const S.continuous_level
  have hXc : IsPreconnected X := by
    have : X = θ '' highPart φ H' κ := by ext t; exact S.lt_level_iff hκ.le hκh t
    rw [this]
    exact (S.isPreconnected_highPart hκ.le hκh).image _ (S.disc.holo.continuousOn.mono (S.highPart_sub κ))
  have hXb : closedBall (0 : ℂ) r ⊆ X := fun t ht => by rw [hX, mem_ofPred_eq, level_of_mem (S.sub (S.inner.ball ht))]; exact hκh
  have hP := isPreconnected_exp_preimage hXo hXc S.inner.pos hXb
  -- a separation of the upper part gives one of the preimage of `X`
  have key : ∀ U V : Set ℂ, IsOpen U → IsOpen V → W ⊆ U ∪ V → W ∩ (U ∩ V) = ∅ → {w : ℂ | y < w.im} ⊆ U → W ⊆ U := by
    intro U V hU hV hUV hdis htU
    have hψo : ∀ {O : Set ℂ}, IsOpen O → IsOpen {z | z ∈ cover H ∧ ψ z ∈ O} := fun hO => S.hol.continuousOn.isOpen_inter_preimage (isOpen_cover S.inner) hO
    have hne : H.Nonempty := ⟨0, S.inner.ball (mem_closedBall_self S.inner.pos.le)⟩
    obtain ⟨ρ, hρ, hhigh⟩ := exists_high S.inner S.hol S.bij S.add (δ := h - y) (by linarith) (by linarith)
    set A : Set ℂ := {z | z ∈ cover H ∧ ψ z ∈ U} ∪ {z | infDist (exp (2 * π * I * z)) H < ρ} with hA
    set B : Set ℂ := {z | z ∈ cover H ∧ ψ z ∈ V} with hB
    have hAo : IsOpen A := (hψo hU).union (isOpen_lt ((continuous_infDist_pt H).comp continuous_exp_two_pi) continuous_const)
    have hBo : IsOpen B := hψo hV
    have hWm : ∀ z ∈ cover H, exp (2 * π * I * z) ∈ X → ψ z ∈ W := fun z hz h1 => ⟨(S.bij.mapsTo hz).1, by rw [S.height_psi hz]; exact h1⟩
    have hAB : ∀ z, exp (2 * π * I * z) ∈ X → z ∉ A ∩ B := by
      rintro z h1 ⟨h2 | h2, h3⟩
      · exact (hdis ▸ (⟨hWm z h2.1 h1, h2.2, h3.2⟩ : ψ z ∈ W ∩ (U ∩ V)) : ψ z ∈ (∅ : Set ℂ))
      · have h4 := hhigh z h3.1 h2
        have h5 : ψ z ∈ U := htU (show y < (ψ z).im by linarith)
        exact (hdis ▸ (⟨hWm z h3.1 h1, h5, h3.2⟩ : ψ z ∈ W ∩ (U ∩ V)) : ψ z ∈ (∅ : Set ℂ))
    have hcov : {z : ℂ | exp (2 * π * I * z) ∈ X} ⊆ A ∪ B := fun z hz => by
      by_cases h1 : exp (2 * π * I * z) ∈ H
      · exact .inl (.inr (by rw [mem_ofPred_eq, infDist_zero_of_mem h1]; exact hρ))
      · have h2 : exp (2 * π * I * z) ∈ ball (0 : ℂ) 1 := by
          rcases S.level_cases (exp (2 * π * I * z)) with ⟨⟨s, hs, e⟩, -⟩ | ⟨x, hx, e, -⟩ | ⟨-, e⟩
          · rw [← e]; exact S.disc.maps (S.inner'.sub hs)
          · rw [← e]; exact S.disc.maps hx.1
          · rw [mem_ofPred_eq, hX, mem_ofPred_eq, e] at hz; linarith
        have h3 : z ∈ cover H := ⟨h2, h1⟩
        rcases hUV (hWm z h3 hz) with h4 | h4
        exacts [.inl (.inl ⟨h3, h4⟩), .inr ⟨h3, h4⟩]
    have hpre : IsOpen {z : ℂ | exp (2 * π * I * z) ∈ X} := hXo.preimage continuous_exp_two_pi
    have hsub : {z : ℂ | exp (2 * π * I * z) ∈ X} ⊆ A := by
      obtain ⟨z₀, hz₀⟩ := exists_exp_eq (s := (r : ℂ)) (by exact_mod_cast S.inner.pos.ne')
      have h0 : exp (2 * π * I * z₀) ∈ H := S.inner.ball (by rw [hz₀, mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos S.inner.pos])
      have h1 := hP.subset_left_of_subset_union (hAo.inter hpre) (hBo.inter hpre) (disjoint_left.2 fun z h2 h3 => hAB z h2.2 ⟨h2.1, h3.1⟩) (fun z hz => (hcov hz).imp (fun h2 => ⟨h2, hz⟩) fun h2 => ⟨h2, hz⟩)
        ⟨z₀, show κ < level φ θ H' h (exp (2 * π * I * z₀)) by rw [level_of_mem (S.sub h0)]; exact hκh, .inr (by rw [mem_ofPred_eq, infDist_zero_of_mem h0]; exact hρ), by rw [mem_ofPred_eq, hX, mem_ofPred_eq, level_of_mem (S.sub h0)]; exact hκh⟩
      exact fun z hz => (h1 hz).1
    intro w hw
    rcases lt_or_ge w.im h with h1 | h1
    · obtain ⟨z, hz, rfl⟩ := S.exists_psi_eq hw.1 h1
      have h2 : exp (2 * π * I * z) ∈ X := by have := hw.2; rwa [S.height_psi hz] at this
      rcases hsub h2 with h3 | h3
      · exact h3.2
      · exact htU (show y < (ψ z).im by linarith [hhigh z hz h3])
    · exact htU (hyh.trans_le h1)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hUV hdis
  have htd : {w : ℂ | y < w.im} ∩ (U ∩ V) = ∅ := eq_empty_of_forall_notMem fun w hw => (hdis ▸ (⟨htop hw.1, hw.2⟩ : w ∈ W ∩ (U ∩ V)) : w ∈ (∅ : Set ℂ))
  rcases isPreconnected_iff_subset_of_disjoint.1 htopc U V hU hV (htop.trans hUV) htd with h1 | h1
  · exact .inl (key U V hU hV hUV hdis h1)
  · exact .inr (key V U hV hU (by rwa [union_comm]) (by rwa [inter_comm V U]) h1)

/-! ### The lift and the Wave Lemma -/

omit S in
/-- **The inverse of the iterate in the strip**: `ψ ∘ J ∘ φ⁻¹`, where `J` is the lift of the inclusion. -/
def back (ψ φ Λ : ℂ → ℂ) (H' : Set ℂ) (w : ℂ) : ℂ := ψ (line Λ 1 (Function.invFunOn φ (cover H') w))

/-- `back` is conformal on the strip, and the height after it is the height. -/
theorem back_spec : DifferentiableOn ℂ (back ψ φ Λ H') (strip h) ∧ InjOn (back ψ φ Λ H') (strip h) ∧ ∀ w ∈ strip h, height φ θ ψ H H' h (back ψ φ Λ H' w) = w.im := by
  set ω := Function.invFunOn φ (cover H') with hω
  have hωm : ∀ w ∈ strip h, ω w ∈ cover H' := fun w hw => Function.invFunOn_mem (S.bij'.surjOn hw)
  have hφω : ∀ w ∈ strip h, φ (ω w) = w := fun w hw => Function.invFunOn_eq (S.bij'.surjOn hw)
  have hωd : DifferentiableOn ℂ ω (strip h) := by
    have := S.hol'.invFunOn (isOpen_cover S.inner') S.bij'.injOn
    rwa [S.bij'.image_eq] at this
  have hu : ∀ z ∈ cover H', z ∈ upper := fun z hz => cover_im_pos hz
  have hJ : MapsTo (fun w => line Λ 1 (ω w)) (strip h) (cover H) := fun w hw => S.line_mem (hωm w hw)
  refine ⟨S.hol.comp (S.line_holo.comp hωd fun w hw => hu _ (hωm w hw)) hJ, fun w hw w' hw' e => ?_, fun w hw => ?_⟩
  · have h1 := S.line_inj (hu _ (hωm w hw)) (hu _ (hωm w' hw')) (S.bij.injOn (hJ hw) (hJ hw') e)
    rw [← hφω w hw, ← hφω w' hw']
    exact congrArg φ h1
  · rw [back, S.height_psi (hJ hw), S.exp_line (hu _ (hωm w hw)), S.level_theta (hωm w hw), hφω w hw]

/-- **The lift.** Every interval of the line, at most one period long, has a `Lift` to two intervals in which `back` has limits in it. -/
theorem exists_lift {κ a b a₁ b₁ a₂ b₂ : ℝ} (hκ : 0 < κ) (hκh : κ < h) (hab : b ≤ a + 1)
    (land₁ : ∀ τ ∈ Ioo a₁ b₁, ∃ t ∈ Ioo a b, Tendsto (back ψ φ Λ H') (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)))
    (land₂ : ∀ τ ∈ Ioo a₂ b₂, ∃ t ∈ Ioo a b, Tendsto (back ψ φ Λ H') (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)))
    (hull : 1 ≤ max b₁ b₂ - min a₁ a₂) : Nonempty (Lift κ h (7 * (n * h)) a b a₁ b₁ a₂ b₂) := by
  set ω := Function.invFunOn φ (cover H') with hω
  have hωm : ∀ w ∈ strip h, ω w ∈ cover H' := fun w hw => Function.invFunOn_mem (S.bij'.surjOn hw)
  have hφω : ∀ w ∈ strip h, φ (ω w) = w := fun w hw => Function.invFunOn_eq (S.bij'.surjOn hw)
  obtain ⟨hs1, hs2, hval⟩ := S.back_spec
  have hωφ : ∀ z ∈ cover H', ω (φ z) = z := fun z hz => S.bij'.injOn.leftInvOn_invFunOn hz
  have hu : ∀ z ∈ cover H', z ∈ upper := fun z hz => cover_im_pos hz
  have hJ : MapsTo (fun w => line Λ 1 (ω w)) (strip h) (cover H) := fun w hw => S.line_mem (hωm w hw)
  refine exists_lift_of_map S.pos hκh hab (G := back ψ φ Λ H') (v := height φ θ ψ H H' h) hs1 hs2 ?_ ?_ hval ?_ S.continuousOn_height S.tendsto_height (S.isPreconnected_height hκ hκh) ?_ land₁ land₂ hull
  · exact fun w hw => (S.bij.mapsTo (hJ hw)).1
  · intro w hw m
    have h1 : ω (w + (m : ℂ) * n) = ω w + m := by
      have h2 := S.add_int' (hωm w hw) m
      rw [hφω w hw] at h2
      rw [← h2]
      exact hωφ _ ((cover_add_int _ m).2 (hωm w hw))
    rw [back, back]
    change ψ (line Λ 1 (ω (w + (m : ℂ) * n))) = _
    rw [h1, line_add_int, strip_add_int S.add (hJ hw)]
  · intro w hw h1 h2
    have hwh : w.im < h := by
      by_contra h3
      rw [height_of_le (not_lt.1 h3)] at h2
      exact lt_irrefl _ h2
    obtain ⟨x, hx, rfl⟩ := S.exists_psi_eq hw hwh
    rw [S.height_psi hx] at h1 h2
    rcases S.level_cases (exp (2 * π * I * x)) with ⟨-, e⟩ | ⟨z, hz, e, -⟩ | ⟨-, e⟩
    · rw [e] at h2; exact absurd h2 (lt_irrefl _)
    · rw [← S.exp_line (hu z hz)] at e
      obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 e.symm
      have h3 : x = line Λ 1 (z + m) := by
        rw [line_add_int]
        have : 2 * π * I * x = 2 * π * I * (line Λ 1 z + m) := by rw [hm]; ring
        exact mul_left_cancel₀ two_pi_I_ne this
      have hzm := (cover_add_int z m).2 hz
      refine ⟨φ (z + m), S.bij'.mapsTo hzm, ?_⟩
      rw [back]
      change ψ (line Λ 1 (ω (φ (z + m)))) = ψ x
      rw [hωφ _ hzm, h3]
    · rw [e] at h1; exact absurd h1 (lt_irrefl _)
  · have h1 : (((h : ℝ) : ℂ) * I).im = h := by simp
    refine ⟨(h : ℂ) * I, by rw [upper, mem_ofPred_eq, h1]; exact S.h_pos, by rw [height_of_le h1.ge]; exact hκh, by rw [h1]; exact hκh⟩

/-- **The Wave Lemma.** Finitely many sides `(a i, b i)`, at most one period long; each contains the limits of `back` at translates of two sides whose hull is at least one period long. Then the arcs above each side have width at most `56 n / h + 3 h`, where `1 / h` is the width of `V ∖ T` and `n` at most the degree of the iterate. -/
theorem width_above_le {ι : Type*} [Finite ι] {a b s t : ι → ℝ} {α β : ι → ι} (hab : ∀ i, a i < b i) (hab' : ∀ i, b i ≤ a i + 1)
    (land₁ : ∀ i, ∀ τ ∈ Ioo (a (α i) + s i) (b (α i) + s i), ∃ x ∈ Ioo (a i) (b i), Tendsto (back ψ φ Λ H') (𝓝[strip h] (τ : ℂ)) (𝓝 (x : ℂ)))
    (land₂ : ∀ i, ∀ τ ∈ Ioo (a (β i) + t i) (b (β i) + t i), ∃ x ∈ Ioo (a i) (b i), Tendsto (back ψ φ Λ H') (𝓝[strip h] (τ : ℂ)) (𝓝 (x : ℂ)))
    (hull : ∀ i, 1 ≤ max (b (α i) + s i) (b (β i) + t i) - min (a (α i) + s i) (a (β i) + t i)) (i : ι) :
    width (above (h / 2) (a i) (b i)) ≤ ENNReal.ofReal (56 * n / h + 3 * h) := by
  have hh := S.h_pos
  have hw := wave_lemma (κ := h / 2) (h := h) (A := 7 * (n * h)) (by positivity) hab (fun i => S.exists_lift (by positivity) (by linarith) (hab' i) (land₁ i) (land₂ i) (hull i)) i
  refine hw.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp
  ring

end RingSystem

/-- **A covering of the rings gives a system.** `q` is the iterate in the coordinates of the complements: a holomorphic covering of `𝔻 ∖ H` by `𝔻 ∖ H'` whose fibres have at most `D` points, and that takes the points near the circle to points near the circle. -/
theorem exists_ringSystem {r r' : ℝ} {H H' : Set ℂ} (N : InnerSet r H) (N' : InnerSet r' H') {θ Λ : ℂ → ℂ} (T : DiscMap θ Λ) (hsub : H ⊆ θ '' H') {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1 \ H')) (hm : MapsTo q (ball 0 1 \ H') (ball 0 1 \ H))
    (hc : IsCoveringMap (hm.restrict q _ _)) {D : ℕ} (hD : ∀ t ∈ ball (0 : ℂ) 1 \ H, {s | s ∈ ball (0 : ℂ) 1 \ H' ∧ q s = t}.encard ≤ D)
    (hcirc : ∀ c < (1 : ℝ), ∃ m < (1 : ℝ), ∀ s ∈ ball (0 : ℂ) 1 \ H', m < ‖s‖ → c < ‖q s‖) :
    ∃ (h : ℝ) (ψ φ : ℂ → ℂ) (n : ℕ), RingSystem r r' h H H' θ Λ ψ φ n ∧ n ≤ D ∧ ∀ z ∈ cover H', ∃ x ∈ cover H, φ z = ψ x ∧ exp (2 * π * I * x) = q (exp (2 * π * I * z)) := by
  obtain ⟨h, hh, ψ, hψ, hψb, hψ1⟩ := exists_strip N
  have hfin : ∀ t, ((hm.restrict q _ _) ⁻¹' {t}).Finite := fun t => by
    have h1 : {s | s ∈ ball (0 : ℂ) 1 \ H' ∧ q s = t}.Finite := finite_of_encard_le_coe (hD t t.2)
    exact (h1.preimage Subtype.val_injective.injOn).subset fun s hs => ⟨s.2, congrArg Subtype.val hs⟩
  obtain ⟨Q, hQ, hQb, hQe, k, hk0, hk⟩ := exists_cover_lift N N' hq hm hc hfin
  have hkD : k.natAbs ≤ D := by
    obtain ⟨x, hx⟩ := (isSimplyConnected_cover N).nonempty
    have := (natAbs_le_encard N hQb hQe hk hx).trans (hD _ hx)
    exact_mod_cast this
  have hφ : DifferentiableOn ℂ (ψ ∘ Q) (cover H') := hψ.comp hQ hQb.mapsTo
  have hφb : BijOn (ψ ∘ Q) (cover H') (strip h) := hψb.comp hQb
  have hφ1 : ∀ z ∈ cover H', (ψ ∘ Q) (z + 1) = (ψ ∘ Q) z + k := fun z hz => by
    rw [Function.comp_apply, hk z hz, strip_add_int hψ1 (hQb.mapsTo hz)]
    rfl
  -- the translation is positive, since the circle goes to the circle
  have hkpos : 0 < k := by
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    swap
    · exact hpos
    exfalso
    have hpi := Real.two_pi_pos
    have hkr : (0 : ℝ) < -k := by have : (k : ℝ) < 0 := by exact_mod_cast hneg
                                  linarith
    have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hneg.ne
    -- otherwise the reflected coordinate would be near `0` at the circle
    set χ : ℂ → ℂ := fun z => ((ψ ∘ Q) z - h * I) / k with hχ
    have him : ∀ w : ℂ, ((w - h * I) / k).im = (h - w.im) / -k := fun w => by
      rw [← ofReal_intCast, div_ofReal_im, div_neg, ← neg_div]
      congr 1
      simp
    have hχb : BijOn χ (cover H') (strip (h / -k)) := by
      refine ⟨fun z hz => ?_, fun z hz w hw e => hφb.injOn hz hw (sub_left_injective ((div_left_inj₀ hkc).1 e)), fun w hw => ?_⟩
      · have h1 := hφb.mapsTo hz
        exact ⟨by simp only [hχ]; rw [him]; exact div_pos (by linarith [h1.2]) hkr, by simp only [hχ]; rw [him]; exact div_lt_div_of_pos_right (by linarith [h1.1]) hkr⟩
      · have h1 := (lt_div_iff₀ hkr).1 hw.2
        have h2 : (w * k + h * I).im = w.im * k + h := by rw [add_im, ← ofReal_intCast, im_mul_ofReal]; simp
        obtain ⟨z, hz, e⟩ := hφb.surjOn (show w * k + h * I ∈ strip h from ⟨by rw [h2]; linarith, by rw [h2]; nlinarith [hw.1]⟩)
        exact ⟨z, hz, by simp only [hχ]; rw [e, add_sub_cancel_right, mul_div_cancel_right₀ _ hkc]⟩
    have hχ1 : ∀ z ∈ cover H', χ (z + 1) = χ z + 1 := fun z hz => by
      simp only [hχ]
      rw [hφ1 z hz]
      field_simp
      ring
    obtain ⟨η, hη, hlow⟩ := exists_low N' ((hφ.sub_const _).div_const _) hχb hχ1 (div_pos (half_pos hh) hkr)
    obtain ⟨η₁, hη₁, hlow₁⟩ := exists_low N hψ hψb hψ1 (half_pos hh)
    obtain ⟨m, hm1, hm2⟩ := hcirc (Real.exp (-(2 * π * η₁))) (by rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity)
    obtain ⟨y, hyp, hyη, hym⟩ : ∃ y : ℝ, 0 < y ∧ y < η ∧ m < Real.exp (-(2 * π * y)) := by
      have hcont : Tendsto (fun y : ℝ => Real.exp (-(2 * π * y))) (𝓝[>] 0) (𝓝 1) := by
        have : Continuous fun y : ℝ => Real.exp (-(2 * π * y)) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨y, h2, h3⟩ := ((hcont.eventually (lt_mem_nhds hm1)).and (Ioo_mem_nhdsGT hη)).exists
      exact ⟨y, h3.1, h3.2, h2⟩
    have hyim : ((y : ℂ) * I).im = y := by simp
    obtain ⟨hzc, hz1⟩ := hlow ((y : ℂ) * I) (by rw [hyim]; exact hyp) (by rw [hyim]; exact hyη)
    rw [him] at hz1
    have h1 := (div_lt_div_iff_of_pos_right hkr).1 hz1
    have h2 := hm2 _ hzc (by rw [norm_exp_two_pi, hyim]; exact hym)
    rw [← hQe _ hzc, norm_exp_two_pi, Real.exp_lt_exp, neg_lt_neg_iff] at h2
    have h3 := (hlow₁ _ (cover_im_pos (hQb.mapsTo hzc)) (lt_of_mul_lt_mul_left h2 hpi.le)).2
    rw [Function.comp_apply] at h1
    linarith
  lift k to ℕ using hkpos.le
  refine ⟨h, ψ, ψ ∘ Q, k, ⟨N, N', T, hsub, hψ, hψb, hψ1, hφ, hφb, by exact_mod_cast hkpos, fun z hz => by rw [hφ1 z hz]; norm_cast⟩, by simpa using hkD, fun z hz => ⟨Q z, hQb.mapsTo hz, rfl, hQe z hz⟩⟩

end

end MLC.Waves

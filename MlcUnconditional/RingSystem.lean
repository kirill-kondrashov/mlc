import MlcUnconditional.CoverLift
import MlcUnconditional.RingEnds

/-!
# Two rings and an iterate between them, on their covers

Stage 3 of `docs/plans/bounded_satellites.md`: the data from which `WaveCovering.lean` gets the hypothesis `Lift` of the Wave Lemma. Nothing of the external project is imported.

`T ⊆ T'` are trees and `V' ⊆ V` discs around them. In the coordinates of the complements of `T` and `T'` the rings `V ∖ T` and `V' ∖ T'` are `𝔻 ∖ H` and `𝔻 ∖ H'`, the inclusion is an injective `θ` with `H ⊆ θ(H')`, and the iterate is a covering of finite degree between the rings, that takes the circle to the circle.

* `RingSystem`: these data on the covers: `ψ` is the coordinate of the cover of `𝔻 ∖ H` in the strip of height `h`, and `φ` the map of the cover of `𝔻 ∖ H'` onto the same strip that comes from the iterate, with `φ (z + 1) = φ z + n`.
* `RingSystem.level`: the height after the iterate, as a function on the plane: `h` on the image of `H'`, that is, outside `V'`, and `0` on `T'`. **`RingSystem.continuous_level`**: it is continuous.
-/

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Waves

open MLC.Foundations

noncomputable section

lemma exists_exp_eq {s : ℂ} (hs : s ≠ 0) : ∃ z, exp (2 * π * I * z) = s := ⟨Complex.log s / (2 * π * I), by rw [mul_div_cancel₀ _ two_pi_I_ne, exp_log hs]⟩

/-- **The data of the Wave Lemma on the covers.** -/
structure RingSystem (r r' h : ℝ) (H H' : Set ℂ) (θ Λ ψ φ : ℂ → ℂ) (n : ℕ) : Prop where
  inner : InnerSet r H
  inner' : InnerSet r' H'
  disc : DiscMap θ Λ
  sub : H ⊆ θ '' H'
  hol : DifferentiableOn ℂ ψ (cover H)
  bij : BijOn ψ (cover H) (strip h)
  add : ∀ z ∈ cover H, ψ (z + 1) = ψ z + 1
  hol' : DifferentiableOn ℂ φ (cover H')
  bij' : BijOn φ (cover H') (strip h)
  pos : 0 < n
  add' : ∀ z ∈ cover H', φ (z + 1) = φ z + n

namespace RingSystem

variable {r r' h : ℝ} {H H' : Set ℂ} {θ Λ ψ φ : ℂ → ℂ} {n : ℕ} (S : RingSystem r r' h H H' θ Λ ψ φ n)
include S

/-- The coordinate after division by `n`. -/
lemma scaled : DifferentiableOn ℂ (fun z => φ z / n) (cover H') ∧ BijOn (fun z => φ z / n) (cover H') (strip (h / n)) ∧ ∀ z ∈ cover H', φ (z + 1) / n = φ z / n + 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast S.pos
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast S.pos.ne'
  have him : ∀ w : ℂ, (w / n).im = w.im / n := fun w => by rw [← ofReal_natCast, div_ofReal_im]
  refine ⟨S.hol'.div_const _, ⟨fun z hz => ?_, fun z hz w hw e => S.bij'.injOn hz hw ((div_left_inj₀ hnc).1 e), fun w hw => ?_⟩, fun z hz => by rw [S.add' z hz, add_div, div_self hnc]⟩
  · have := S.bij'.mapsTo hz
    exact ⟨by rw [him]; exact div_pos this.1 hn, by rw [him]; exact div_lt_div_of_pos_right this.2 hn⟩
  · obtain ⟨z, hz, e⟩ := S.bij'.surjOn (show w * n ∈ strip h by
      have e : (w * n).im = w.im * n := by rw [← ofReal_natCast, im_mul_ofReal]
      exact ⟨by rw [e]; exact mul_pos hw.1 hn, by rw [e]; exact (lt_div_iff₀ hn).1 hw.2⟩)
    exact ⟨z, hz, by simp only [e]; rw [mul_div_cancel_right₀ _ hnc]⟩

/-- `φ` commutes with the integer translations. -/
lemma add_int' {z : ℂ} (hz : z ∈ cover H') (m : ℤ) : φ (z + m) = φ z + m * n := by
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast S.pos.ne'
  have := strip_add_int (ψ := fun z => φ z / n) S.scaled.2.2 hz m
  field_simp at this
  exact this

lemma h_pos : 0 < h := by
  obtain ⟨z, hz⟩ := (isSimplyConnected_cover S.inner').nonempty
  have := S.bij'.mapsTo hz
  linarith [this.1, this.2]

/-- `im φ` is small near the line. -/
lemma low' {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, 0 < z.im → z.im < η → z ∈ cover H' ∧ (φ z).im < δ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast S.pos
  obtain ⟨h1, h2, h3⟩ := S.scaled
  obtain ⟨η, hη, hl⟩ := exists_low S.inner' h1 h2 h3 (div_pos hδ hn)
  refine ⟨η, hη, fun z a b => ⟨(hl z a b).1, ?_⟩⟩
  have := (hl z a b).2
  rw [← ofReal_natCast, div_ofReal_im] at this
  exact (div_lt_div_iff_of_pos_right hn).1 this

/-- `im φ` is near `h` at `H'`. -/
lemma high' {δ : ℝ} (hδ : 0 < δ) (hδh : δ < h) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ cover H', infDist (exp (2 * π * I * z)) H' < ρ → h - δ < (φ z).im := by
  have hn : (0 : ℝ) < n := by exact_mod_cast S.pos
  obtain ⟨h1, h2, h3⟩ := S.scaled
  obtain ⟨ρ, hρ, hl⟩ := exists_high S.inner' h1 h2 h3 (div_pos hδ hn) (div_lt_div_of_pos_right hδh hn)
  refine ⟨ρ, hρ, fun z a b => ?_⟩
  have := hl z a b
  rw [← ofReal_natCast, div_ofReal_im, ← sub_div] at this
  exact (div_lt_div_iff_of_pos_right hn).1 this

/-! ### The inclusion on the covers -/

omit S in
lemma coord_one (z : ℂ) : coord 1 z = exp (2 * π * I * z) := by rw [coord, Nat.cast_one, div_one]

omit S in
lemma mem_ring_of_im {z : ℂ} (hz : 0 < z.im) : coord 1 z ∈ ring 0 := coord_mem_zero one_pos hz

/-- The lift of the inclusion covers `θ`. -/
lemma exp_line {z : ℂ} (hz : 0 < z.im) : exp (2 * π * I * line Λ 1 z) = θ (exp (2 * π * I * z)) := by
  rw [S.disc.ringMap.exp_line (mem_ring_of_im hz), coord_one]

/-- The points of the ring of `H'` go to points of the ring of `H`. -/
lemma theta_mem {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1 \ H') : θ s ∈ ball (0 : ℂ) 1 \ H := by
  refine ⟨S.disc.maps hs.1, fun h1 => ?_⟩
  obtain ⟨s', hs', e⟩ := S.sub h1
  exact hs.2 (S.disc.inj (S.inner'.sub hs') hs.1 e ▸ hs')

lemma line_mem {z : ℂ} (hz : z ∈ cover H') : line Λ 1 z ∈ cover H := by
  change exp (2 * π * I * line Λ 1 z) ∈ ball (0 : ℂ) 1 \ H
  rw [S.exp_line (cover_im_pos hz)]
  exact S.theta_mem hz

lemma line_holo : DifferentiableOn ℂ (line Λ 1) upper := S.disc.ringMap.line_holo fun _ hz => mem_ring_of_im hz

lemma line_inj : InjOn (line Λ 1) upper := S.disc.ringMap.line_inj one_pos fun _ hz => mem_ring_of_im hz

omit S in
lemma line_add_int (z : ℂ) (m : ℤ) : line Λ 1 (z + m) = line Λ 1 z + m := by
  have := RingMap.line_add (Λ := Λ) one_pos z m
  rwa [Nat.cast_one, mul_one] at this

/-! ### The height after the iterate, on the plane -/

omit S in
/-- The points of `𝔻` at which the height after the iterate is more than `c`, with `H'`. -/
def highPart (φ : ℂ → ℂ) (H' : Set ℂ) (c : ℝ) : Set ℂ := H' ∪ (fun z => exp (2 * π * I * z)) '' {z | z ∈ cover H' ∧ c < (φ z).im}

/-- The image of an open set of the cover is open. -/
lemma isOpen_image_exp {A : Set ℂ} (hA : IsOpen A) (hAc : A ⊆ cover H') : IsOpen ((fun z => exp (2 * π * I * z)) '' A) := by
  have h0 : (0 : ℂ) ∈ H' := S.inner'.ball (mem_closedBall_self S.inner'.pos.le)
  have h1 := (isCoveringMap_cover h0).isLocalHomeomorph.isOpenMap ((↑) ⁻¹' A) (hA.preimage continuous_subtype_val)
  have h2 : (fun z => exp (2 * π * I * z)) '' A = (↑) '' (coverMap H' '' ((↑) ⁻¹' A)) := by
    ext s
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, hAc hz⟩, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [h2]
  exact (isOpen_ball.sdiff S.inner'.closed).isOpenMap_subtype_val _ h1

lemma isOpen_im {U : Set ℝ} (hU : IsOpen U) : IsOpen {z | z ∈ cover H' ∧ (φ z).im ∈ U} :=
  (Complex.continuous_im.comp_continuousOn S.hol'.continuousOn).isOpen_inter_preimage (isOpen_cover S.inner') hU

lemma highPart_sub (c : ℝ) : highPart φ H' c ⊆ ball 0 1 := by
  rintro s (hs | ⟨z, ⟨hz, -⟩, rfl⟩)
  exacts [S.inner'.sub hs, hz.1]

lemma isOpen_highPart {c : ℝ} (hc : c < h) : IsOpen (highPart φ H' c) := by
  have hh := S.h_pos
  have hd : 0 < min (h - c) (h / 2) := lt_min (by linarith) (by linarith)
  obtain ⟨ρ, hρ, hρ2⟩ := S.high' hd ((min_le_right _ _).trans_lt (by linarith))
  have hne : H'.Nonempty := ⟨0, S.inner'.ball (mem_closedBall_self S.inner'.pos.le)⟩
  have he : highPart φ H' c = (thickening ρ H' ∩ ball 0 1) ∪ (fun z => exp (2 * π * I * z)) '' {z | z ∈ cover H' ∧ c < (φ z).im} := by
    refine Subset.antisymm (union_subset_union_left _ fun s hs => ⟨self_subset_thickening hρ H' hs, S.inner'.sub hs⟩) (union_subset (fun s hs => ?_) subset_union_right)
    by_cases h1 : s ∈ H'
    · exact .inl h1
    · obtain ⟨z, rfl⟩ := exists_exp_eq fun h2 : s = 0 => h1 (by rw [h2]; exact S.inner'.ball (mem_closedBall_self S.inner'.pos.le))
      have hz : z ∈ cover H' := ⟨hs.2, h1⟩
      refine .inr ⟨z, ⟨hz, ?_⟩, rfl⟩
      have := hρ2 z hz ((mem_thickening_iff_infDist_lt hne).1 hs.1)
      linarith [min_le_left (h - c) (h / 2)]
  rw [he]
  exact (isOpen_thickening.inter isOpen_ball).union (S.isOpen_image_exp (S.isOpen_im (isOpen_Ioi (a := c))) fun z hz => hz.1)

omit S in
/-- **The height after the iterate**, as a function on the plane. -/
def level (φ θ : ℂ → ℂ) (H' : Set ℂ) (h : ℝ) (t : ℂ) : ℝ := by
  classical
  exact if t ∈ θ '' H' then h else if ht : ∃ z ∈ cover H', θ (exp (2 * π * I * z)) = t then (φ ht.choose).im else 0

omit S in
lemma level_of_mem {t : ℂ} (ht : t ∈ θ '' H') : level φ θ H' h t = h := by rw [level, ite_eq_left ht]

lemma level_theta {z : ℂ} (hz : z ∈ cover H') : level φ θ H' h (θ (exp (2 * π * I * z))) = (φ z).im := by
  have h1 : θ (exp (2 * π * I * z)) ∉ θ '' H' := by
    rintro ⟨s, hs, e⟩
    exact hz.2 (S.disc.inj (S.inner'.sub hs) hz.1 e ▸ hs)
  have h2 : ∃ w ∈ cover H', θ (exp (2 * π * I * w)) = θ (exp (2 * π * I * z)) := ⟨z, hz, rfl⟩
  rw [level, ite_eq_right h1, dite_eq_left h2]
  obtain ⟨hw, e⟩ := h2.choose_spec
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (S.disc.inj hw.1 hz.1 e)
  have h3 : h2.choose = z + m := by
    have : 2 * π * I * h2.choose = 2 * π * I * (z + m) := by rw [hm]; ring
    exact mul_left_cancel₀ two_pi_I_ne this
  rw [h3, S.add_int' hz]
  simp

lemma level_of_notMem {t : ℂ} (ht : t ∉ θ '' ball 0 1) : level φ θ H' h t = 0 := by
  have h1 : t ∉ θ '' H' := fun h1 => ht (image_mono S.inner'.sub h1)
  have h2 : ¬ ∃ z ∈ cover H', θ (exp (2 * π * I * z)) = t := fun ⟨z, hz, e⟩ => ht ⟨_, hz.1, e⟩
  rw [level, ite_eq_right h1, dite_eq_right h2]

/-- The three cases. -/
lemma level_cases (t : ℂ) : (t ∈ θ '' H' ∧ level φ θ H' h t = h) ∨ (∃ z ∈ cover H', θ (exp (2 * π * I * z)) = t ∧ level φ θ H' h t = (φ z).im) ∨ (t ∉ θ '' ball 0 1 ∧ level φ θ H' h t = 0) := by
  by_cases h1 : t ∈ θ '' H'
  · exact .inl ⟨h1, level_of_mem h1⟩
  by_cases h2 : t ∈ θ '' ball 0 1
  · obtain ⟨s, hs, rfl⟩ := h2
    have hsH : s ∉ H' := fun h3 => h1 ⟨s, h3, rfl⟩
    obtain ⟨z, rfl⟩ := exists_exp_eq fun h2 : s = 0 => hsH (by rw [h2]; exact S.inner'.ball (mem_closedBall_self S.inner'.pos.le))
    exact .inr (.inl ⟨z, ⟨hs, hsH⟩, rfl, S.level_theta ⟨hs, hsH⟩⟩)
  · exact .inr (.inr ⟨h2, S.level_of_notMem h2⟩)

lemma level_mem (t : ℂ) : 0 ≤ level φ θ H' h t ∧ level φ θ H' h t ≤ h := by
  have hh := S.h_pos
  rcases S.level_cases t with ⟨-, e⟩ | ⟨z, hz, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact ⟨hh.le, le_rfl⟩
  · exact ⟨(S.bij'.mapsTo hz).1.le, (S.bij'.mapsTo hz).2.le⟩
  · exact ⟨le_rfl, hh.le⟩

lemma lt_level_iff {c : ℝ} (hc0 : 0 ≤ c) (hc : c < h) (t : ℂ) : c < level φ θ H' h t ↔ t ∈ θ '' highPart φ H' c := by
  constructor
  · intro h1
    rcases S.level_cases t with ⟨⟨s, hs, e⟩, -⟩ | ⟨z, hz, e, e'⟩ | ⟨-, e⟩
    · exact ⟨s, .inl hs, e⟩
    · exact ⟨_, .inr ⟨z, ⟨hz, e' ▸ h1⟩, rfl⟩, e⟩
    · rw [e] at h1; linarith
  · rintro ⟨s, hs | ⟨z, ⟨hz, h1⟩, rfl⟩, rfl⟩
    · rw [level_of_mem ⟨s, hs, rfl⟩]; exact hc
    · simp only; rw [S.level_theta hz]; exact h1

/-- The superlevel sets are compact. -/
lemma isCompact_le_level {c : ℝ} (hc0 : 0 < c) : IsCompact {t | c ≤ level φ θ H' h t} := by
  rcases lt_or_ge h c with hch | hch
  · have : {t | c ≤ level φ θ H' h t} = ∅ := eq_empty_of_forall_notMem fun t ht => absurd ((S.level_mem t).2.trans_lt hch) (not_lt.2 ht)
    rw [this]
    exact isCompact_empty
  -- the part of the disc
  set K : Set ℂ := ball 0 1 \ (fun z => exp (2 * π * I * z)) '' {z | z ∈ cover H' ∧ (φ z).im < c} with hK
  have hO : IsOpen ((fun z => exp (2 * π * I * z)) '' {z | z ∈ cover H' ∧ (φ z).im < c}) := S.isOpen_image_exp (S.isOpen_im (isOpen_Iio (a := c))) fun z hz => hz.1
  obtain ⟨η, hη, hlow⟩ := S.low' hc0
  have hpi := Real.two_pi_pos
  set m : ℝ := Real.exp (-(2 * π * η)) with hm
  have hm1 : m < 1 := by rw [hm, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hKm : K ⊆ closedBall 0 m := by
    rintro s ⟨hs, hs2⟩
    by_contra h1
    rw [mem_closedBall_zero_iff, not_le] at h1
    have hs0 : s ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans h1)
    obtain ⟨z, rfl⟩ := exists_exp_eq hs0
    have hz0 : 0 < z.im := by
      have h2 := mem_ball_zero_iff.1 hs
      rw [norm_exp_two_pi, Real.exp_lt_one_iff, neg_lt_zero] at h2
      exact (pos_iff_pos_of_mul_pos h2).1 hpi
    have hz1 : z.im < η := by
      rw [norm_exp_two_pi, hm, Real.exp_lt_exp, neg_lt_neg_iff] at h1
      exact lt_of_mul_lt_mul_left h1 hpi.le
    exact hs2 ⟨z, hlow z hz0 hz1, rfl⟩
  have hKe : K = closedBall 0 m \ (fun z => exp (2 * π * I * z)) '' {z | z ∈ cover H' ∧ (φ z).im < c} :=
    Subset.antisymm (fun s hs => ⟨hKm hs, hs.2⟩) fun s hs => ⟨closedBall_subset_ball hm1 hs.1, hs.2⟩
  have hKc : IsCompact K := by rw [hKe]; exact (isCompact_closedBall 0 m).diff hO
  have himg : {t | c ≤ level φ θ H' h t} = θ '' K := by
    ext t
    constructor
    · intro h1
      rcases S.level_cases t with ⟨⟨s, hs, e⟩, -⟩ | ⟨z, hz, e, e'⟩ | ⟨-, e⟩
      · exact ⟨s, ⟨S.inner'.sub hs, fun ⟨z, hz, e'⟩ => hz.1.2 (by simp only at e'; rw [e']; exact hs)⟩, e⟩
      · refine ⟨_, ⟨hz.1, ?_⟩, e⟩
        rintro ⟨z', ⟨hz', h2⟩, e2⟩
        have h3 := S.level_theta hz'
        simp only at e2
        rw [e2, e, e'] at h3
        have : c ≤ (φ z).im := e' ▸ h1
        linarith
      · rw [mem_ofPred_eq, e] at h1; linarith
    · rintro ⟨s, ⟨hs, hs2⟩, rfl⟩
      rcases S.level_cases (θ s) with ⟨-, e⟩ | ⟨z, hz, e, e'⟩ | ⟨h1, -⟩
      · rw [mem_ofPred_eq, e]; exact hch
      · rw [mem_ofPred_eq, e']
        by_contra h1
        exact hs2 ⟨z, ⟨hz, not_le.1 h1⟩, S.disc.inj hz.1 hs e⟩
      · exact absurd ⟨s, hs, rfl⟩ h1
  rw [himg]
  exact hKc.image_of_continuousOn (S.disc.holo.continuousOn.mono fun s hs => hs.1)

lemma isOpen_lt_level {c : ℝ} (hc0 : 0 ≤ c) (hc : c < h) : IsOpen {t | c < level φ θ H' h t} := by
  have : {t | c < level φ θ H' h t} = θ '' highPart φ H' c := by ext t; exact S.lt_level_iff hc0 hc t
  rw [this]
  exact TauCeti.isOpen_image_of_differentiableOn_of_injOn (S.isOpen_highPart hc) (S.disc.holo.mono (S.highPart_sub c)) (S.disc.inj.mono (S.highPart_sub c))

/-- **The height after the iterate is continuous on the plane.** -/
theorem continuous_level : Continuous (level φ θ H' h) := by
  refine OrderTopology.continuous_iff.2 fun c => ⟨?_, ?_⟩
  · change IsOpen {t | c < level φ θ H' h t}
    rcases lt_or_ge c 0 with hc | hc
    · rw [show {t | c < level φ θ H' h t} = univ from eq_univ_of_forall fun t => hc.trans_le (S.level_mem t).1]
      exact isOpen_univ
    rcases lt_or_ge c h with hc2 | hc2
    · exact S.isOpen_lt_level hc hc2
    · rw [show {t | c < level φ θ H' h t} = ∅ from eq_empty_of_forall_notMem fun t ht => absurd ((S.level_mem t).2.trans hc2) (not_le.2 ht)]
      exact isOpen_empty
  · change IsOpen {t | level φ θ H' h t < c}
    rcases le_or_gt c 0 with hc | hc
    · rw [show {t | level φ θ H' h t < c} = ∅ from eq_empty_of_forall_notMem fun t ht => absurd (hc.trans (S.level_mem t).1) (not_le.2 ht)]
      exact isOpen_empty
    · have : {t | level φ θ H' h t < c} = {t | c ≤ level φ θ H' h t}ᶜ := by ext t; simp
      rw [this]
      exact (S.isCompact_le_level hc).isClosed.isOpen_compl

end RingSystem

end

end MLC.Waves

import MlcUnconditional.ProperHalfPlane
import MlcUnconditional.QuasiAdditivity
import Mlc.Foundations.FRiemAut

/-!
# The Covering Lemma and the Quasi-Additivity Law in general domains

Step 5b of `docs/plans/covering_lemma.md`, for stage 7 of `docs/plans/bounded_satellites.md`. Both are of J. Kahn and M. Lyubich ([math/0505191](https://arxiv.org/abs/math/0505191)); the proof of the first follows K. Drach ([arXiv:2611.17326](https://arxiv.org/abs/2611.17326)). No code of Kurik, no result of Jaswal.

* `TestIn U h`: the test functions with compact support in `U`.
* `Chart U Φ Ψ`: conformal coordinates of `U` in the half plane; `Chart.test`, `Chart.energy`: test functions and energies are carried over.
* **`covering_proper`**: the Covering Lemma for a proper holomorphic map `f : U → V` between domains that are conformal to the disc.
* **`quasi_additivity_domain`**: the Quasi-Additivity Law in such a domain.
-/

open Set Metric Filter Complex MeasureTheory
open scoped ENNReal

namespace MLC.Covering

open Waves MLC.Foundations.Riem

/-- Test functions with compact support in `U`. -/
structure TestIn (U : Set ℂ) (h : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 h
  compact : HasCompactSupport h
  sub : tsupport h ⊆ U
  nonneg : ∀ z, 0 ≤ h z
  le_one : ∀ z, h z ≤ 1

lemma testIn_upper {h : ℂ → ℝ} : TestIn Waves.upper h ↔ Test h := ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- Conformal coordinates in both directions. -/
structure Iso (U W : Set ℂ) (Φ Ψ : ℂ → ℂ) : Prop where
  openU : IsOpen U
  openW : IsOpen W
  holo : DifferentiableOn ℂ Φ U
  holo' : DifferentiableOn ℂ Ψ W
  maps : MapsTo Φ U W
  maps' : MapsTo Ψ W U
  left : ∀ z ∈ U, Ψ (Φ z) = z
  right : ∀ w ∈ W, Φ (Ψ w) = w

variable {U V W : Set ℂ} {Φ Ψ Φ' Ψ' f : ℂ → ℂ} {w : ℂ → ℝ}

namespace Iso

lemma symm (h : Iso U W Φ Ψ) : Iso W U Ψ Φ := ⟨h.openW, h.openU, h.holo', h.holo, h.maps', h.maps, h.right, h.left⟩

lemma injOn (h : Iso U W Φ Ψ) : InjOn Φ U := fun z hz z' hz' e => by rw [← h.left z hz, e, h.left z' hz']

/-- The preimage of a compact set. -/
lemma isCompact_preimage (h : Iso U W Φ Ψ) {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ W) : IsCompact (U ∩ Φ ⁻¹' K) := by
  have e : U ∩ Φ ⁻¹' K = Ψ '' K := by
    ext z; constructor
    · rintro ⟨hz, hzK⟩; exact ⟨_, hzK, h.left z hz⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨h.maps' (hKW hy), by rw [mem_preimage, h.right y (hKW hy)]; exact hy⟩
  rw [e]; exact hK.image_of_continuousOn (h.holo'.continuousOn.mono hKW)

/-- **Test functions are carried over**, with energy at most the same. -/
lemma test (h : Iso U W Φ Ψ) (hw : TestIn W w) : TestIn U (pull U Φ w) ∧ energy (pull U Φ w) ≤ energy w := by
  have hc := h.isCompact_preimage hw.compact.isCompact hw.sub
  have hs := tsupport_pull_subset hc
  refine ⟨⟨contDiff_pull h.openU h.holo hw.smooth hc, hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans inter_subset_left, fun z => indicator_nonneg (fun z _ => hw.nonneg _) z, fun z => ?_⟩, ?_⟩
  · by_cases hz : z ∈ U
    · rw [pull_of_mem hz]; exact hw.le_one _
    · rw [pull, indicator_of_notMem hz]; exact zero_le_one
  · have h1 := energy_pull_le h.openU h.holo hw.smooth hc (d := 1) fun y => by
      rw [Nat.cast_one, encard_le_one_iff]
      rintro a b ⟨ha, e⟩ ⟨hb, e'⟩
      exact h.injOn ha hb (e.trans e'.symm)
    rwa [Nat.cast_one, one_mul] at h1

/-- Going back and forth. -/
lemma pull_pull (h : Iso U W Φ Ψ) (hw : TestIn U w) : pull U Φ (pull W Ψ w) = w := by
  funext z
  by_cases hz : z ∈ U
  · rw [pull_of_mem hz, pull_of_mem (h.maps hz), h.left z hz]
  · rw [pull, indicator_of_notMem hz]
    by_contra h0
    exact hz (hw.sub (subset_tsupport _ (Ne.symm h0)))

/-- **The energies are the same.** -/
lemma energy_eq (h : Iso U W Φ Ψ) (hw : TestIn U w) : energy (pull W Ψ w) = energy w := by
  refine le_antisymm (h.symm.test hw).2 ?_
  have h1 := (h.test (h.symm.test hw).1).2
  rwa [h.pull_pull hw] at h1

end Iso

/-- A domain conformal to the disc has coordinates in the half plane. -/
theorem exists_iso (hU : IsOpen U) {φ : ℂ → ℂ} (hφ : IsConformalOntoDisc U φ) : ∃ Φ Ψ, Iso U Waves.upper Φ Ψ ∧ (∀ z ∈ U, Φ z = cayley 1 (φ z)) ∧ ∀ w ∈ Waves.upper, φ (Ψ w) = uncayley w := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have hm : MapsTo φ U (ball 0 1) := fun z hz => h3 ▸ mem_image_of_mem φ hz
  set u := Function.invFunOn φ U with hu
  have hud : DifferentiableOn ℂ u (ball 0 1) := by rw [← h3]; exact h1.invFunOn hU h2
  have huU : ∀ t ∈ ball (0 : ℂ) 1, u t ∈ U := fun t ht => Function.invFunOn_mem (h3.symm ▸ ht : t ∈ φ '' U)
  have hφu : ∀ t ∈ ball (0 : ℂ) 1, φ (u t) = t := fun t ht => Function.invFunOn_eq (h3.symm ▸ ht : t ∈ φ '' U)
  have hunc : DifferentiableOn ℂ uncayley Waves.upper := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * I * w + 1) / (2 * I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
    exact h1.differentiableWithinAt
  refine ⟨cayley 1 ∘ φ, u ∘ uncayley, ⟨hU, isOpen_upper, (differentiableOn_cayley norm_one).comp h1 hm, hud.comp hunc fun z hz => uncayley_mem hz, hC.mapsTo.comp hm, fun z hz => huU _ (uncayley_mem hz), fun z hz => ?_, fun w hw => ?_⟩, fun z _ => rfl, fun w hw => hφu _ (uncayley_mem hw)⟩
  · simp only [Function.comp_apply]
    rw [uncayley_cayley (hm hz)]; exact h2.leftInvOn_invFunOn hz
  · simp only [Function.comp_apply]
    rw [hφu _ (uncayley_mem hw), cayley_uncayley hw]

/-- **The Quasi-Additivity Law in a domain conformal to the disc.** `A_j` are the islands, `v = 1` on all, `b_j = 1` on `A_j` and `0` on the others. -/
theorem quasi_additivity_domain : ∃ C : ℝ, 0 < C ∧ ∀ (V : Set ℂ) (φ : ℂ → ℂ), IsOpen V → IsConformalOntoDisc V φ → ∀ (ι : Type) [Fintype ι] (A : ι → Set ℂ) (v : ℂ → ℝ) (b : ι → ℂ → ℝ), (∀ j, IsPreconnected (A j)) → (∀ j, (A j).Nonempty) → (∀ j, A j ⊆ V) → TestIn V v → (∀ j, TestIn V (b j)) →
    (∀ j, ∀ z ∈ A j, v z = 1) → (∀ j, ∀ z ∈ A j, b j z = 1) → (∀ j k, j ≠ k → ∀ z ∈ A j, b k z = 0) →
    ∀ X Y ξ : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ ξ → energy v ≤ ENNReal.ofReal X → ∑ j, energy (b j) ≤ ENNReal.ofReal (ξ * Y) →
    (∀ h : ι → ℂ → ℝ, (∀ j, TestIn V (h j) ∧ ∀ z ∈ A j, h j z = 1) → ENNReal.ofReal Y ≤ ∑ j, energy (h j)) → Y ≤ C * Fintype.card ι ∨ Y ≤ C * (1 + ξ) * X := by
  obtain ⟨C, hC, H⟩ := quasi_additivity_width
  refine ⟨C, hC, fun V φ hV hφ ι _ A v b hA hAn hAV hv hb hvA hbA hb0 X Y ξ hX hY hξ hvX hbZ hYh => ?_⟩
  obtain ⟨Φ, Ψ, hI, -, -⟩ := exists_iso hV hφ
  -- values on the images of the islands
  have hval : ∀ (g : ℂ → ℝ) j, ∀ z ∈ A j, pull Waves.upper Ψ g (Φ z) = g z := fun g j z hz => by rw [pull_of_mem (hI.maps (hAV j hz)), hI.left z (hAV j hz)]
  refine H ι (fun j => Φ '' A j) (pull Waves.upper Ψ v) (fun j => pull Waves.upper Ψ (b j)) (fun j => (hA j).image _ (hI.holo.continuousOn.mono (hAV j))) (fun j => (hAn j).image _) (testIn_upper.1 (hI.symm.test hv).1) (fun j => testIn_upper.1 (hI.symm.test (hb j)).1)
    ?_ ?_ ?_ X Y ξ hX hY hξ ((hI.symm.test hv).2.trans hvX) ((Finset.sum_le_sum fun j _ => (hI.symm.test (hb j)).2).trans hbZ) fun h hh => ?_
  · rintro j _ ⟨z, hz, rfl⟩; rw [hval v j z hz, hvA j z hz]
  · rintro j _ ⟨z, hz, rfl⟩; rw [hval (b j) j z hz, hbA j z hz]
  · rintro j k hjk _ ⟨z, hz, rfl⟩; rw [hval (b k) j z hz, hb0 j k hjk z hz]
  · refine (hYh (fun j => pull V Φ (h j)) fun j => ⟨(hI.test (testIn_upper.2 (hh j).1)).1, fun z hz => ?_⟩).trans (Finset.sum_le_sum fun j _ => (hI.test (testIn_upper.2 (hh j).1)).2)
    rw [pull_of_mem (hAV j hz)]; exact (hh j).2 _ ⟨z, hz, rfl⟩

/-- **A proper holomorphic map in the coordinates** is a rational map of the explicit form, with at most as many poles as there are points in a fibre. -/
theorem exists_ratMap_coord {φ ψ : ℂ → ℂ} {D : ℕ} (hφ : IsConformalOntoDisc U φ) (hψ : IsConformalOntoDisc V ψ) (hf : DifferentiableOn ℂ f U) (hfm : MapsTo f U V) (hprop : ∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)) (hD : ∀ w : ℂ, {z | z ∈ U ∧ f z = w}.encard ≤ D)
    (hI : Iso U Waves.upper Φ Ψ) (hΨ : ∀ w ∈ Waves.upper, φ (Ψ w) = uncayley w) (hI' : Iso V Waves.upper Φ' Ψ') (hΦ' : ∀ z ∈ V, Φ' z = cayley 1 (ψ z)) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ℝ) (c ξ : ι → ℝ), 0 ≤ a ∧ (∀ j, 0 ≤ c j) ∧ 0 < a + ∑ j, c j ∧ Fintype.card ι ≤ D ∧ ∀ z ∈ Waves.upper, ratMap a b c ξ z = Φ' (f (Ψ z)) := by
  have hC1 := bijOn_cayley (ζ₁ := 1) norm_one
  have hφm : MapsTo φ U (ball 0 1) := fun z hz => hφ.2.2 ▸ mem_image_of_mem φ hz
  have hψm : MapsTo ψ V (ball 0 1) := fun z hz => hψ.2.2 ▸ mem_image_of_mem ψ hz
  -- the map in the disc
  set F : ℂ → ℂ := ψ ∘ f ∘ Ψ ∘ cayley 1 with hF
  have hdec : MapsTo (Ψ ∘ cayley 1) (ball 0 1) U := hI.maps'.comp hC1.mapsTo
  have hφΨ : ∀ z ∈ ball (0 : ℂ) 1, φ ((Ψ ∘ cayley 1) z) = z := fun z hz => by rw [Function.comp_apply, hΨ _ (hC1.mapsTo hz), uncayley_cayley hz]
  have hFm : MapsTo F (ball 0 1) (ball 0 1) := hψm.comp (hfm.comp hdec)
  have hFi : Blaschke.Inner F := by
    refine ⟨hψ.1.comp (hf.comp (hI.holo'.comp (differentiableOn_cayley norm_one) hC1.mapsTo) hdec) (hfm.comp hdec), fun z hz => (mem_ball_zero_iff.1 (hFm hz)).le, fun r hr => ?_⟩
    -- a compact part of `V` has a compact preimage
    set r' := max r 0 with hr'
    have hr1 : r' < 1 := max_lt hr one_pos
    have hsub : closedBall (0 : ℂ) r' ⊆ ball 0 1 := closedBall_subset_ball hr1
    have hK : IsCompact (V ∩ ψ ⁻¹' closedBall 0 r') := by
      have h1 := hI'.isCompact_preimage ((isCompact_closedBall (0 : ℂ) r').image_of_continuousOn ((differentiableOn_cayley norm_one).continuousOn.mono hsub)) (hC1.mapsTo.mono_left hsub).image_subset
      convert h1 using 1
      ext z
      simp only [mem_inter_iff, mem_preimage]
      refine and_congr_right fun hz => ?_
      rw [hΦ' z hz]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, e⟩ => by rwa [← hC1.injOn (hsub hy) (hψm hz) e]⟩
    have hK' := (hprop _ inter_subset_left hK).image_of_continuousOn (hφ.1.continuousOn.mono inter_subset_left)
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s, 0 ≤ s ∧ s < 1 ∧ φ '' (U ∩ f ⁻¹' (V ∩ ψ ⁻¹' closedBall 0 r')) ⊆ closedBall 0 s := by
      rcases (φ '' (U ∩ f ⁻¹' (V ∩ ψ ⁻¹' closedBall 0 r'))).eq_empty_or_nonempty with h0 | hne
      · exact ⟨0, le_rfl, one_pos, by rw [h0]; exact empty_subset _⟩
      obtain ⟨y, ⟨x, hx, rfl⟩, hmax⟩ := hK'.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖φ x‖, norm_nonneg _, mem_ball_zero_iff.1 (hφm hx.1), fun z hz => mem_closedBall_zero_iff.2 (hmax hz)⟩
    refine ⟨s, hs1, hs0, fun z hz1 hz2 => ?_⟩
    by_contra hle
    have hz := mem_ball_zero_iff.2 hz2
    have h1 : (Ψ ∘ cayley 1) z ∈ U ∩ f ⁻¹' (V ∩ ψ ⁻¹' closedBall 0 r') := ⟨hdec hz, hfm (hdec hz), mem_closedBall_zero_iff.2 ((not_lt.1 hle).trans (le_max_left _ _))⟩
    have h2 := mem_closedBall_zero_iff.1 (hs ⟨_, h1, rfl⟩)
    rw [hφΨ z hz] at h2
    linarith
  -- its explicit form in the half plane
  obtain ⟨ι, _, a, b, c, ξ, ha, hc, hpos, hform, hcard⟩ := Blaschke.exists_ratMap hFi hFm
  have hι : Fintype.card ι ≤ D := hcard D fun w => by
    refine le_trans (encard_le_encard_of_injOn (f := Ψ ∘ cayley 1) (t := {z | z ∈ U ∧ f z = (Ψ' ∘ cayley 1) w}) ?_ fun z hz z' hz' e => by rw [← hφΨ z hz.1, e, hφΨ z' hz'.1]) (hD _)
    rintro z ⟨hz, e⟩
    refine ⟨hdec hz, ?_⟩
    have h1 : cayley 1 w = Φ' (f ((Ψ ∘ cayley 1) z)) := by rw [hΦ' _ (hfm (hdec hz)), ← e]; rfl
    rw [Function.comp_apply (f := Ψ'), h1, hI'.left _ (hfm (hdec hz))]
  have hR : ∀ z ∈ Waves.upper, ratMap a b c ξ z = Φ' (f (Ψ z)) := fun z hz => by
    rw [← hform z hz, hΦ' _ (hfm (hI.maps' hz))]
    simp only [hF, Function.comp_apply]; rw [cayley_uncayley hz]
  exact ⟨ι, inferInstance, a, b, c, ξ, ha, hc, hpos, hι, hR⟩

/-- **The Covering Lemma** for a proper holomorphic map `f : U → V` with at most `D` points in a fibre. `Λ ⊆ Λ' ⊆ U`, and `f` has at most `d` points over a point in `Λ'`; `v = β = 1` on `f Λ`, and the part of the preimage of the support of `β` in `Λ'` is compact. If every test function in `U` that is `1` on `Λ` has energy at least `X`, `E(v) ≤ E(β) ≤ X / η`, and `X` is large with respect to `D`, then `X ≤ C d² E(v) / η`. -/
theorem covering_proper : ∃ C : ℝ, 0 < C ∧ ∀ (U V : Set ℂ) (φ ψ f : ℂ → ℂ) (D : ℕ), IsOpen U → IsOpen V → IsConformalOntoDisc U φ → IsConformalOntoDisc V ψ → DifferentiableOn ℂ f U → MapsTo f U V → (∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)) → (∀ w : ℂ, {z | z ∈ U ∧ f z = w}.encard ≤ D) →
    ∀ (Λ Λ' : Set ℂ) (d : ℕ) (v β : ℂ → ℝ) (X E B η : ℝ), IsPreconnected Λ → Λ.Nonempty → Λ ⊆ Λ' → IsOpen Λ' → Λ' ⊆ U → (∀ w : ℂ, {z | z ∈ Λ' ∧ f z = w}.encard ≤ d) →
    TestIn V v → TestIn V β → (∀ z ∈ Λ, v (f z) = 1) → (∀ z ∈ Λ, β (f z) = 1) → IsCompact (Λ' ∩ f ⁻¹' tsupport β) →
    (∀ h : ℂ → ℝ, TestIn U h → (∀ z ∈ Λ, h z = 1) → ENNReal.ofReal X ≤ energy h) → 0 ≤ E → energy v = ENNReal.ofReal E → energy β = ENNReal.ofReal B → E ≤ B → 0 < η → B ≤ X / η →
    C ≤ X → C * d ^ 2 * (D + 1) ^ 2 / η ≤ X → X ≤ C * d ^ 2 * E / η := by
  obtain ⟨C, hC, H⟩ := covering
  refine ⟨C, hC, fun U V φ ψ f D hU hV hφ hψ hf hfm hprop hD Λ Λ' d v β X E B η hΛ hΛn hΛΛ hΛo hΛU hd hv hβ hv1 hβ1 hKc hX hE hvE hβB hEB hη hBX hX1 hX2 => ?_⟩
  obtain ⟨Φ, Ψ, hI, hΦ, hΨ⟩ := exists_iso hU hφ
  obtain ⟨Φ', Ψ', hI', hΦ', hΨ'⟩ := exists_iso hV hψ
  obtain ⟨ι, _, a, b, c, ξ, ha, hc, hpos, hι, hR⟩ := exists_ratMap_coord hφ hψ hf hfm hprop hD hI hΨ hI' hΦ'
  have hRΦ : ∀ z ∈ U, ratMap a b c ξ (Φ z) = Φ' (f z) := fun z hz => by rw [hR _ (hI.maps hz), hI.left z hz]
  have hval : ∀ (g : ℂ → ℝ), ∀ z ∈ U, pull Waves.upper Ψ' g (Φ' (f z)) = g (f z) := fun g z hz => by rw [pull_of_mem (hI'.maps (hfm hz)), hI'.left _ (hfm hz)]
  have himg : Φ '' Λ' = Waves.upper ∩ Ψ ⁻¹' Λ' := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨hI.maps (hΛU hy), by rw [mem_preimage, hI.left y (hΛU hy)]; exact hy⟩
    · rintro ⟨hz, hzΛ⟩; exact ⟨_, hzΛ, hI.right z hz⟩
  have key := H ι a b c ξ ha hc hpos (Φ '' Λ) (Φ '' Λ') d (pull Waves.upper Ψ' v) (pull Waves.upper Ψ' β) X E B η (hΛ.image _ (hI.holo.continuousOn.mono (hΛΛ.trans hΛU))) (hΛn.image _) (image_mono hΛΛ)
    (by rw [himg]; exact hI.holo'.continuousOn.isOpen_inter_preimage isOpen_upper hΛo) (by rw [himg]; exact inter_subset_left) ?_ (testIn_upper.1 (hI'.symm.test hv).1) (testIn_upper.1 (hI'.symm.test hβ).1) ?_ ?_ ?_ ?_ hE
    ((hI'.energy_eq hv).trans hvE) ((hI'.energy_eq hβ).trans hβB) hEB hη hBX hX1 ?_
  · exact key
  · intro w
    refine le_trans (encard_le_encard_of_injOn (f := Ψ) (t := {z | z ∈ Λ' ∧ f z = Ψ' w}) ?_ ?_) (hd _)
    · rintro _ ⟨⟨y, hy, rfl⟩, e⟩
      rw [hRΦ y (hΛU hy)] at e
      refine ⟨by rw [hI.left y (hΛU hy)]; exact hy, ?_⟩
      rw [hI.left y (hΛU hy), ← e, hI'.left _ (hfm (hΛU hy))]
    · rintro _ ⟨⟨y, hy, rfl⟩, -⟩ _ ⟨⟨y', hy', rfl⟩, -⟩ e
      rw [hI.left y (hΛU hy), hI.left y' (hΛU hy')] at e
      rw [e]
  · rintro _ ⟨z, hz, rfl⟩; rw [hRΦ z (hΛU (hΛΛ hz)), hval v z (hΛU (hΛΛ hz)), hv1 z hz]
  · rintro _ ⟨z, hz, rfl⟩; rw [hRΦ z (hΛU (hΛΛ hz)), hval β z (hΛU (hΛΛ hz)), hβ1 z hz]
  · -- the compact part
    have hs := tsupport_pull_subset (hI'.symm.isCompact_preimage hβ.compact.isCompact hβ.sub)
    have h1 := hKc.image_of_continuousOn (hI.holo.continuousOn.mono (inter_subset_left.trans hΛU))
    have h2 : Φ '' Λ' ∩ ratMap a b c ξ ⁻¹' tsupport (pull Waves.upper Ψ' β) = Φ '' (Λ' ∩ f ⁻¹' tsupport β) ∩ ratMap a b c ξ ⁻¹' tsupport (pull Waves.upper Ψ' β) := by
      refine Subset.antisymm ?_ (inter_subset_inter_left _ (image_mono inter_subset_left))
      rintro _ ⟨⟨y, hy, rfl⟩, hyR⟩
      refine ⟨⟨y, ⟨hy, ?_⟩, rfl⟩, hyR⟩
      have h3 := (hs hyR).2
      rwa [mem_preimage, hRΦ y (hΛU hy), hI'.left _ (hfm (hΛU hy))] at h3
    have h3 : ContinuousOn (ratMap a b c ξ) (Φ '' (Λ' ∩ f ⁻¹' tsupport β)) := (differentiableOn_ratMap ha hc).continuousOn.mono (by rintro _ ⟨y, hy, rfl⟩; exact hI.maps (hΛU hy.1))
    rw [h2]
    exact h1.of_isClosed_subset (h3.preimage_isClosed_of_isClosed h1.isClosed (isClosed_tsupport _)) inter_subset_left
  · intro h hh h1
    refine (hX (pull U Φ h) (hI.test (testIn_upper.2 hh)).1 fun z hz => ?_).trans (hI.test (testIn_upper.2 hh)).2
    rw [pull_of_mem (hΛU (hΛΛ hz))]; exact h1 _ ⟨z, hz, rfl⟩
  · refine le_trans ?_ hX2
    have h1 : (Fintype.card ι : ℝ) ≤ D := by exact_mod_cast hι
    gcongr

end MLC.Covering

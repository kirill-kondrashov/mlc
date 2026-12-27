import MlcUnconditional.WaveStep
import MlcUnconditional.WaveStrip
import MlcUnconditional.ConnectedSeparator

/-!
# The Wave Lemma in a strip

Stage 3 of `docs/plans/bounded_satellites.md`, after Lemma 5.1 of Dudko and Lyubich (arXiv:2309.02107). Nothing of the external project is imported.

Let `T` be a tree-like set in a disc `V`. The universal cover of `V ∖ T` is a strip `0 < im z < h`, with `T` at the bottom; `1/h` is the width of `V ∖ T`, if the period is `1`. A side of a small Julia set in `T` is an interval `(a, b)` of the line. An *arc above it* (`IsAbove`) is a connected set in the lower part `im z ≤ κ` of the strip, closed in the half plane, that
separates the points near `(a, b)` from the upper part. An iterate of the map gives a domain `Ω` in the strip (the part of the cover over the domain of the iterate, without the preimage of `T`) and a conformal map `F` of `Ω` onto the strip, under which two intervals inside `(a, b)` become the translates of two sides (`Lift`).

* `IsAbove.exists_piece`: an arc above `(a, b)` on which the height after `F` stays at most `κ` contains, after `F`, an arc above each of the two intervals.
* **`wave_lemma`**: if every one of finitely many sides has such a lift, the arcs above each of them have width at most `2 (A / κ² + 3 κ)`, where `A` is the area of the image under `F` of the part of `Ω` over the interval with three periods on both sides. In the application `A ≤ 7 D h`, where `D` is the degree of the iterate, so with `κ = h / 2` the
  bound is a multiple of `D · (width of V ∖ T)` and of `h`.

So a wide wave above a side makes the width of `V ∖ T` large. The proof differs from the paper in three points: no arcs are removed at the ends of the family, no logarithm of the degree appears, and the largest width is estimated at once.

What is not here: that the dynamics gives a `Lift`.
-/

open Set Filter Topology MeasureTheory Complex Metric
open scoped ENNReal

namespace MLC.Waves

open MLC.Foundations

noncomputable section

/-! ### A lift of an interval -/

/-- **A lift of the interval `(a, b)`.** `F` maps the open set `Ω` of the half plane conformally onto the strip of height `h`, and `v` extends the height after `F` continuously to the half plane, with the values `≤ 0` and `≥ h` off `Ω` (`≤ 0` on the preimage of the tree, `≥ h` above the domain of the iterate).
Near the intervals `(a₁, b₁)` and `(a₂, b₂)` the inverse of `F` has limits in `(a, b)`, and these two intervals are not in one interval of length less than `1`. -/
structure Lift (κ h A a b a₁ b₁ a₂ b₂ : ℝ) where
  Ω : Set ℂ
  F : ℂ → ℂ
  v : ℂ → ℝ
  lt : κ < h
  isOpen : IsOpen Ω
  sub : Ω ⊆ upper
  holo : DifferentiableOn ℂ F Ω
  inj : InjOn F Ω
  image : F '' Ω = strip h
  v_eq : ∀ z ∈ Ω, v z = (F z).im
  v_mem : ∀ z ∈ upper, 0 < v z → v z < h → z ∈ Ω
  v_cont : ContinuousOn v upper
  v_zero : ∀ x : ℝ, Tendsto v (𝓝[upper] (x : ℂ)) (𝓝 0)
  hi_conn : IsPreconnected {z | z ∈ upper ∧ κ < v z}
  hi_meet : ∃ z ∈ upper, κ < v z ∧ κ < z.im
  land₁ : ∀ τ ∈ Ioo a₁ b₁, ∃ t ∈ Ioo a b, Tendsto (Function.invFunOn F Ω) (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ))
  land₂ : ∀ τ ∈ Ioo a₂ b₂, ∃ t ∈ Ioo a b, Tendsto (Function.invFunOn F Ω) (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ))
  hull : 1 ≤ max b₁ b₂ - min a₁ a₂
  area : volume (F '' (Ω ∩ {z | z.re ∈ Ioo (a - 3) (b + 3)})) ≤ ENNReal.ofReal A

namespace Lift

variable {κ h A a b a₁ b₁ a₂ b₂ : ℝ} (L : Lift κ h A a b a₁ b₁ a₂ b₂)

/-- The inverse of `F`. -/
def G : ℂ → ℂ := Function.invFunOn L.F L.Ω

lemma G_mem {w : ℂ} (hw : w ∈ strip h) : L.G w ∈ L.Ω := Function.invFunOn_mem (L.image.symm.subset hw)

lemma F_G {w : ℂ} (hw : w ∈ strip h) : L.F (L.G w) = w := Function.invFunOn_eq (L.image.symm.subset hw)

lemma G_F {z : ℂ} (hz : z ∈ L.Ω) : L.G (L.F z) = z := L.inj.leftInvOn_invFunOn hz

lemma F_mem {z : ℂ} (hz : z ∈ L.Ω) : L.F z ∈ strip h := L.image ▸ mem_image_of_mem _ hz

lemma holo_G : DifferentiableOn ℂ L.G (strip h) := by
  have := L.holo.invFunOn L.isOpen L.inj
  rwa [L.image] at this

lemma injOn_G : InjOn L.G (strip h) := fun x hx y hy he => by rw [← L.F_G hx, he, L.F_G hy]

/-- **A piece of an arc.** If the height after `F` is at most `κ` on an arc `M` above `(a, b)`, then the image of `M` contains an arc above every interval at which the inverse of `F` has limits in `(a, b)`. -/
theorem exists_piece (hκ : 0 < κ) {M : Set ℂ} (hM : IsAbove κ a b M) (hv : ∀ z ∈ M, L.v z ≤ κ) {a' b' : ℝ} (hab : a' < b')
    (hland : ∀ τ ∈ Ioo a' b', ∃ t ∈ Ioo a b, Tendsto L.G (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ))) :
    ∃ N ⊆ L.F '' (M ∩ L.Ω), IsAbove κ a' b' N := by
  set N : Set ℂ := L.F '' (M ∩ L.Ω) with hN
  have hNim : ∀ w ∈ N, 0 < w.im ∧ w.im ≤ κ := by
    rintro _ ⟨z, ⟨hz, hzΩ⟩, rfl⟩
    exact ⟨(L.F_mem hzΩ).1, by rw [← L.v_eq z hzΩ]; exact hv z hz⟩
  have hNs : N ⊆ strip h := fun w hw => ⟨(hNim w hw).1, (hNim w hw).2.trans_lt L.lt⟩
  have hGN : L.G '' N ⊆ M := by
    rintro _ ⟨_, ⟨z, ⟨hz, hzΩ⟩, rfl⟩, rfl⟩
    rwa [L.G_F hzΩ]
  have hNle : closure N ⊆ {z | z.im ≤ κ} := closure_minimal (fun w hw => (hNim w hw).2) (isClosed_le Complex.continuous_im continuous_const)
  have hNc : ∀ w ∈ closure N, 0 < w.im → w ∈ N := by
    intro w hw hw0
    have hws : w ∈ strip h := ⟨hw0, lt_of_le_of_lt (hNle hw) L.lt⟩
    have hc : ContinuousAt L.G w := (L.holo_G.differentiableAt ((isOpen_strip h).mem_nhds hws)).continuousAt
    have h1 : L.G w ∈ closure M := closure_mono hGN (hc.continuousWithinAt.mem_closure_image hw)
    exact ⟨L.G w, ⟨hM.closed _ h1 (L.sub (L.G_mem hws)), L.G_mem hws⟩, L.F_G hws⟩
  have hlim : ∀ {D : Set ℂ} {τ t : ℝ}, D ⊆ strip h → (τ : ℂ) ∈ closure D → Tendsto L.G (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)) → (t : ℂ) ∈ closure (L.G '' D) := by
    intro D τ t hD hτ ht
    have : (𝓝[D] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hτ
    exact mem_closure_of_tendsto (ht.mono_left (nhdsWithin_mono _ hD)) (by filter_upwards [self_mem_nhdsWithin] with w hw using mem_image_of_mem _ hw)
  have hNfree : ∀ τ ∈ Ioo a' b', (τ : ℂ) ∉ closure N := by
    intro τ hτ hτN
    obtain ⟨t, ht, hlt⟩ := hland τ hτ
    exact hM.free t ht (closure_mono hGN (hlim hNs hτN hlt))
  -- `N` separates the points near `(a', b')` from the upper part
  have hNsep : ∀ τ ∈ Ioo a' b', ∀ C : Set ℂ, C ⊆ upper → Disjoint C N → IsPreconnected C → (τ : ℂ) ∈ closure C → ∀ z ∈ C, z.im ≤ κ := by
    intro τ hτ C hC hCN hCc hτC z hz
    by_contra hzκ
    push Not at hzκ
    obtain ⟨t, ht, hlt⟩ := hland τ hτ
    set κ' : ℝ := (κ + h) / 2 with hκ'
    have hκ1 : κ < κ' := by have := L.lt; rw [hκ']; linarith
    have hκ2 : κ' < h := by have := L.lt; rw [hκ']; linarith
    set r : ℂ → ℂ := fun w => (w.re : ℂ) + ((min w.im κ' : ℝ) : ℂ) * I with hr
    have hrc : Continuous r := by
      have : Continuous fun w : ℂ => min w.im κ' := Complex.continuous_im.min continuous_const
      exact (Complex.continuous_ofReal.comp Complex.continuous_re).add ((Complex.continuous_ofReal.comp this).mul continuous_const)
    have hrim : ∀ w, (r w).im = min w.im κ' := fun w => by simp [hr]
    have hrle : ∀ w : ℂ, w.im ≤ κ' → r w = w := fun w hw => by simp [hr, min_eq_left hw]
    have hDs : r '' C ⊆ strip h := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨by rw [hrim]; exact lt_min (hC hw) (hκ.trans hκ1), by rw [hrim]; exact (min_le_right _ _).trans_lt hκ2⟩
    have hDN : Disjoint (r '' C) N := by
      refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ hwN
      rcases le_total w.im κ' with h1 | h1
      · rw [hrle w h1] at hwN
        exact disjoint_left.1 hCN hw hwN
      · have := (hNim _ hwN).2
        rw [hrim, min_eq_right h1] at this
        linarith
    have hτD : (τ : ℂ) ∈ closure (r '' C) := by
      have h1 := image_closure_subset_closure_image hrc (mem_image_of_mem r hτC)
      rwa [hrle _ (by simpa using (hκ.trans hκ1).le)] at h1
    have hE := (hCc.image r hrc.continuousOn).image L.G (L.holo_G.continuousOn.mono hDs)
    have hzE : L.G (r z) ∈ L.G '' (r '' C) := ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzs := hDs ⟨z, hz, rfl⟩
    have hvz : κ < L.v (L.G (r z)) := by
      rw [L.v_eq _ (L.G_mem hzs), L.F_G hzs, hrim]
      exact lt_min hzκ hκ1
    obtain ⟨y, hy, hyv, hyκ⟩ := L.hi_meet
    have hzH : L.G (r z) ∈ {z | z ∈ upper ∧ κ < L.v z} := ⟨L.sub (L.G_mem hzs), hvz⟩
    have hconn := IsPreconnected.union (L.G (r z)) hzE hzH hE L.hi_conn
    have hHu : {z | z ∈ upper ∧ κ < L.v z} ⊆ upper := fun w hw => hw.1
    have h1 := hM.sep t ht _ (union_subset (by rintro _ ⟨w, hw, rfl⟩; exact L.sub (L.G_mem (hDs hw))) hHu)
      (disjoint_left.2 (by
        rintro _ (⟨w, hw, rfl⟩ | hw) hwM
        · exact disjoint_left.1 hDN hw ⟨L.G w, ⟨hwM, L.G_mem (hDs hw)⟩, L.F_G (hDs hw)⟩
        · exact absurd (hv _ hwM) (not_le.2 hw.2))) hconn (closure_mono subset_union_left (hlim hDs hτD hlt)) y (.inr ⟨hy, hyv⟩)
    linarith
  obtain ⟨τ₀, hτ₀⟩ := nonempty_Ioo.2 hab
  have hupper : Convex ℝ upper := convex_halfSpace_im_gt 0
  have hqim : κ < (((κ + 1 : ℝ) : ℂ) * I).im := by simp
  set q : ℂ := ((κ + 1 : ℝ) : ℂ) * I with hq
  have hqu : q ∈ upper := hκ.trans hqim
  have hcl0 : ∀ τ : ℝ, (τ : ℂ) ∈ closure upper := fun τ => by
    have : Tendsto (fun s : ℝ => (τ : ℂ) + (s : ℂ) * I) (𝓝[>] 0) (𝓝 (τ : ℂ)) := by
      have hc : Continuous fun s : ℝ => (τ : ℂ) + (s : ℂ) * I := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto this (by filter_upwards [self_mem_nhdsWithin] with s hs using by simpa [upper] using hs)
  have hNne : N.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := hNsep τ₀ hτ₀ upper subset_rfl (by rw [hne]; exact disjoint_empty _) hupper.isPreconnected (hcl0 τ₀) q hqu
    linarith
  obtain ⟨p, -, hp⟩ := inter_germ_nonempty (M := N) hκ hNne hNfree hτ₀ subset_rfl (hcl0 τ₀)
  have hpim := germ_im hκ hNne hNfree hp
  have hpN : p ∉ N := disjoint_left.1 (disjoint_germ hκ hNne hNfree) hp
  have hqN : q ∉ N := fun h => by linarith [(hNim q h).2]
  have hns : q ∉ connectedComponentIn (upper \ N) p := by
    intro hqc
    have hsub := connectedComponentIn_subset (upper \ N) p
    have hC := IsPreconnected.union p hp (mem_connectedComponentIn (F := upper \ N) ⟨hpim.1, hpN⟩) (isPreconnected_germ (M := N) (κ := κ) (a := a') (b := b')) isPreconnected_connectedComponentIn
    have := hNsep τ₀ hτ₀ _ (union_subset (fun z hz => (germ_im hκ hNne hNfree hz).1) (hsub.trans sdiff_subset))
      (disjoint_union_left.2 ⟨disjoint_germ hκ hNne hNfree, disjoint_left.2 fun z hz => (hsub hz).2⟩) hC (closure_mono subset_union_left (mem_closure_germ hκ hNne hNfree hτ₀)) q (.inr hqc)
    linarith
  have hrel : ∀ {S : Set ℂ}, (∀ w ∈ closure S, 0 < w.im → w ∈ S) → IsClosed ((↑) ⁻¹' S : Set upper) := by
    intro S hS
    have : ((↑) ⁻¹' S : Set upper) = (↑) ⁻¹' closure S := by
      ext w
      exact ⟨fun h => subset_closure h, fun h => hS _ h w.2⟩
    rw [this]
    exact isClosed_closure.preimage continuous_subtype_val
  obtain ⟨N₁, hN₁N, hN₁u, hN₁c, hN₁p, hN₁s⟩ := exists_connected_separator_of_homeomorph (Ω := upper) halfPlaneHomeo (hrel hNc) (show p ∈ upper from hpim.1) hqu hpN hqN hns
  have hN₁ne : N₁.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sdiff_empty] at hN₁s
    exact hN₁s (hupper.isPreconnected.subset_connectedComponentIn (show p ∈ upper from hpim.1) subset_rfl hqu)
  have hfree : ∀ τ ∈ Ioo a' b', (τ : ℂ) ∉ closure N₁ := fun τ hτ hc => hNfree τ hτ (closure_mono hN₁N hc)
  refine ⟨N₁, hN₁N, fun z hz => hNim z (hN₁N hz), ?_, hN₁p, hfree, ?_⟩
  · intro w hw hw0
    have h1 : (⟨w, hw0⟩ : upper) ∈ closure ((↑) ⁻¹' N₁ : Set upper) := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage, Subtype.image_preimage_coe, inter_eq_right.2 hN₁u]
      exact hw
    rwa [hN₁c.closure_eq] at h1
  · intro τ hτ C hC hCN hCc hτC z hz
    by_contra hzκ
    push Not at hzκ
    obtain ⟨g, hgC, hg⟩ := inter_germ_nonempty hκ hN₁ne hfree hτ hC hτC
    have hHi : IsPreconnected {w : ℂ | κ < w.im} := (convex_halfSpace_im_gt κ).isPreconnected
    have hpg : p ∈ germ N₁ κ a' b' := by
      rw [mem_germ_iff hκ hN₁ne hfree]
      obtain ⟨h1, h2, h3⟩ := (mem_germ_iff hκ hNne hNfree).1 hp
      exact ⟨h1, h2, h3.trans_le (min_le_min le_rfl (infDist_le_infDist_of_subset hN₁N hN₁ne))⟩
    have hU := IsPreconnected.union z (mem_union_right (germ N₁ κ a' b') hz) hzκ (IsPreconnected.union g hg hgC isPreconnected_germ hCc) hHi
    refine hN₁s (hU.subset_connectedComponentIn (.inl (.inl hpg)) ?_ (.inr hqim))
    rintro w ((hw | hw) | hw)
    · exact ⟨(germ_im hκ hN₁ne hfree hw).1, disjoint_left.1 (disjoint_germ hκ hN₁ne hfree) hw⟩
    · exact ⟨hC hw, disjoint_left.1 hCN hw⟩
    · exact ⟨hκ.trans hw, fun h' => by linarith [(hNim w (hN₁N h')).2, show κ < w.im from hw]⟩

/-- The part of an arc that comes from a piece of its image is an arc. -/
lemma isArc_G {M N : Set ℂ} (hM : IsArc M) (hN : N ⊆ L.F '' (M ∩ L.Ω)) (hNs : IsSigmaCompact N) (hNc : IsPreconnected N) : N ⊆ strip h ∧ L.G '' N ⊆ M ∧ IsArc (L.G '' N) := by
  have h1 : N ⊆ strip h := fun w hw => by
    obtain ⟨z, ⟨-, hz⟩, rfl⟩ := hN hw
    exact L.F_mem hz
  have h2 : L.G '' N ⊆ M := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, ⟨hz, hzΩ⟩, rfl⟩ := hN hw
    rwa [L.G_F hzΩ]
  have h3 : IsSigmaCompact (L.G '' N) := hNs.image_of_continuousOn (L.holo_G.continuousOn.mono h1)
  refine ⟨h1, h2, h3, hNc.image _ (L.holo_G.continuousOn.mono h1), ?_⟩
  have := hM.sigmaFinite
  rw [← inter_eq_left.2 h2, ← Measure.restrict_restrict (measurableSet_of_isSigmaCompact h3)]
  infer_instance

/-- On a bounded arc above an interval the function `v` has values arbitrarily near `0`. -/
lemma exists_v_lt {M : Set ℂ} (hM : IsAbove κ a b M) (hab : a < b) {R : ℝ} (hR : ∀ z ∈ M, |z.re| ≤ R) {ε : ℝ} (hε : 0 < ε) : ∃ z ∈ M, L.v z < ε := by
  choose z hz hzn using fun n : ℕ => hM.exists_low hab hR (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hK : IsCompact (Icc (-R) R ×ℂ Icc 0 1) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨w, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := z) fun n => ⟨abs_le.1 (hR _ (hz n)), (hM.sub _ (hz n)).1.le, (hzn n).le.trans (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have hw : w.im = 0 := by
    have h1 : Tendsto (fun n => (z (φ n)).im) atTop (𝓝 w.im) := (Complex.continuous_im.tendsto w).comp hlim
    have h2 : Tendsto (fun n => (z (φ n)).im) atTop (𝓝 0) := squeeze_zero (fun n => (hM.sub _ (hz _)).1.le) (fun n => (hzn (φ n)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hw)
  have h3 : Tendsto (fun n => L.v (z (φ n))) atTop (𝓝 0) := (L.v_zero w.re).comp (tendsto_nhdsWithin_iff.2 ⟨by rw [← hwr]; exact hlim, .of_forall fun n => (hM.sub _ (hz _)).1⟩)
  obtain ⟨n, hn⟩ := (h3.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, hz _, hn⟩

include L in
/-- **One step of the Wave Lemma.** -/
theorem width_step (hκ : 0 < κ) (hab : a < b) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) :
    width (above κ a b) ≤ (ENNReal.ofReal κ)⁻¹ ^ 2 * ENNReal.ofReal A + 3 * ENNReal.ofReal κ + (width (above κ a₁ b₁) + width (above κ a₂ b₂)) / 4 := by
  -- the families
  set 𝒱 : Set (Set ℂ) := {M | IsAbove κ a b M ∧ (∀ z ∈ M, z.re ∈ Icc (a - 2) (b + 2)) ∧ ∃ z ∈ M, κ < L.v z} with h𝒱
  set ℰ₁ : Set (Set ℂ) := {M | (∀ z ∈ M, 0 < z.im ∧ z.im ≤ κ) ∧ Ioo (a - 2) (a - 1) ⊆ Complex.re '' M}
  set ℰ₂ : Set (Set ℂ) := {M | (∀ z ∈ M, 0 < z.im ∧ z.im ≤ κ) ∧ Ioo (b + 1) (b + 2) ⊆ Complex.re '' M}
  set 𝒞 : Set (Set ℂ) := {M | (∀ z ∈ M, 0 < z.im ∧ z.im ≤ κ) ∧ Ioo (min a₁ a₂) (max b₁ b₂) ⊆ Complex.re '' M}
  set ℰ₃ : Set (Set ℂ) := (fun T => L.G '' T) '' 𝒞
  have hle : ∀ {M : Set ℂ}, (∀ z ∈ M, 0 < z.im ∧ z.im ≤ κ) → M ⊆ strip h := fun hM z hz => ⟨(hM z hz).1, (hM z hz).2.trans_lt L.lt⟩
  have hone : ∀ {x y : ℝ} {𝒯 : Set (Set ℂ)}, 1 ≤ y - x → (∀ M ∈ 𝒯, ∀ z ∈ M, 0 < z.im ∧ z.im ≤ κ) → (∀ M ∈ 𝒯, Ioo x y ⊆ Complex.re '' M) → width 𝒯 ≤ ENNReal.ofReal κ := fun hxy h1 h2 =>
    (width_le_of_covers (by linarith) h1 h2).trans (ENNReal.ofReal_le_ofReal (div_le_self hκ.le hxy))
  have hE₁ : width ℰ₁ ≤ ENNReal.ofReal κ := hone (by linarith) (fun M hM => hM.1) fun M hM => hM.2
  have hE₂ : width ℰ₂ ≤ ENNReal.ofReal κ := hone (by linarith) (fun M hM => hM.1) fun M hM => hM.2
  have hE₃ : width ℰ₃ ≤ ENNReal.ofReal κ := by
    have he : width ℰ₃ = width 𝒞 := width_eq_of_conformal (𝒯 := 𝒞) (isOpen_strip h) L.holo_G L.injOn_G fun T (hT : T ∈ 𝒞) => hle (And.left hT)
    rw [he]
    exact hone L.hull (fun M hM => hM.1) fun M hM => hM.2
  have hE : width (ℰ₁ ∪ ℰ₂ ∪ ℰ₃) ≤ 3 * ENNReal.ofReal κ := by
    calc width (ℰ₁ ∪ ℰ₂ ∪ ℰ₃) ≤ width ℰ₁ + width ℰ₂ + width ℰ₃ := (width_union_le _ _).trans (add_le_add (width_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal κ + ENNReal.ofReal κ + ENNReal.ofReal κ := by gcongr
      _ = _ := by ring
  -- the arcs that leave the domain of the iterate
  have hV : width 𝒱 ≤ (ENNReal.ofReal κ)⁻¹ ^ 2 * ENNReal.ofReal A := by
    set U : Set ℂ := L.Ω ∩ {z | z.re ∈ Ioo (a - 3) (b + 3)} with hU
    have hUo : IsOpen U := L.isOpen.inter (isOpen_Ioo.preimage Complex.continuous_re)
    have hUi : InjOn L.F U := L.inj.mono inter_subset_left
    have hR : MeasurableSet (L.F '' U) := (TauCeti.isOpen_image_of_differentiableOn_of_injOn hUo (L.holo.mono inter_subset_left) hUi).measurableSet
    have h := width_le_of_levels (𝒯 := 𝒱) hUo (L.holo.mono inter_subset_left) hκ (d := 1) hR (fun z hz => mem_image_of_mem _ hz)
      (fun w => by
        rw [Nat.cast_one, encard_le_one_iff]
        exact fun x y hx hy => hUi hx.1 hy.1 (hx.2.trans hy.2.symm))
      (by
        rintro M ⟨hM, hMr, z₁, hz₁, hv₁⟩ - y hy
        obtain ⟨z₀, hz₀, hv₀⟩ := L.exists_v_lt hM hab (R := |a| + |b| + 2) (fun z hz => by
          have := hMr z hz
          rw [abs_le]
          constructor <;> linarith [this.1, this.2, neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b, abs_nonneg a, abs_nonneg b]) hy.1
        have hMu : M ⊆ upper := fun z hz => (hM.sub z hz).1
        obtain ⟨z, hz, hzy⟩ := (hM.conn.image L.v (L.v_cont.mono hMu)).Icc_subset (mem_image_of_mem _ hz₀) (mem_image_of_mem _ hz₁) ⟨hv₀.le, (hy.2.trans hv₁).le⟩
        have hzΩ : z ∈ L.Ω := L.v_mem z (hMu hz) (by rw [hzy]; exact hy.1) (by rw [hzy]; exact hy.2.trans L.lt)
        exact ⟨z, ⟨hz, hzΩ, by have := hMr z hz; exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩, by rw [← L.v_eq z hzΩ, hzy]⟩)
    rw [sub_zero, Nat.cast_one, one_mul] at h
    exact h.trans (by gcongr; exact L.area)
  have hS : ∀ a' b' : ℝ, width ((fun T => L.G '' T) '' above κ a' b') = width (above κ a' b') := fun a' b' =>
    width_eq_of_conformal (isOpen_strip h) L.holo_G L.injOn_G fun T hT => hle hT.sub
  have key := wave_step (𝒯 := above κ a b) (𝒱 := 𝒱) (ℰ := ℰ₁ ∪ ℰ₂ ∪ ℰ₃) (𝒮₁ := (fun T => L.G '' T) '' above κ a₁ b₁) (𝒮₂ := (fun T => L.G '' T) '' above κ a₂ b₂) (by
    intro M hM hMA
    have hMa : IsAbove κ a b M := hM
    have hre : IsPreconnected (Complex.re '' M) := hMa.conn.image _ Complex.continuous_re.continuousOn
    obtain ⟨m, hm⟩ := nonempty_Ioo.2 hab
    have hmM := hMa.covers hm
    by_cases h1 : ∃ z ∈ M, z.re < a - 2
    · obtain ⟨z, hz, hz1⟩ := h1
      exact .inr (.inl ⟨M, .inl (.inl ⟨hMa.sub, fun t ht => hre.Icc_subset (mem_image_of_mem _ hz) hmM ⟨by linarith [ht.1], by linarith [ht.2, hm.1]⟩⟩), hMA, subset_rfl⟩)
    by_cases h2 : ∃ z ∈ M, b + 2 < z.re
    · obtain ⟨z, hz, hz1⟩ := h2
      exact .inr (.inl ⟨M, .inl (.inr ⟨hMa.sub, fun t ht => hre.Icc_subset hmM (mem_image_of_mem _ hz) ⟨by linarith [ht.1, hm.2], by linarith [ht.2]⟩⟩), hMA, subset_rfl⟩)
    push Not at h1 h2
    by_cases h3 : ∃ z ∈ M, κ < L.v z
    · exact .inl ⟨M, ⟨hMa, fun z hz => ⟨h1 z hz, h2 z hz⟩, h3⟩, hMA, subset_rfl⟩
    push Not at h3
    obtain ⟨N₁, hN₁, hA₁⟩ := L.exists_piece hκ hMa h3 hab₁ L.land₁
    obtain ⟨N₂, hN₂, hA₂⟩ := L.exists_piece hκ hMa h3 hab₂ L.land₂
    have hc₁ : IsSigmaCompact N₁ := isSigmaCompact_of_closed (fun z hz => (hA₁.sub z hz).1) hA₁.closed
    have hc₂ : IsSigmaCompact N₂ := isSigmaCompact_of_closed (fun z hz => (hA₂.sub z hz).1) hA₂.closed
    obtain ⟨hs₁, hg₁, hG₁⟩ := L.isArc_G hMA hN₁ hc₁ hA₁.conn
    obtain ⟨hs₂, hg₂, hG₂⟩ := L.isArc_G hMA hN₂ hc₂ hA₂.conn
    by_cases h4 : (N₁ ∩ N₂).Nonempty
    · -- one piece above both intervals
      obtain ⟨w, hw₁, hw₂⟩ := h4
      have hconn : IsPreconnected (N₁ ∪ N₂) := IsPreconnected.union w hw₁ hw₂ hA₁.conn hA₂.conn
      have hc₁₂ : IsSigmaCompact (N₁ ∪ N₂) := isSigmaCompact_of_closed (union_subset (fun z hz => (hA₁.sub z hz).1) fun z hz => (hA₂.sub z hz).1) (by
        rw [closure_union]
        rintro z (hz | hz) h0
        exacts [.inl (hA₁.closed z hz h0), .inr (hA₂.closed z hz h0)])
      obtain ⟨-, hg, hG⟩ := L.isArc_G hMA (union_subset hN₁ hN₂) hc₁₂ hconn
      refine .inr (.inl ⟨_, .inr ⟨N₁ ∪ N₂, ⟨?_, ?_⟩, rfl⟩, hG, hg⟩)
      · rintro z (hz | hz)
        exacts [hA₁.sub z hz, hA₂.sub z hz]
      · have hre' : IsPreconnected (Complex.re '' (N₁ ∪ N₂)) := hconn.image _ Complex.continuous_re.continuousOn
        have hin : Ioo a₁ b₁ ∪ Ioo a₂ b₂ ⊆ Complex.re '' (N₁ ∪ N₂) := by
          rw [image_union]
          exact union_subset_union hA₁.covers hA₂.covers
        intro t ht
        obtain ⟨x, hx, hxt⟩ : ∃ x ∈ Ioo a₁ b₁ ∪ Ioo a₂ b₂, x ≤ t := by
          rcases min_lt_iff.1 ht.1 with h | h
          · obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min h hab₁)
            exact ⟨x, .inl ⟨hx1, hx2.trans_le (min_le_right _ _)⟩, (hx2.trans_le (min_le_left _ _)).le⟩
          · obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min h hab₂)
            exact ⟨x, .inr ⟨hx1, hx2.trans_le (min_le_right _ _)⟩, (hx2.trans_le (min_le_left _ _)).le⟩
        obtain ⟨y, hy, hty⟩ : ∃ y ∈ Ioo a₁ b₁ ∪ Ioo a₂ b₂, t ≤ y := by
          rcases lt_max_iff.1 ht.2 with h | h
          · obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt h hab₁)
            exact ⟨y, .inl ⟨(le_max_right _ _).trans_lt hy1, hy2⟩, ((le_max_left _ _).trans_lt hy1).le⟩
          · obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt h hab₂)
            exact ⟨y, .inr ⟨(le_max_right _ _).trans_lt hy1, hy2⟩, ((le_max_left _ _).trans_lt hy1).le⟩
        exact hre'.Icc_subset (hin hx) (hin hy) ⟨hxt, hty⟩
    · refine .inr (.inr ⟨_, ⟨N₁, hA₁, rfl⟩, _, ⟨N₂, hA₂, rfl⟩, hG₁, hG₂, hg₁, hg₂, ?_⟩)
      rw [← L.injOn_G.image_inter hs₁ hs₂, not_nonempty_iff_eq_empty.1 h4, image_empty, measure_empty])
  rw [hS, hS] at key
  exact key.trans (by gcongr)

end Lift

/-- **The Wave Lemma.** Finitely many intervals `(a i, b i)`; each has a lift in which two disjoint pieces of it are mapped to translates of two of the intervals. Then the arcs above each of them have width at most `2 (A / κ² + 3 κ)`. -/
theorem wave_lemma {ι : Type*} [Finite ι] {κ h A : ℝ} (hκ : 0 < κ) {a b s t : ι → ℝ} {α β : ι → ι} (hab : ∀ i, a i < b i)
    (L : ∀ i, Nonempty (Lift κ h A (a i) (b i) (a (α i) + s i) (b (α i) + s i) (a (β i) + t i) (b (β i) + t i))) (i : ι) :
    width (above κ (a i) (b i)) ≤ 2 * ((ENNReal.ofReal κ)⁻¹ ^ 2 * ENNReal.ofReal A + 3 * ENNReal.ofReal κ) := by
  refine wave_bound (w := fun i => width (above κ (a i) (b i))) (fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (width_above_le κ (hab i))) (a := α) (b := β) (fun i => ?_) i
  obtain ⟨l⟩ := L i
  have h := l.width_step hκ (hab i) (by linarith [hab (α i)]) (by linarith [hab (β i)])
  rwa [width_above_add, width_above_add] at h

end

end MLC.Waves

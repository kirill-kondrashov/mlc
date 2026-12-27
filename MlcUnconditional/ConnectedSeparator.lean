import Mlc.Foundations.FWindSep
import Mlc.Foundations.FDynWakeConnected

/-!
# A closed set that separates two points contains a connected closed set that separates them

A classical fact on the plane (Newman, *Elements of the topology of plane sets of points*, chapter V, theorem 14.3), not in Mathlib or Tau Ceti (searched on 2026-12-27; both have Janiszewski's theorem for bounded sets). Nothing of the external project is imported.

* `not_separates_union`: two disjoint closed sets, none of which separates `p` from `q`, do not separate them together. The sets may be unbounded: an inversion about a third point reduces this to Janiszewski's theorem, with the point at infinity in both sets.
* **`exists_connected_separator`**: the statement of the title. A minimal separating closed subset exists by compactness of paths, and it is connected by the first fact.
* **`exists_connected_separator_of_homeomorph`**: the same in an open set that is homeomorphic to the plane, for sets that are closed in it; `halfPlaneHomeo`: the upper half plane is one.

This is what the Wave Lemma needs: an arc above an interval, cut by a larger tree, still contains an arc above each smaller interval.
-/

open Set Filter Topology Metric

namespace MLC.Waves

/-- **Two disjoint closed sets**, none of which separates `p` from `q`, do not separate them together. -/
theorem not_separates_union {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) {p q : ℂ} (hpA : p ∉ A) (hpB : p ∉ B) (hqA : q ∉ A) (hqB : q ∉ B)
    (h1 : q ∈ connectedComponentIn Aᶜ p) (h2 : q ∈ connectedComponentIn Bᶜ p) : q ∈ connectedComponentIn (A ∪ B)ᶜ p := by
  have hO : IsOpen (A ∪ B)ᶜ := (hA.union hB).isOpen_compl
  have hpO : p ∈ (A ∪ B)ᶜ := by simp [hpA, hpB]
  -- a third point `s` off both sets
  obtain ⟨s, hsO, hsp, hsq⟩ : ∃ s ∈ (A ∪ B)ᶜ, s ≠ p ∧ s ≠ q := by
    have hinf : ((A ∪ B)ᶜ).Infinite := infinite_of_mem_nhds p (hO.mem_nhds hpO)
    obtain ⟨s, hs, hs'⟩ := hinf.exists_notMem_finite (toFinite {p, q})
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hs'
    exact ⟨s, hs, hs'⟩
  rw [compl_union] at hsO
  set φ : ℂ → ℂ := fun z => (z - s)⁻¹ with hφ
  set ψ : ℂ → ℂ := fun w => s + w⁻¹ with hψ
  have hψφ : ∀ z, ψ (φ z) = z := fun z => by simp [hφ, hψ]
  have hφψ : ∀ w, φ (ψ w) = w := fun w => by simp [hφ, hψ]
  have hφ0 : ∀ z, z ≠ s → φ z ≠ 0 := fun z hz => inv_ne_zero (sub_ne_zero.2 hz)
  have hφc : ContinuousOn φ {s}ᶜ := fun z hz => ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hz)).continuousWithinAt
  have hψc : ContinuousOn ψ {0}ᶜ := fun w hw => (continuousAt_const.add (continuousAt_id.inv₀ hw)).continuousWithinAt
  -- the image of a closed set off `s`, with the point `0`, is compact
  have hcomp : ∀ {F : Set ℂ}, IsClosed F → s ∉ F → IsCompact (φ '' F ∪ {0}) := by
    intro F hF hs
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hF.isOpen_compl s hs
    have hbd : φ '' F ∪ {0} ⊆ closedBall 0 r⁻¹ := by
      rintro _ (⟨z, hz, rfl⟩ | rfl)
      · have : r ≤ ‖z - s‖ := by
          by_contra h
          exact hr' (by rw [mem_ball, dist_eq_norm]; exact not_le.1 h) hz
        rw [mem_closedBall, dist_zero_right, norm_inv]
        exact inv_anti₀ hr this
      · simp [hr.le]
    have hcl : IsClosed (φ '' F ∪ {0}) := by
      have he : φ '' F ∪ {0} = ({0}ᶜ ∩ ψ ⁻¹' Fᶜ)ᶜ := by
        ext w
        simp only [mem_union, mem_singleton_iff, mem_compl_iff, mem_inter_iff, mem_preimage, not_and, not_not]
        constructor
        · rintro (⟨z, hz, rfl⟩ | rfl) h
          · rwa [hψφ]
          · exact absurd rfl h
        · intro h
          by_cases hw : w = 0
          · exact .inr hw
          · exact .inl ⟨ψ w, h hw, hφψ w⟩
      rw [he, isClosed_compl_iff]
      exact hψc.isOpen_inter_preimage isOpen_compl_singleton hF.isOpen_compl
    exact Metric.isCompact_of_isClosed_isBounded hcl (isBounded_closedBall.subset hbd)
  -- the images of the components
  have hmove : ∀ {F : Set ℂ}, IsClosed F → s ∉ F → p ∉ F → q ∈ connectedComponentIn Fᶜ p → φ q ∈ connectedComponentIn (φ '' F ∪ {0})ᶜ (φ p) := by
    intro F hF hs hp h
    have hc := Quadratic.IsPreconnected.diff_singleton_of_isOpen (hF.isOpen_compl.connectedComponentIn (x := p)) isPreconnected_connectedComponentIn s
    refine (hc.image φ (hφc.mono fun z hz => hz.2)).subset_connectedComponentIn ⟨p, ⟨mem_connectedComponentIn hp, hsp.symm⟩, rfl⟩ ?_ ⟨q, ⟨h, hsq.symm⟩, rfl⟩
    rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
    rintro (⟨z', hz', he⟩ | he)
    · rw [← hψφ z', he, hψφ] at hz'
      exact connectedComponentIn_subset _ _ hz hz'
    · exact hφ0 z hzs he
  have hnot : ∀ {F : Set ℂ} {z : ℂ}, z ∉ F → z ≠ s → φ z ∉ φ '' F ∪ {0} := by
    rintro F z hz hzs (⟨z', hz', he⟩ | he)
    · rw [← hψφ z', he, hψφ] at hz'
      exact hz hz'
    · exact hφ0 z hzs he
  have hinter : (φ '' A ∪ {0}) ∩ (φ '' B ∪ {0}) = {0} := by
    ext w
    constructor
    · rintro ⟨⟨a, ha, rfl⟩ | h, ⟨b, hb, he⟩ | h'⟩
      · exact absurd ha (disjoint_right.1 hAB (by rw [← hψφ a, ← he, hψφ]; exact hb))
      all_goals assumption
    · rintro rfl
      exact ⟨.inr rfl, .inr rfl⟩
  have hJ := Foundations.Wind.janiszewski (hcomp hA hsO.1) (hcomp hB hsO.2) (by rw [hinter]; exact isPreconnected_singleton)
    (hnot hpA hsp.symm) (hnot hpB hsp.symm) (hnot hqA hsq.symm) (hnot hqB hsq.symm) (hmove hA hsO.1 hpA h1) (hmove hB hsO.2 hpB h2)
  -- back
  have hback := isPreconnected_connectedComponentIn (x := φ p) (F := ((φ '' A ∪ {0}) ∪ (φ '' B ∪ {0}))ᶜ)
  have hoff : ∀ w ∈ connectedComponentIn ((φ '' A ∪ {0}) ∪ (φ '' B ∪ {0}))ᶜ (φ p), w ≠ 0 ∧ ψ w ∉ A ∪ B := fun w hw => by
    have h := connectedComponentIn_subset _ _ hw
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at h
    refine ⟨h.1.2, ?_⟩
    rintro (h' | h')
    · exact h.1.1 ⟨_, h', hφψ w⟩
    · exact h.2.1 ⟨_, h', hφψ w⟩
  refine (hback.image ψ (hψc.mono fun w hw => (hoff w hw).1)).subset_connectedComponentIn ⟨φ p, mem_connectedComponentIn ?_, hψφ p⟩ ?_ ⟨φ q, hJ, hψφ q⟩
  · rintro (h | h)
    exacts [hnot hpA hsp.symm h, hnot hpB hsp.symm h]
  · rintro _ ⟨w, hw, rfl⟩
    exact (hoff w hw).2

/-- **A closed set that separates two points of the plane contains a connected closed set that separates them.** -/
theorem exists_connected_separator {F : Set ℂ} (hF : IsClosed F) {p q : ℂ} (hp : p ∉ F) (hq : q ∉ F) (h : q ∉ connectedComponentIn Fᶜ p) :
    ∃ M ⊆ F, IsClosed M ∧ IsPreconnected M ∧ q ∉ connectedComponentIn Mᶜ p := by
  set 𝒮 : Set (Set ℂ) := {M | M ⊆ F ∧ IsClosed M ∧ q ∉ connectedComponentIn Mᶜ p} with h𝒮
  obtain ⟨M, hMF, hM⟩ := zorn_superset_nonempty 𝒮 (fun c hc hchain hne => by
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun M hM => (hc hM).2.1, ?_⟩, fun M hM => sInter_subset_of_mem hM⟩
    · obtain ⟨M, hM⟩ := hne
      exact (sInter_subset_of_mem hM).trans (hc hM).1
    · intro hq'
      have hO : IsOpen (⋂₀ c)ᶜ := (isClosed_sInter fun M hM => (hc hM).2.1).isOpen_compl
      obtain ⟨M₀, hM₀⟩ := hne
      have hp' : p ∈ (⋂₀ c)ᶜ := fun h => hp ((hc hM₀).1 (h M₀ hM₀))
      have hpc : IsPathConnected (connectedComponentIn (⋂₀ c)ᶜ p) := (hO.connectedComponentIn.isConnected_iff_isPathConnected).1 (isConnected_connectedComponentIn_iff.2 hp')
      obtain ⟨γ, hγ⟩ := hpc.joinedIn p (mem_connectedComponentIn hp') q hq'
      have hK : IsCompact (range γ) := isCompact_range γ.continuous
      have hKs : range γ ⊆ ⋃ M : c, (M : Set ℂ)ᶜ := by
        rintro _ ⟨t, rfl⟩
        have := connectedComponentIn_subset _ _ (hγ t)
        simp only [mem_compl_iff, mem_sInter, not_forall] at this
        obtain ⟨M, hM, h⟩ := this
        exact mem_iUnion.2 ⟨⟨M, hM⟩, h⟩
      have : Nonempty c := ⟨⟨M₀, hM₀⟩⟩
      obtain ⟨M, hM⟩ := hK.elim_directed_cover _ (fun M => (hc M.2).2.1.isOpen_compl) hKs (by
        intro M N
        rcases hchain.total M.2 N.2 with h | h
        · exact ⟨M, subset_rfl, compl_subset_compl.2 h⟩
        · exact ⟨N, compl_subset_compl.2 h, subset_rfl⟩)
      exact (hc M.2).2.2 ((isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ hM ⟨1, γ.target⟩)) F ⟨subset_rfl, hF, h⟩
  have hMmem : M ∈ 𝒮 := hM.prop
  refine ⟨M, hMF, hMmem.2.1, ?_, hMmem.2.2⟩
  rw [isPreconnected_closed_iff]
  intro A B hA hB hAB ⟨a, haM, haA⟩ ⟨b, hbM, hbB⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hproper : ∀ {A B : Set ℂ}, IsClosed A → M ∩ (A ∩ B) = ∅ → (∃ b ∈ M, b ∈ B) → q ∈ connectedComponentIn (M ∩ A)ᶜ p := by
    rintro A B hA hne ⟨b, hbM, hbB⟩
    by_contra h
    have hmem : M ∩ A ∈ 𝒮 := ⟨inter_subset_left.trans hMmem.1, hMmem.2.1.inter hA, h⟩
    have := hM.le_of_le hmem inter_subset_left hbM
    exact (hne ▸ (⟨hbM, this.2, hbB⟩ : b ∈ M ∩ (A ∩ B)) : b ∈ (∅ : Set ℂ))
  have hpM : p ∉ M := fun h => hp (hMF h)
  have hqM : q ∉ M := fun h => hq (hMF h)
  have h1 := hproper hA hne ⟨b, hbM, hbB⟩
  have h2 := hproper hB (by rw [inter_comm B A]; exact hne) ⟨a, haM, haA⟩
  have h3 := not_separates_union (hMmem.2.1.inter hA) (hMmem.2.1.inter hB) (disjoint_left.2 fun z hz hz' => (hne ▸ (⟨hz.1, hz.2, hz'.2⟩ : z ∈ M ∩ (A ∩ B)) : z ∈ (∅ : Set ℂ)))
    (fun h => hpM h.1) (fun h => hpM h.1) (fun h => hqM h.1) (fun h => hqM h.1) h1 h2
  rw [← inter_union_distrib_left, inter_eq_left.2 hAB] at h3
  exact hMmem.2.2 h3

/-- **The same in an open set that is homeomorphic to the plane.** `F` is closed in `Ω`; separation is meant in `Ω`. -/
theorem exists_connected_separator_of_homeomorph {Ω : Set ℂ} (e : Ω ≃ₜ ℂ) {F : Set ℂ} (hF : IsClosed ((↑) ⁻¹' F : Set Ω)) {p q : ℂ} (hpΩ : p ∈ Ω) (hqΩ : q ∈ Ω) (hp : p ∉ F) (hq : q ∉ F)
    (h : q ∉ connectedComponentIn (Ω \ F) p) :
    ∃ M ⊆ F, M ⊆ Ω ∧ IsClosed ((↑) ⁻¹' M : Set Ω) ∧ IsPreconnected M ∧ q ∉ connectedComponentIn (Ω \ M) p := by
  set F' : Set ℂ := e '' ((↑) ⁻¹' F) with hF'
  have hF'c : IsClosed F' := e.isClosedMap _ hF
  have hoff : ∀ {x : ℂ} (hx : x ∈ Ω), x ∉ F → e ⟨x, hx⟩ ∉ F' := by
    rintro x hx hxF ⟨y, hy, he⟩
    rw [e.injective he] at hy
    exact hxF hy
  -- a connected set in the plane off `e(N)` gives one in `Ω` off `N`
  have hdown : ∀ {N : Set Ω}, e ⟨q, hqΩ⟩ ∈ connectedComponentIn (e '' N)ᶜ (e ⟨p, hpΩ⟩) → e ⟨p, hpΩ⟩ ∉ e '' N → q ∈ connectedComponentIn (Ω \ (↑) '' N) p := by
    intro N hN hpN
    have hc : IsPreconnected ((fun w => ((e.symm w : Ω) : ℂ)) '' connectedComponentIn (e '' N)ᶜ (e ⟨p, hpΩ⟩)) :=
      isPreconnected_connectedComponentIn.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
    refine hc.subset_connectedComponentIn ⟨_, mem_connectedComponentIn hpN, by simp⟩ ?_ ⟨_, hN, by simp⟩
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(e.symm w).2, ?_⟩
    rintro ⟨y, hy, he⟩
    exact connectedComponentIn_subset _ _ hw ⟨y, hy, by rw [Subtype.ext he]; simp⟩
  have hup : ∀ {N : Set Ω}, q ∈ connectedComponentIn (Ω \ (↑) '' N) p → p ∉ ((↑) '' N : Set ℂ) → e ⟨q, hqΩ⟩ ∈ connectedComponentIn (e '' N)ᶜ (e ⟨p, hpΩ⟩) := by
    intro N hN hpN
    have hsub := connectedComponentIn_subset (Ω \ (↑) '' N) p
    have hc : IsPreconnected ((↑) ⁻¹' connectedComponentIn (Ω \ (↑) '' N) p : Set Ω) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (hsub.trans sdiff_subset)]
        exact isPreconnected_connectedComponentIn)
    have hpc : p ∈ connectedComponentIn (Ω \ (↑) '' N) p := mem_connectedComponentIn ⟨hpΩ, hpN⟩
    refine (hc.image e e.continuous.continuousOn).subset_connectedComponentIn ⟨⟨p, hpΩ⟩, hpc, rfl⟩ ?_ ⟨⟨q, hqΩ⟩, hN, rfl⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    rw [e.injective he] at hy
    exact (hsub hx).2 ⟨x, hy, rfl⟩
  have hdiff : Ω \ (↑) '' ((↑) ⁻¹' F : Set Ω) = Ω \ F := by rw [Subtype.image_preimage_coe, sdiff_self_inter]
  obtain ⟨M, hMF, hMc, hMp, hM⟩ := exists_connected_separator hF'c (hoff hpΩ hp) (hoff hqΩ hq) fun h' => h (hdiff ▸ hdown h' (hoff hpΩ hp))
  set N : Set Ω := e ⁻¹' M with hN
  have heN : e '' N = M := e.image_preimage M
  have hNF : ((↑) '' N : Set ℂ) ⊆ F := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hMF hx
    rw [e.injective he] at hy
    exact hy
  refine ⟨(↑) '' N, hNF, Subtype.coe_image_subset _ _, ?_, ?_, fun h' => hM (heN ▸ hup h' fun h'' => hp (hNF h''))⟩
  · rw [preimage_image_eq _ Subtype.val_injective]
    exact hMc.preimage e.continuous
  · exact (((e.isPreconnected_preimage).2 hMp).image _ continuous_subtype_val.continuousOn)

/-- **The upper half plane is homeomorphic to the plane**, by `x + i y ↦ x + i log y`. -/
noncomputable def halfPlaneHomeo : {z : ℂ | 0 < z.im} ≃ₜ ℂ where
  toFun z := ⟨(z : ℂ).re, Real.log (z : ℂ).im⟩
  invFun w := ⟨⟨w.re, Real.exp w.im⟩, Real.exp_pos _⟩
  left_inv z := Subtype.ext (Complex.ext rfl (Real.exp_log z.2))
  right_inv w := Complex.ext rfl (Real.log_exp _)
  continuous_toFun := by
    refine (Complex.equivRealProdCLM.symm.continuous.comp (((Complex.continuous_re.comp continuous_subtype_val)).prodMk ((Complex.continuous_im.comp continuous_subtype_val).log fun z => (z.2 : 0 < (z : ℂ).im).ne'))).congr fun z => ?_
    exact Complex.ext (by simp) (by simp)
  continuous_invFun := by
    refine Continuous.subtype_mk ((Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im))).congr fun w => ?_) _
    exact Complex.ext (by simp) (by simp)

end MLC.Waves

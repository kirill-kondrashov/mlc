import MlcUnconditional.BottcherConj

/-!
# Finite sets of boundary parameters

A failure of local connectivity would give uncountably many boundary points
in the common intersection, even after countable exclusions. For a fixed
finite subset, bounded quasiconformal extensions must eventually fail for
all eligible ordered pairs at once (Section 13).
-/

open Set Filter Topology NoWanderingDomains

namespace MLC.Qc

open MLC.Quadratic MLC.Necklace

theorem boundary_packing_of_not_locallyConnectedAt {c : ℂ} (hc : c ∈ MandelbrotSet)
    (hunb : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q)
    (hn : ¬ Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩)
    {E : Set ℂ} (hE : E.Countable) :
    let S := {x ∈ frontier MandelbrotSet | ∀ q, ∀ C : RayCopy c q, x ∈ C.carrier} \ E
    ¬ S.Countable ∧ ∀ F ⊆ S, F.Finite → ∀ A : ℝ,
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → interior (K x) = ∅ →
        ¬ ∃ H, IsQCGeometric H A ∧ ∀ z, t ≤ green_function x z → H z = bconj x y z := by
  intro S
  constructor
  · intro hs
    apply hn
    exact locallyConnectedAt_of_countable_boundary hc hunb ((hs.union hE).mono (by unfold S; grind))
  intro F hF hf A
  refine (eventually_all_finite hf).2 fun x hx => (eventually_all_finite hf).2 fun y hy => ?_
  by_cases h : x ≠ y ∧ interior (K x) = ∅
  · obtain ⟨q,_,hp⟩ := hunb 0
    obtain ⟨C⟩ := exists_rayCopy hc hp
    have hm := C.subset_mandelbrot ((hF hx).1.2 q C)
    have hm' := C.subset_mandelbrot ((hF hy).1.2 q C)
    have hbad : ¬ ∀ ε : ℝ, 0 < ε → ∃ H, IsQCGeometric H A ∧
        ∀ z, ε ≤ green_function x z → H z = bconj x y z := by
      intro hall
      have conj := qcConj_of_extensions h.2 (differentiableOn_bconj hm hm')
        (fun _ hz => bconj_fc hm hm' hz) hall
      obtain ⟨V,ho,_,hs,hv⟩ := exists_open_of_qcConj hm h.1 conj
      exact (hF hx).1.1.2 (interior_maximal hs ho hv)
    rw [not_forall] at hbad
    obtain ⟨ε,hε⟩ := hbad
    rw [not_imp] at hε
    filter_upwards [eventually_lt_nhds hε.1 |>.filter_mono nhdsWithin_le_nhds] with t ht
    rintro _ _ ⟨H,hH,he⟩
    exact hε.2 ⟨H,hH,fun z hz => he z (ht.le.trans hz)⟩
  · exact Eventually.of_forall fun _ hne hi => (h ⟨hne,hi⟩).elim

/-- A uniformly bounded number of classes suffices. The colouring may change
at every height. Only the source of each comparison needs empty interior. -/
theorem locallyConnectedAt_of_finite_classes {c : ℂ} (hc : c ∈ MandelbrotSet)
    (hunb : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q)
    {E : Set ℂ} (hE : E.Countable) (N : ℕ) (A : ℝ)
    (h : let S := {x ∈ frontier MandelbrotSet | ∀ q, ∀ C : RayCopy c q, x ∈ C.carrier} \ E
         ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ colour : S → Fin N, ∀ x y : S, x ≠ y → colour x = colour y →
           interior (K x.val) = ∅ ∧ ∃ H, IsQCGeometric H A ∧
             ∀ z, t ≤ green_function x.val z → H z = bconj x.val y.val z) :
    Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  by_contra hn
  let S := {x ∈ frontier MandelbrotSet | ∀ q, ∀ C : RayCopy c q, x ∈ C.carrier} \ E
  obtain ⟨hu,hf⟩ := boundary_packing_of_not_locallyConnectedAt hc hunb hn hE
  have hi : S.Infinite := fun hfin => hu hfin.countable
  let f : Fin (N + 1) → S := fun i => hi.natEmbedding S i.val
  have inj : Function.Injective f := fun _ _ e => Fin.ext ((hi.natEmbedding S).injective e)
  have sub : range (fun i => (f i).val) ⊆ S := by
    rintro _ ⟨i,rfl⟩
    exact (f i).property
  obtain ⟨t,⟨colour,hc'⟩,ht⟩ := (h.and_eventually (hf _ sub (finite_range _) A)).exists
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (colour ∘ f) (by simp)
  have ne := inj.ne hij
  obtain ⟨hem,hext⟩ := hc' (f i) (f j) ne he
  exact ht _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ (fun e => ne (Subtype.ext e)) hem hext

end MLC.Qc

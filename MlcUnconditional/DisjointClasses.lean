import MlcUnconditional.PathLift
import MlcUnconditional.OrthoArcs
import MlcUnconditional.CrossingArcs

/-!
# Disjoint paths give disjoint perpendiculars

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* **`unlinked_of_disjoint`**: if two paths between holes are disjoint, then no lift of the first one links its marks with those of a lift of the second one.
* **`orthoArcs_of_disjoint`**: so the perpendiculars of the two classes have disjoint images in the surface, or the classes are equal.
* **`injOn_orthoArc_of_simple`**: the perpendicular of the class of a simple path is embedded.
-/

open Set Metric Filter Topology

namespace MLC.Waves

noncomputable section

variable {Q : ℂ → ℂ} {𝓛 : Set Seg} {T T' S S' : Set ℂ} {L L' M M' : Seg}

/-- The marks as sets in the plane. -/
def real (L : Seg) : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc L.a L.b

lemma isPreconnected_real (L : Seg) : IsPreconnected (real L) := isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn

/-- A lift with its two marks is connected. -/
lemma LiftOf.connected_union (h : LiftOf Q T L L' S) : IsPreconnected (S ∪ (real L ∪ real L')) := by
  obtain ⟨x, hx, hxc⟩ := h.first
  obtain ⟨y, hy, hyc⟩ := h.second
  have h1 : IsPreconnected (S ∪ {(x : ℂ), (y : ℂ)}) := h.connected.subset_closure subset_union_left (union_subset subset_closure (by
    rintro z (rfl | rfl); exacts [hxc, hyc]))
  have h2 := (h1.union (x : ℂ) (mem_union_right _ (mem_insert _ _)) (⟨x, hx, rfl⟩ : (x : ℂ) ∈ real L) (isPreconnected_real L)).union (y : ℂ) (mem_union_left _ (mem_union_right _ (mem_insert_of_mem _ rfl))) (⟨y, hy, rfl⟩ : (y : ℂ) ∈ real L') (isPreconnected_real L')
  have e : S ∪ {(x : ℂ), (y : ℂ)} ∪ real L ∪ real L' = S ∪ (real L ∪ real L') := by
    ext z; constructor
    · rintro (((h | rfl | rfl) | h) | h)
      · exact .inl h
      · exact .inr (.inl ⟨x, hx, rfl⟩)
      · exact .inr (.inr ⟨y, hy, rfl⟩)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inl (.inl h))
      · exact .inl (.inr h)
      · exact .inr h
  rwa [e] at h2

/-- The image under a Möbius map that is finite on the two marks. -/
lemma LiftOf.moved (h : LiftOf Q T L L' S) {κ : Moebius} (hL : κ.Fits L) (hL' : κ.Fits L') :
    IsCompact (κ.onPlane '' (S ∪ (real L ∪ real L'))) ∧ IsPreconnected (κ.onPlane '' (S ∪ (real L ∪ real L'))) ∧ ∀ z ∈ κ.onPlane '' (S ∪ (real L ∪ real L')), 0 ≤ z.im := by
  have hc : ContinuousOn κ.onPlane (S ∪ (real L ∪ real L')) := by
    rintro z (hz | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · have h1 : Continuous fun z : ℂ => (κ.p : ℂ) * z + κ.q := by fun_prop
      have h2 : Continuous fun z : ℂ => (κ.r : ℂ) * z + κ.s := by fun_prop
      exact (h1.continuousAt.div h2.continuousAt (Moebius.den_ne (h.sub hz))).continuousWithinAt
    · exact (Moebius.continuousAt_onPlane (hL.ne ht)).continuousWithinAt
    · exact (Moebius.continuousAt_onPlane (hL'.ne ht)).continuousWithinAt
  refine ⟨h.compact.image_of_continuousOn hc, h.connected_union.image _ hc, ?_⟩
  rintro _ ⟨z, hz | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩, rfl⟩
  · exact (Moebius.onPlane_im (h.sub hz)).le
  · rw [Moebius.onPlane_ofReal, Complex.ofReal_im]
  · rw [Moebius.onPlane_ofReal, Complex.ofReal_im]

/-- **Lifts that do not meet are not linked.** -/
theorem unlinked_of_avoid {g : Moebius} (ha : ∀ z ∈ S, g.onPlane z ∉ S') (h : LiftOf Q T L L' S) (h' : LiftOf Q T' M M' S') (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLL : L.Left L') (hk : Keeps g 𝓛) : Unlinked g L L' M M' := by
  intro x hx x' hx' y hy y' hy' dx dx' n1 n2 n3 n4 hl
  obtain ⟨κ, σ, C⟩ := exists_coordinate (L' := L') (M := M) (M' := M') hk hL hM hM' hLL
  obtain ⟨c1, p1, u1⟩ := h.moved C.first C.first'
  obtain ⟨c2, p2, u2⟩ := h'.moved C.second C.second'
  -- the two sets are disjoint
  have hno : ∀ {A B : Seg}, A ∈ 𝓛 → B ∈ 𝓛 → ∀ (hA : κ.Fits A) (hB : σ.Fits B) {s : ℝ}, s ∈ Icc A.a A.b → g.den s ≠ 0 → g.onLine s ∉ Icc B.a B.b → ∀ t ∈ Icc A.a A.b, ∀ w ∈ Icc B.a B.b, κ.onLine t ≠ σ.onLine w := by
    intro A B mA mB hA hB s hs _ hsB t ht w hw e
    obtain ⟨f, hf⟩ := C.same mA mB hA hB ((C.apart mA mB hA hB).eq_of_mem (e ▸ Moebius.seg_mem hB hw) (Moebius.seg_mem hA ht))
    exact hsB (hf ▸ Moebius.seg_mem f hs)
  have hreal : ∀ t ∈ Icc L.a L.b ∪ Icc L'.a L'.b, ∀ w ∈ Icc M.a M.b ∪ Icc M'.a M'.b, κ.onLine t ≠ σ.onLine w := by
    rintro t (ht | ht) w (hw | hw)
    · exact hno hL hM C.first C.second hx dx n1 t ht w hw
    · exact hno hL hM' C.first C.second' hx dx n2 t ht w hw
    · exact hno hL' hM C.first' C.second hx' dx' n3 t ht w hw
    · exact hno hL' hM' C.first' C.second' hx' dx' n4 t ht w hw
  have hpt : ∀ {A B : Seg} {z : ℂ}, z ∈ real A ∪ real B → ∃ t ∈ Icc A.a A.b ∪ Icc B.a B.b, (t : ℂ) = z := by
    rintro A B z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩); exacts [⟨t, .inl ht, rfl⟩, ⟨t, .inr ht, rfl⟩]
  have hdis : Disjoint (κ.onPlane '' (S ∪ (real L ∪ real L'))) (σ.onPlane '' (S' ∪ (real M ∪ real M'))) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · -- two points of the lifts over one point
      have hzu : 0 < z.im := h.sub hz
      have hwu : 0 < w.im := h'.sub hw
      rw [C.plane z hzu] at e
      have e2 := congrArg σ.inv.onPlane e
      rw [Moebius.onPlane_inv hwu, Moebius.onPlane_inv (Moebius.onPlane_im hzu)] at e2
      exact ha z hz (e2 ▸ hw)
    · obtain ⟨t, -, rfl⟩ := hpt hw
      have h1 : 0 < (κ.onPlane z).im := Moebius.onPlane_im (h.sub hz)
      rw [← e, Moebius.onPlane_ofReal, Complex.ofReal_im] at h1; exact lt_irrefl _ h1
    · obtain ⟨t, -, rfl⟩ := hpt hz
      have h1 : 0 < (σ.onPlane w).im := Moebius.onPlane_im (h'.sub hw)
      rw [e, Moebius.onPlane_ofReal, Complex.ofReal_im] at h1; exact lt_irrefl _ h1
    · obtain ⟨t, ht, rfl⟩ := hpt hz
      obtain ⟨s, hs, rfl⟩ := hpt hw
      rw [Moebius.onPlane_ofReal, Moebius.onPlane_ofReal] at e
      exact hreal t ht s hs (by exact_mod_cast e.symm)
  -- the linked points
  obtain ⟨s1, s2⟩ := C.line x dx (C.first.ne hx)
  obtain ⟨s3, s4⟩ := C.line x' dx' (C.first'.ne hx')
  rw [← links_moved s1 s3 (C.second.ne hy) (C.second'.ne hy'), ← s2, ← s4] at hl
  have m1 : ((κ.onLine x : ℝ) : ℂ) ∈ κ.onPlane '' (S ∪ (real L ∪ real L')) := ⟨x, .inr (.inl ⟨x, hx, rfl⟩), Moebius.onPlane_ofReal⟩
  have m2 : ((κ.onLine x' : ℝ) : ℂ) ∈ κ.onPlane '' (S ∪ (real L ∪ real L')) := ⟨x', .inr (.inr ⟨x', hx', rfl⟩), Moebius.onPlane_ofReal⟩
  have m3 : ((σ.onLine y : ℝ) : ℂ) ∈ σ.onPlane '' (S' ∪ (real M ∪ real M')) := ⟨y, .inr (.inl ⟨y, hy, rfl⟩), Moebius.onPlane_ofReal⟩
  have m4 : ((σ.onLine y' : ℝ) : ℂ) ∈ σ.onPlane '' (S' ∪ (real M ∪ real M')) := ⟨y', .inr (.inr ⟨y', hy', rfl⟩), Moebius.onPlane_ofReal⟩
  have key : ∀ {a a' b b' : ℝ}, (a : ℂ) ∈ κ.onPlane '' (S ∪ (real L ∪ real L')) → (a' : ℂ) ∈ κ.onPlane '' (S ∪ (real L ∪ real L')) → (b : ℂ) ∈ σ.onPlane '' (S' ∪ (real M ∪ real M')) → (b' : ℂ) ∈ σ.onPlane '' (S' ∪ (real M ∪ real M')) → Links a a' b b' → a < a' → b < b' → False := by
    intro a a' b b' q1 q2 q3 q4 hl ha hb
    rcases hl.lt_or ha hb with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩
    · exact Plane.not_linked c1.isClosed p1 p2 u1 u2 hdis q1 q2 q3 q4 i1 i2 i3
    · exact Plane.not_linked c2.isClosed p2 p1 u2 u1 hdis.symm q3 q4 q1 q2 i1 i2 i3
  have ne1 : κ.onLine x ≠ κ.onLine x' := fun e => by
    have h0 : L.b < L'.a := hLL
    linarith [Moebius.onLine_inj (C.first.ne hx) (C.first'.ne hx') e, hx.2, hx'.1]
  have ne2 : σ.onLine y ≠ σ.onLine y' := fun e => by
    rw [Links, e] at hl
    nlinarith [mul_self_nonneg ((κ.onLine x - σ.onLine y') * (κ.onLine x' - σ.onLine y'))]
  rcases lt_or_gt_of_ne ne1 with a | a <;> rcases lt_or_gt_of_ne ne2 with b | b
  · exact key m1 m2 m3 m4 hl a b
  · exact key m1 m2 m4 m3 hl.swap' a b
  · exact key m2 m1 m3 m4 hl.swap a b
  · exact key m2 m1 m4 m3 hl.swap.swap' a b

/-- **Disjoint paths are not linked.** -/
theorem unlinked_of_disjoint (hT : Disjoint T T') (h : LiftOf Q T L L' S) (h' : LiftOf Q T' M M' S') (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLL : L.Left L') {g : Moebius} (hg : IsDeck Q g) (hk : Keeps g 𝓛) : Unlinked g L L' M M' :=
  unlinked_of_avoid (fun z hz hz' => disjoint_left.1 hT (h.image ⟨z, hz, rfl⟩) (h'.image ⟨_, hz', hg z (h.sub hz)⟩)) h h' hL hL' hM hM' hLL hk

/-- **Deck transformations are free**: one with a fixed point is the identity. -/
theorem deck_free {P₀ : ℂ → ℂ} {Y : Set ℂ} (hP : IsDiscCov P₀ (ball 0 1) Y) {g : Moebius} (hg : IsDeck (P₀ ∘ uncayley) g) (hv : ∃ v ∈ upper, g.onPlane v = v) : ∀ v ∈ upper, g.onPlane v = v := by
  obtain ⟨v, hv, hfix⟩ := hv
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  set F : ℂ → ℂ := fun z => uncayley (g.onPlane (cayley 1 z)) with hF
  have hFm : MapsTo F (ball 0 1) (ball 0 1) := fun z hz => uncayley_mem (Moebius.onPlane_im (hC.mapsTo hz))
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    have h1 : DifferentiableOn ℂ uncayley upper := fun z hz => by
      have h2 : DifferentiableAt ℂ (fun w : ℂ => (2 * Complex.I * w + 1) / (2 * Complex.I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
      exact h2.differentiableWithinAt
    have h3 : DifferentiableOn ℂ g.onPlane upper := fun z hz => by
      have h2 : DifferentiableAt ℂ (fun z : ℂ => (g.p * z + g.q) / (g.r * z + g.s)) z := by fun_prop (disch := exact Moebius.den_ne hz)
      exact h2.differentiableWithinAt
    exact h1.comp (h3.comp (differentiableOn_cayley norm_one) hC.mapsTo) fun z hz => Moebius.onPlane_im (hC.mapsTo hz)
  have hFP : ∀ z ∈ ball (0 : ℂ) 1, P₀ (F z) = P₀ z := fun z hz => by
    have h1 := hg _ (hC.mapsTo hz)
    rw [Function.comp_apply, Function.comp_apply, uncayley_cayley hz] at h1
    exact h1
  have h4 := hP.unique hFd differentiableOn_id hFm hFP (uncayley_mem hv) (by simp only [hF]; rw [cayley_uncayley hv, hfix]; rfl)
  intro w hw
  have h5 := h4 (uncayley_mem hw)
  simp only [hF] at h5
  rw [cayley_uncayley hw] at h5
  rw [← cayley_uncayley (Moebius.onPlane_im (g := g) hw), h5]
  exact cayley_uncayley hw

/-- **A simple path is not linked with itself.** -/
theorem unlinked_self (hQ : ∀ g : Moebius, IsDeck Q g → (∃ v ∈ upper, g.onPlane v = v) → ∀ v ∈ upper, g.onPlane v = v) (h : LiftOf Q T L L' S) (hi : InjOn Q S) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hLL : L.Left L') {g : Moebius} (hg : IsDeck Q g) (hk : Keeps g 𝓛) : Unlinked g L L' L L' := by
  by_cases hid : ∀ v ∈ upper, g.onPlane v = v
  · -- the identity on the line too
    intro x hx x' _ y _ y' _ dx _ n1
    have hcl : (x : ℂ) ∈ closure upper := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨x + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
      · change 0 < (x + ((ε / 2 : ℝ) : ℂ) * Complex.I : ℂ).im
        simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]; linarith
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
    have hne : (𝓝[upper] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have h1 : Tendsto g.onPlane (𝓝[upper] (x : ℂ)) (𝓝 (g.onPlane x)) := (Moebius.continuousAt_onPlane dx).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto g.onPlane (𝓝[upper] (x : ℂ)) (𝓝 (x : ℂ)) := (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin] with v hv using (hid v hv).symm)
    have h3 := tendsto_nhds_unique h1 h2
    rw [Moebius.onPlane_ofReal] at h3
    have h4 : g.onLine x = x := by exact_mod_cast h3
    exact absurd (by rw [h4]; exact hx) n1
  · refine unlinked_of_avoid (fun z hz hz' => hid (hQ g hg ⟨z, h.sub hz, ?_⟩)) h h hL hL' hL hL' hLL hk
    exact hi hz' hz (hg z (h.sub hz))

/-- **Perpendiculars of disjoint paths.** The images are disjoint, or the two paths are of one class. -/
theorem orthoArcs_of_disjoint (hQ : MarkedCover Q 𝓛) (hk : ∀ g : Moebius, IsDeck Q g → Keeps g 𝓛) (hT : Disjoint T T') (h : LiftOf Q T L L' S) (h' : LiftOf Q T' M M' S') (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLL : L.Left L') :
    Disjoint (Q '' orthoArc L L') (Q '' orthoArc M M') ∨ SameClass Q L L' M M' :=
  eq_of_orthoArcs_meet hQ hL hL' hM hM' fun _ hg => unlinked_of_disjoint hT h h' hL hL' hM hM' hLL hg (hk _ hg)

/-- **The perpendicular of the class of a simple path is embedded.** -/
theorem injOn_orthoArc_of_simple (hQ : MarkedCover Q 𝓛) (hk : ∀ g : Moebius, IsDeck Q g → Keeps g 𝓛) (hfree : ∀ g : Moebius, IsDeck Q g → (∃ v ∈ upper, g.onPlane v = v) → ∀ v ∈ upper, g.onPlane v = v) (h : LiftOf Q T L L' S) (hi : InjOn Q S) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hLL : L.Left L') : InjOn Q (orthoArc L L') :=
  injOn_orthoArc hQ hL hL' fun _ hg => unlinked_self hfree h hi hL hL' hLL hg (hk _ hg)

end

end MLC.Waves

import MlcUnconditional.MarkChart

/-!
# Between two perpendiculars of different classes there is a hole

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* `Moebius.map_perp`, `Moebius.onLine_eq`: perpendiculars in any order of the marks; two real Möbius maps that agree on the half plane agree on the line.
* **`sameClass_of_side`**: let `A`, `B` be two disjoint embedded perpendiculars, both from a mark over one hole to a mark over another one. If a simply connected part `D` of the surface is next to `A`, on the outer side in the chart of the first mark, and contains every connected set off `A ∪ B` that it meets, then a deck transformation moves the marks of `B` to those of `A`.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

open PolarChart

variable {L M L' M' : Seg} {x y x' y' : ℝ} {Q : ℂ → ℂ}

/-- Two real Möbius maps that agree on the half plane agree on the line. -/
lemma Moebius.onLine_eq {f g : Moebius} (h : ∀ v ∈ upper, f.onPlane v = g.onPlane v) {t : ℝ} (hf : f.den t ≠ 0) (hg : g.den t ≠ 0) : f.onLine t = g.onLine t := by
  have hne : (𝓝[upper] (t : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ⟨t + ((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩)
    · change 0 < (t + ((ε / 2 : ℝ) : ℂ) * I : ℂ).im
      simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]; linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
  have h1 : Tendsto f.onPlane (𝓝[upper] (t : ℂ)) (𝓝 (f.onPlane t)) := (Moebius.continuousAt_onPlane hf).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f.onPlane (𝓝[upper] (t : ℂ)) (𝓝 (g.onPlane t)) := ((Moebius.continuousAt_onPlane hg).tendsto.mono_left nhdsWithin_le_nhds).congr' (by
    filter_upwards [self_mem_nhdsWithin] with v hv using (h v hv).symm)
  have h3 := tendsto_nhds_unique h1 h2
  rw [Moebius.onPlane_ofReal, Moebius.onPlane_ofReal] at h3
  exact_mod_cast h3

/-- Moved perpendiculars. -/
lemma Moebius.map_perp {g : Moebius} (h : g.Fits L) (h' : g.Fits M) (hLM : L.Left M ∨ M.Left L) (hp : Perp L M x y) : Perp (Moebius.seg h) (Moebius.seg h') (g.onLine x) (g.onLine y) := by
  rcases hLM with hl | hl
  · rcases Moebius.map_ortho h h' (hp.ortho hl) with o | o
    · exact o.perp
    · exact o.perp.symm
  · rcases Moebius.map_ortho h' h (hp.symm.ortho hl) with o | o
    · exact o.perp.symm
    · exact o.perp

/-- The image of a moved arc in the surface is the same. -/
lemma image_geod_moved {g : Moebius} (hg : IsDeck Q g) (hx : g.den x ≠ 0) (hy : g.den y ≠ 0) : Q '' geod (g.onLine x) (g.onLine y) = Q '' geod x y := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := Moebius.map_geod (g := g.inv) hz (Moebius.den_inv_ne hx) (Moebius.den_inv_ne hy)
    rw [Moebius.onLine_inv hx, Moebius.onLine_inv hy] at h1
    exact ⟨_, h1, hg.inv z hz.1⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, Moebius.map_geod hz hx hy, hg z hz.1⟩

lemma injOn_geod_moved {g : Moebius} (hg : IsDeck Q g) (hx : g.den x ≠ 0) (hy : g.den y ≠ 0) (hi : InjOn Q (geod x y)) : InjOn Q (geod (g.onLine x) (g.onLine y)) := by
  intro z hz w hw e
  have key : ∀ {z : ℂ}, z ∈ geod (g.onLine x) (g.onLine y) → g.inv.onPlane z ∈ geod x y := fun {z} hz => by
    have h1 := Moebius.map_geod (g := g.inv) hz (Moebius.den_inv_ne hx) (Moebius.den_inv_ne hy)
    rwa [Moebius.onLine_inv hx, Moebius.onLine_inv hy] at h1
  have h1 := hi (key hz) (key hw) (by rw [hg.inv z hz.1, hg.inv w hw.1, e])
  have h2 : ∀ {z : ℂ}, z ∈ upper → g.onPlane (g.inv.onPlane z) = z := fun {z} hz => by have := Moebius.onPlane_inv (g := g.inv) (z := z) hz; rwa [Moebius.inv_inv] at this
  rw [← h2 hz.1, h1, h2 hw.1]

lemma dilation_onLine {l : ℝ} (hl : 0 < l) (t : ℝ) : (dilation hl).den t ≠ 0 ∧ (dilation hl).onLine t = l * t := by
  have h1 : Real.sqrt l ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have h2 : (dilation hl).den t = (Real.sqrt l)⁻¹ := by simp [Moebius.den, dilation]
  have h3 : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hl.le
  refine ⟨by rw [h2]; exact inv_ne_zero h1, ?_⟩
  rw [Moebius.onLine, h2]; simp only [dilation]; field_simp; linear_combination t * h3

/-- The mark is reached from the chart on the half line. -/
lemma toMark_mem {t : ℝ} (ht : 0 < t) : (toMark L).den t ≠ 0 ∧ (toMark L).onLine t ∈ Icc L.a L.b := by
  have h1 : t + 1 ≠ 0 := by linarith
  refine ⟨toMark_den_ne h1, ?_⟩
  rw [toMark_onLine h1]
  have hL := L.lt
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- A composition on the line, in steps. -/
lemma Moebius.comp_step {m g : Moebius} {s t u : ℝ} (h : g.den s ≠ 0 ∧ g.onLine s = t) (h' : m.den t ≠ 0 ∧ m.onLine t = u) : (m.comp g).den s ≠ 0 ∧ (m.comp g).onLine s = u := by
  obtain ⟨a1, rfl⟩ := h
  obtain ⟨b1, rfl⟩ := h'
  exact ⟨by rw [Moebius.den_comp a1]; exact mul_ne_zero b1 a1, Moebius.onLine_comp a1 b1⟩

lemma Moebius.inv_step {g : Moebius} {s t : ℝ} (h : g.den s ≠ 0 ∧ g.onLine s = t) : g.inv.den t ≠ 0 ∧ g.inv.onLine t = s := by
  obtain ⟨a1, rfl⟩ := h
  exact ⟨Moebius.den_inv_ne a1, Moebius.onLine_inv a1⟩

/-- **The comparison of two charts**, with the next half circles chosen by dilations. -/
theorem dilations_of_side {Q₁ Q₂ : ℂ → ℂ} {A B D : Set ℂ} {ρ ρ' r r' : ℝ} (c₁ : PolarChart Q₁ A B ρ ρ') (c₂ : PolarChart Q₂ A B r r') {τ τ₀ : Moebius} (hτ : ∀ v ∈ upper, Q₂ (τ.onPlane v) = Q₁ v) (hτ₀ : ∀ v ∈ upper, Q₂ (τ₀.onPlane v) = Q₁ v)
    (s₁ : τ.den ρ ≠ 0 ∧ τ.onLine ρ = -r) (s₂ : τ.den (-ρ) ≠ 0 ∧ τ.onLine (-ρ) = r) (t₁ : τ₀.den ρ' ≠ 0 ∧ τ₀.onLine ρ' = -r') (t₂ : τ₀.den (-ρ') ≠ 0 ∧ τ₀.onLine (-ρ') = r')
    (hfree : ∀ g : Moebius, IsDeck Q₁ g → (∃ v ∈ upper, g.onPlane v = v) → ∀ v ∈ upper, g.onPlane v = v)
    (hcomp : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q₁ v ∉ A ∪ B) → (∃ v ∈ F, Q₁ v ∈ D) → ∀ v ∈ F, Q₁ v ∈ D)
    (hinj : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q₁ v ∈ D) → ∀ v ∈ F, ∀ w ∈ F, Q₁ v = Q₁ w → v = w)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hside : ∃ᶠ s in 𝓝[>] ρ, Q₁ (pt s θ) ∈ D) :
    ∃ l₁ l₂, Dil Q₁ l₁ ∧ Dil Q₂ l₂ ∧ ∀ v ∈ upper, τ.onPlane (l₁ * v) = l₂ * τ₀.onPlane v := by
  obtain ⟨l₁, hl₁, hlt₁, free₁⟩ := c₁.next_above
  obtain ⟨l₂, hl₂, hlt₂, free₂⟩ := c₂.next_below
  obtain ⟨τ', hτ'd⟩ : ∃ τ' : Moebius, τ' = (dilation hl₂.1).comp (τ₀.comp (dilation hl₁.1).inv) := ⟨_, rfl⟩
  have hl₁c : (l₁ : ℂ) ≠ 0 := by exact_mod_cast hl₁.1.ne'
  have hδ : ∀ v ∈ upper, (dilation hl₁.1).inv.onPlane v = ((l₁⁻¹ : ℝ) : ℂ) * v := fun v hv => by
    have h1 := Moebius.onPlane_inv (g := dilation hl₁.1) (mul_mem_upper (inv_pos.2 hl₁.1) hv)
    rw [dilation_onPlane, ofReal_inv, mul_inv_cancel_left₀ hl₁c] at h1
    rw [h1, ofReal_inv]
  have hv' : ∀ v ∈ upper, τ'.onPlane v = l₂ * τ₀.onPlane (((l₁⁻¹ : ℝ) : ℂ) * v) := fun v hv => by
    have h1 : 0 < ((τ₀.comp (dilation hl₁.1).inv).onPlane v).im := Moebius.onPlane_im hv
    rw [hτ'd, Moebius.onPlane_comp hv, dilation_onPlane, Moebius.onPlane_comp hv, hδ v hv]
  have hQ' : ∀ v ∈ upper, Q₂ (τ'.onPlane v) = Q₁ v := fun v hv => by
    have h1 := mul_mem_upper (inv_pos.2 hl₁.1) hv
    rw [hv' v hv, hl₂.2 _ (Moebius.onPlane_im h1), hτ₀ _ h1, hl₁.inv.2 v hv]
  have hδi : ∀ t : ℝ, (dilation hl₁.1).inv.den (l₁ * t) ≠ 0 ∧ (dilation hl₁.1).inv.onLine (l₁ * t) = t := fun t => Moebius.inv_step (dilation_onLine hl₁.1 t)
  have u₁ : τ'.den (l₁ * ρ') ≠ 0 ∧ τ'.onLine (l₁ * ρ') = l₂ * -r' := by rw [hτ'd]; exact Moebius.comp_step (Moebius.comp_step (hδi _) t₁) (dilation_onLine hl₂.1 _)
  have u₂ : τ'.den (l₁ * -ρ') ≠ 0 ∧ τ'.onLine (l₁ * -ρ') = l₂ * r' := by rw [hτ'd]; exact Moebius.comp_step (Moebius.comp_step (hδi _) t₂) (dilation_onLine hl₂.1 _)
  rw [mul_neg] at u₂
  have heq := charts_eq (c₁.scale hl₁) (c₂.scale hl₂) hlt₁ hlt₂ free₁ free₂ hτ hQ' s₁.1 s₂.1 s₁.2 s₂.2 u₁.1 u₂.1 (by rw [u₁.2, mul_neg]) u₂.2 hfree hcomp hinj hθ hside
  refine ⟨l₁, l₂, hl₁, hl₂, fun v hv => ?_⟩
  have h1 := mul_mem_upper hl₁.1 hv
  rw [heq _ h1, hv' _ h1, ofReal_inv, inv_mul_cancel_left₀ hl₁c]

lemma continuousOn_onPlane (g : Moebius) : ContinuousOn g.onPlane upper := fun z hz => by
  have h1 : Continuous fun z : ℂ => (g.p : ℂ) * z + g.q := by fun_prop
  have h2 : Continuous fun z : ℂ => (g.r : ℂ) * z + g.s := by fun_prop
  exact (h1.continuousAt.div h2.continuousAt (Moebius.den_ne hz)).continuousWithinAt

/-- Deck transformations of a chart are free too. -/
lemma chart_free {μ : Moebius} (hfree : ∀ g : Moebius, IsDeck Q g → (∃ v ∈ upper, g.onPlane v = v) → ∀ v ∈ upper, g.onPlane v = v) : ∀ g : Moebius, IsDeck (Q ∘ μ.onPlane) g → (∃ v ∈ upper, g.onPlane v = v) → ∀ v ∈ upper, g.onPlane v = v := by
  rintro g hg ⟨v, hv, hfix⟩
  have hr : ∀ z ∈ upper, μ.onPlane (μ.inv.onPlane z) = z := fun z hz => by have := Moebius.onPlane_inv (g := μ.inv) (z := z) hz; rwa [Moebius.inv_inv] at this
  have hu : ∀ u ∈ upper, μ.onPlane u ∈ upper := fun u hu => Moebius.onPlane_im hu
  have h1 : IsDeck Q (μ.comp (g.comp μ.inv)) := fun z hz => by
    have h2 : 0 < (μ.inv.onPlane z).im := Moebius.onPlane_im hz
    have h4 := hg _ h2
    rw [Function.comp_apply, Function.comp_apply, hr z hz] at h4
    rw [Moebius.onPlane_comp hz, Moebius.onPlane_comp hz]; exact h4
  have h5 : ∀ u ∈ upper, (μ.comp (g.comp μ.inv)).onPlane (μ.onPlane u) = μ.onPlane (g.onPlane u) := fun u hu' => by
    rw [Moebius.onPlane_comp (hu u hu'), Moebius.onPlane_comp (hu u hu'), Moebius.onPlane_inv hu']
  have h6 := hfree _ h1 ⟨μ.onPlane v, hu v hv, by rw [h5 v hv, hfix]⟩
  intro u hu'
  have h7 := h6 _ (hu u hu')
  rw [h5 u hu'] at h7
  have h8 := congrArg μ.inv.onPlane h7
  rwa [Moebius.onPlane_inv (Moebius.onPlane_im hu'), Moebius.onPlane_inv hu'] at h8

/-- A dilation of the chart as a deck transformation that keeps the mark. -/
lemma exists_deck_of_dil {l : ℝ} (hl : Dil (Q ∘ (toMark L).onPlane) l) : ∃ k : Moebius, IsDeck Q k ∧ (∀ z ∈ upper, k.onPlane z = (toMark L).onPlane (l * (toMark L).inv.onPlane z)) ∧ ∀ t ∈ Ioo L.a L.b, k.den t ≠ 0 ∧ k.onLine t ∈ Icc L.a L.b := by
  refine ⟨(toMark L).comp ((dilation hl.1).comp (toMark L).inv), fun z hz => ?_, fun z hz => ?_, fun t ht => ?_⟩
  · have h1 : 0 < ((toMark L).inv.onPlane z).im := Moebius.onPlane_im hz
    have h3 := hl.2 _ h1
    rw [Function.comp_apply, Function.comp_apply, toMark_right hz] at h3
    rw [Moebius.onPlane_comp hz, Moebius.onPlane_comp hz, dilation_onPlane]; exact h3
  · rw [Moebius.onPlane_comp hz, Moebius.onPlane_comp hz, dilation_onPlane]
  · have hr : 0 < markRadius L t := markRadius_pos ht
    have h1 : markRadius L t + 1 ≠ 0 := by linarith
    have h2 : (toMark L).onLine (markRadius L t) = t := by
      have hb : L.b - t ≠ 0 := (sub_pos.2 ht.2).ne'
      have e1 : markRadius L t * (L.b - t) = t - L.a := div_mul_cancel₀ _ hb
      rw [toMark_onLine h1, div_eq_iff h1]; linear_combination e1
    obtain ⟨q1, q2⟩ := toMark_mem (L := L) (mul_pos hl.1 hr)
    obtain ⟨a1, a2⟩ := Moebius.comp_step (Moebius.comp_step (Moebius.inv_step ⟨toMark_den_ne h1, h2⟩) (dilation_onLine hl.1 _)) ⟨q1, rfl⟩
    exact ⟨a1, by rw [a2]; exact q2⟩

/-- What is assumed of the covering and its marks. -/
structure GoodCover (Q : ℂ → ℂ) (𝓛 : Set Seg) : Prop where
  cover : MarkedCover Q 𝓛
  ne : ∀ v ∈ upper, deriv Q v ≠ 0
  keeps : ∀ g : Moebius, IsDeck Q g → Keeps g 𝓛
  free : ∀ g : Moebius, IsDeck Q g → (∃ v ∈ upper, g.onPlane v = v) → ∀ v ∈ upper, g.onPlane v = v
  apart : ∀ A ∈ 𝓛, ∀ B ∈ 𝓛, Apart A B
  ends : ∀ A ∈ 𝓛, ∀ e ∈ Ioo A.a A.b, ∃ K : Set ℂ, e ∈ limitSet Q K ∧ ∀ w ∈ upper, 0 < infDist (Q w) K
  stab : ∀ A ∈ 𝓛, ∃ f : Moebius, IsDeck Q f ∧ (∃ v ∈ upper, f.onPlane v ≠ v) ∧ f.den A.a ≠ 0 ∧ f.onLine A.a = A.a

/-- `A` and `B` are over different holes: no deck transformation moves one onto the other. -/
def Foreign (Q : ℂ → ℂ) (A B : Seg) : Prop := ∀ g : Moebius, IsDeck Q g → ∀ h : g.Fits A, Moebius.seg h ≠ B

variable {𝓛 : Set Seg}

/-- If a point of `A` is moved into `B`, the marks are not foreign. -/
lemma Foreign.not_moved (h : Foreign Q L M) (hG : GoodCover Q 𝓛) (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) {g : Moebius} (hg : IsDeck Q g) {t : ℝ} (ht : t ∈ Icc L.a L.b) (hd : g.den t ≠ 0) : g.onLine t ∉ Icc M.a M.b := fun hin => by
  obtain ⟨k, hk⟩ := hG.keeps g hg L hL M hM t ht hd hin
  exact h g hg k hk

lemma Foreign.symm (h : Foreign Q L M) (hG : GoodCover Q 𝓛) (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) : Foreign Q M L := fun g hg k e => by
  have h1 := k.ne (Moebius.left_mem M)
  refine h.not_moved hG hL hM hg.inv (t := g.onLine M.a) (by rw [← e]; exact Moebius.left_mem _) (Moebius.den_inv_ne h1) ?_
  rw [Moebius.onLine_inv h1]; exact Moebius.left_mem M

lemma Foreign.ne (h : Foreign Q L M) : L ≠ M := by
  rintro rfl
  set ι : Moebius := ⟨1, 0, 0, 1, by ring⟩ with hι
  have ι1 : ∀ t, ι.den t ≠ 0 := fun t => by simp [hι, Moebius.den]
  have ι2 : ∀ t, ι.onLine t = t := fun t => by simp [hι, Moebius.onLine, Moebius.den]
  exact h ι (fun v _ => by simp [hι, Moebius.onPlane]) (Moebius.fits_of_ne fun t _ => ι1 t) (Seg.ext (ι2 _) (ι2 _))

/-- Being foreign is kept when the marks are moved. -/
lemma Foreign.moved (h : Foreign Q L M) (hG : GoodCover Q 𝓛) (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) {f g : Moebius} (hf : IsDeck Q f) (hg : IsDeck Q g) (kf : f.Fits L) (kg : g.Fits M) : Foreign Q (Moebius.seg kf) (Moebius.seg kg) := fun k hk h1 e => by
  have a1 := kf.ne (Moebius.left_mem L)
  have a2 := Moebius.seg_mem kf (Moebius.left_mem L)
  have a3 := h1.ne a2
  have a4 : k.onLine (f.onLine L.a) ∈ Icc (Moebius.seg kg).a (Moebius.seg kg).b := by rw [← e]; exact Moebius.seg_mem h1 a2
  -- the point comes from `M`
  have hc : ContinuousOn g.onLine (Icc M.a M.b) := fun t ht => (Moebius.continuousAt_onLine (kg.ne ht)).continuousWithinAt
  obtain ⟨t, ht, e2⟩ := intermediate_value_Icc M.lt.le hc a4
  obtain ⟨b1, b2⟩ := Moebius.comp_step (m := g.inv) (g := k.comp f) (Moebius.comp_step (m := k) ⟨a1, rfl⟩ ⟨a3, rfl⟩) (Moebius.inv_step ⟨kg.ne ht, e2⟩)
  exact h.not_moved hG hL hM (hg.inv.comp (hk.comp hf)) (Moebius.left_mem L) b1 (by rw [b2]; exact ht)

/-- **The chart at `L` of two perpendiculars**, the second one after a deck transformation that brings its first mark to `L`. -/
theorem exists_chart (hG : GoodCover Q 𝓛) (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM' : M' ∈ 𝓛) (hf : Foreign Q M L) (hf' : Foreign Q M' L') {g : Moebius} (hg : IsDeck Q g) (h₁ : g.Fits L') (e₁ : Moebius.seg h₁ = L) (k₁ : g.Fits M') (k₁m : Moebius.seg k₁ ∈ 𝓛)
    (hp : Perp L M x y) (hp' : Perp L' M' x' y') (hi : InjOn Q (geod x y)) (hi' : InjOn Q (geod x' y')) (hdis : Disjoint (Q '' geod x y) (Q '' geod x' y')) :
    PolarChart (Q ∘ (toMark L).onPlane) (Q '' geod x y) (Q '' geod x' y') (markRadius L x) (markRadius L (g.onLine x')) ∧ Perp L (Moebius.seg k₁) (g.onLine x') (g.onLine y') := by
  have hne : ∀ {A B : Seg}, A ∈ 𝓛 → B ∈ 𝓛 → A ≠ B → A.Left B ∨ B.Left A := fun hA hB h => (hG.apart _ hA _ hB).resolve_left h
  have p₁ : Perp L (Moebius.seg k₁) (g.onLine x') (g.onLine y') := by have := Moebius.map_perp h₁ k₁ (hne hL' hM' hf'.ne.symm) hp'; rwa [e₁] at this
  have dx := h₁.ne (Ioo_subset_Icc_self hp'.mem)
  have dy := k₁.ne (Ioo_subset_Icc_self hp'.mem')
  have i₁ := image_geod_moved (Q := Q) hg dx dy
  have hf₁ : Foreign Q (Moebius.seg k₁) L := by have := hf'.moved hG hM' hL' hg hg k₁ h₁; rwa [e₁] at this
  refine ⟨?_, p₁⟩
  have := polarChart_of_marks hG.cover hG.ne hG.keeps hL hM k₁m (hne hL hM hf.ne.symm) (hne hL k₁m hf₁.ne.symm) hf hf₁ hp p₁ hi (injOn_geod_moved hg dx dy hi') (by rw [i₁]; exact hdis) (fun e he => by
    rcases he with rfl | rfl | rfl | rfl
    exacts [hG.ends _ hL _ hp.mem, hG.ends _ hM _ hp.mem', hG.ends _ hL _ p₁.mem, hG.ends _ k₁m _ p₁.mem']) (hG.stab L hL)
  rwa [i₁] at this

/-- **No hole on one side: one class.** -/
theorem sameClass_of_side {D : Set ℂ} (hG : GoodCover Q 𝓛) (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM' : M' ∈ 𝓛) (hf : Foreign Q M L) (hf' : Foreign Q M' L')
    (hallL : ∀ g : Moebius, IsDeck Q g → ∃ h : g.Fits L', Moebius.seg h ∈ 𝓛) (hallM : ∀ g : Moebius, IsDeck Q g → ∃ h : g.Fits M', Moebius.seg h ∈ 𝓛)
    {g₁ g₂ : Moebius} (hg₁ : IsDeck Q g₁) (hg₂ : IsDeck Q g₂) (h₁ : g₁.Fits L') (e₁ : Moebius.seg h₁ = L) (h₂ : g₂.Fits M') (e₂ : Moebius.seg h₂ = M)
    (hp : Perp L M x y) (hp' : Perp L' M' x' y') (hi : InjOn Q (geod x y)) (hi' : InjOn Q (geod x' y')) (hdis : Disjoint (Q '' geod x y) (Q '' geod x' y'))
    (hcomp : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q v ∉ Q '' geod x y ∪ Q '' geod x' y') → (∃ v ∈ F, Q v ∈ D) → ∀ v ∈ F, Q v ∈ D)
    (hinj : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q v ∈ D) → ∀ v ∈ F, ∀ w ∈ F, Q v = Q w → v = w)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hside : ∃ᶠ s in 𝓝[>] (markRadius L x), Q ((toMark L).onPlane (pt s θ)) ∈ D) :
    ∃ f : Moebius, IsDeck Q f ∧ ∃ (h : f.Fits L') (h' : f.Fits M'), Moebius.seg h = L ∧ Moebius.seg h' = M := by
  obtain ⟨k₁, k₁m⟩ := hallM g₁ hg₁
  obtain ⟨k₂, k₂m⟩ := hallL g₂ hg₂
  have hx' := Ioo_subset_Icc_self hp'.mem
  have hy' := Ioo_subset_Icc_self hp'.mem'
  have dx₁ := h₁.ne hx'
  have dy₁ := k₁.ne hy'
  have dx₂ := k₂.ne hx'
  have dy₂ := h₂.ne hy'
  obtain ⟨c₁, p₁⟩ := exists_chart hG hL hM hL' hM' hf hf' hg₁ h₁ e₁ k₁ k₁m hp hp' hi hi' hdis
  obtain ⟨c₂, p₂⟩ := exists_chart hG hM hL hM' hL' (hf.symm hG hM hL) (hf'.symm hG hM' hL') hg₂ h₂ e₂ k₂ k₂m hp.symm hp'.symm (by rw [geod_symm]; exact hi) (by rw [geod_symm]; exact hi') (by rw [geod_symm, geod_symm (s := y')]; exact hdis)
  rw [geod_symm (s := y), geod_symm (s := y')] at c₂
  obtain ⟨a1, a2, a3, a4⟩ := hp.ends
  obtain ⟨b1, b2, b3, b4⟩ := hp.symm.ends
  obtain ⟨u1, u2, u3, u4⟩ := p₁.ends
  obtain ⟨w1, w2, w3, w4⟩ := p₂.ends
  have hμu : ∀ v ∈ upper, (toMark L).onPlane v ∈ upper := fun v hv => Moebius.onPlane_im hv
  have hg₀d : IsDeck Q (g₂.comp g₁.inv) := hg₂.comp hg₁.inv
  -- the maps between the charts
  obtain ⟨l₁, l₂, hl₁, hl₂, heq⟩ := dilations_of_side (D := D) (τ := (toMark M).inv.comp (toMark L)) (τ₀ := (toMark M).inv.comp ((g₂.comp g₁.inv).comp (toMark L))) c₁ c₂
    (fun v hv => by rw [Function.comp_apply, Function.comp_apply, Moebius.onPlane_comp hv, toMark_right (hμu v hv)])
    (fun v hv => by
      have h1 : (g₂.comp g₁.inv).onPlane ((toMark L).onPlane v) ∈ upper := Moebius.onPlane_im (hμu v hv)
      rw [Function.comp_apply, Function.comp_apply, Moebius.onPlane_comp hv, Moebius.onPlane_comp hv, toMark_right h1, hg₀d _ (hμu v hv)])
    (Moebius.comp_step ⟨a1, a2⟩ (Moebius.inv_step ⟨b3, b4⟩)) (Moebius.comp_step ⟨a3, a4⟩ (Moebius.inv_step ⟨b1, b2⟩))
    (Moebius.comp_step (Moebius.comp_step ⟨u1, u2⟩ (Moebius.comp_step (Moebius.inv_step ⟨dx₁, rfl⟩) ⟨dx₂, rfl⟩)) (Moebius.inv_step ⟨w3, w4⟩))
    (Moebius.comp_step (Moebius.comp_step ⟨u3, u4⟩ (Moebius.comp_step (Moebius.inv_step ⟨dy₁, rfl⟩) ⟨dy₂, rfl⟩)) (Moebius.inv_step ⟨w1, w2⟩))
    (chart_free hG.free)
    (fun F hF hFu hFA ⟨v, hv, hvD⟩ w hw => hcomp ((toMark L).onPlane '' F) (hF.image _ ((continuousOn_onPlane _).mono hFu)) (by rintro _ ⟨u, hu, rfl⟩; exact hμu u (hFu hu)) (by rintro _ ⟨u, hu, rfl⟩; exact hFA u hu) ⟨_, ⟨v, hv, rfl⟩, hvD⟩ _ ⟨w, hw, rfl⟩)
    (fun F hF hFu hFD v hv w hw e => by
      have h1 := hinj ((toMark L).onPlane '' F) (hF.image _ ((continuousOn_onPlane _).mono hFu)) (by rintro _ ⟨u, hu, rfl⟩; exact hμu u (hFu hu)) (by rintro _ ⟨u, hu, rfl⟩; exact hFD u hu) _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ e
      have h2 := congrArg (toMark L).inv.onPlane h1
      rwa [Moebius.onPlane_inv (hFu hv), Moebius.onPlane_inv (hFu hw)] at h2) hθ hside
  -- the transformation: `g₁`, then the dilation at `L`; it is also `g₂`, then a dilation at `M`
  obtain ⟨k, hk, hkv, hkl⟩ := exists_deck_of_dil hl₁
  obtain ⟨k', hk', hkv', hkl'⟩ := exists_deck_of_dil hl₂
  have hplane : ∀ z ∈ upper, (k.comp g₁).onPlane z = (k'.comp g₂).onPlane z := by
    intro z hz
    have z1 : g₁.onPlane z ∈ upper := Moebius.onPlane_im hz
    have z2 : g₂.onPlane z ∈ upper := Moebius.onPlane_im hz
    have hvu : (toMark L).inv.onPlane (g₁.onPlane z) ∈ upper := Moebius.onPlane_im z1
    have hlv := mul_mem_upper hl₁.1 hvu
    have h1 := heq _ hvu
    rw [Moebius.onPlane_comp hlv, Moebius.onPlane_comp hvu, Moebius.onPlane_comp hvu, toMark_right z1, Moebius.onPlane_comp z1, Moebius.onPlane_inv hz] at h1
    rw [Moebius.onPlane_comp hz, Moebius.onPlane_comp hz, hkv _ z1, hkv' _ z2, ← h1, toMark_right (hμu _ hlv)]
  have hfd : IsDeck Q (k.comp g₁) := hk.comp hg₁
  obtain ⟨f1, -⟩ := hallL _ hfd
  obtain ⟨f2, -⟩ := hallM _ hfd
  refine ⟨k.comp g₁, hfd, f1, f2, ?_, ?_⟩
  · obtain ⟨q1, q2⟩ := hkl _ p₁.mem
    obtain ⟨r1, r2⟩ := Moebius.comp_step (m := k) ⟨dx₁, rfl⟩ ⟨q1, rfl⟩
    obtain ⟨h, hh⟩ := hG.keeps _ hfd L' hL' L hL x' hx' r1 (by rw [r2]; exact q2)
    exact hh
  · obtain ⟨q1, q2⟩ := hkl' _ p₂.mem
    obtain ⟨r1, r2⟩ := Moebius.comp_step (m := k') ⟨dy₂, rfl⟩ ⟨q1, rfl⟩
    have h2 := Moebius.onLine_eq hplane (f2.ne hy') r1
    obtain ⟨h, hh⟩ := hG.keeps _ hfd M' hM' M hM y' hy' (f2.ne hy') (by rw [h2, r2]; exact q2)
    exact hh

end

end MLC.Waves

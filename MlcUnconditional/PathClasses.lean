import MlcUnconditional.ClassTransfer
import MlcUnconditional.InverseBranches

/-!
# The width of a class of arcs, measured in the half plane

For stage 7 of `docs/plans/bounded_satellites.md`; Lemma "pieces" of `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

A class of arcs is a pair of marks in the half plane. Its width is measured there, on the paths that go from one mark to the other. So nothing changes under coverings: the class of a piece of an arc and the class of its image under an iterate are the same pair of marks.

* `crossing m n`, `crossWidth m n`: the paths from the mark `m` to the mark `n`, and their width.
* `crossWidth_le_of_map`: injective holomorphic maps that keep the marks do not decrease the width; `crossWidth_moebius`: it is invariant under real Möbius maps.
* `exists_inclusion_iso`: the inclusion of a smaller domain as a conformal map onto a component of the preimage.
* **`crossWidth_le_of_subdomain`**: the width of a class in a smaller domain is at most that in the larger one.
* `isDiscCov_of_comp`: if `f ∘ P'` is the covering of `Y`, then `P'` is the covering of the domain over `Y`.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Foundations.Riem MLC.Covering

noncomputable section

/-- The paths from the mark `m` to the mark `n`. -/
def crossing (m n : Moebius) : Set (Set ℂ) := {S | ∃ σ : ℝ → ℂ, ContinuousOn σ (Ioo 0 1) ∧ MapsTo σ (Ioo 0 1) upper ∧ Begins σ m ∧ Begins (rev σ) n ∧ S = σ '' Ioo 0 1}

/-- Their width. -/
def crossWidth (m n : Moebius) : ENNReal := width (crossing m n)

variable {P P' P₁ P₁' P₂ P₂' f : ℂ → ℂ} {Y Y' K K₂ : Set ℂ} {l l' l₂ l₂' : ℝ} {m n m' n' : Moebius}

/-- Injective holomorphic maps that keep the marks do not decrease the width. -/
theorem crossWidth_le_of_map {j : ℂ → ℂ} (hj : DifferentiableOn ℂ j upper) (hi : InjOn j upper) (hju : MapsTo j upper upper) (hm : ∀ σ : ℝ → ℂ, Begins σ m' → Begins (j ∘ σ) m) (hn : ∀ σ : ℝ → ℂ, Begins σ n' → Begins (j ∘ σ) n) : crossWidth m' n' ≤ crossWidth m n := by
  have hsub : ∀ S ∈ crossing m' n', S ⊆ upper := by rintro _ ⟨σ, -, h2, -, -, rfl⟩; exact image_subset_iff.2 h2
  rw [crossWidth, crossWidth, ← width_eq_of_conformal isOpen_upper hj hi hsub]
  refine width_mono ?_
  rintro _ ⟨_, ⟨σ, h1, h2, h3, h4, rfl⟩, rfl⟩
  exact ⟨j ∘ σ, hj.continuousOn.comp h1 h2, hju.comp h2, hm σ h3, hn (rev σ) h4, by rw [image_comp]⟩

/-- A Möbius map takes the collars of `m` to those of `g.comp m`. -/
lemma Begins.moebius {σ : ℝ → ℂ} (h : Begins σ m) (g : Moebius) : Begins (g.onPlane ∘ σ) (g.comp m) := fun θ hθ => by
  filter_upwards [h θ hθ] with t ⟨z, hz, e⟩
  exact ⟨z, hz, by rw [Moebius.onPlane_comp hz.1, e]; rfl⟩

lemma injOn_onPlane (g : Moebius) : InjOn g.onPlane upper := fun z hz w hw e => by
  rw [← Moebius.onPlane_inv (g := g) hz, e, Moebius.onPlane_inv hw]

lemma crossWidth_moebius_le (g : Moebius) : crossWidth m n ≤ crossWidth (g.comp m) (g.comp n) :=
  crossWidth_le_of_map (Branch.onPlane_diff g) (injOn_onPlane g) (fun _ hz => Moebius.onPlane_im hz) (fun _ h => h.moebius g) fun _ h => h.moebius g

/-- Marks that act in the same way have the same collars. -/
lemma Begins.congr {σ : ℝ → ℂ} (h : Begins σ m) (e : ∀ z ∈ upper, m.onPlane z = m'.onPlane z) : Begins σ m' := fun θ hθ => by
  filter_upwards [h θ hθ] with t ⟨z, hz, e'⟩
  exact ⟨z, hz, by rw [← e z hz.1, e']⟩

lemma crossWidth_congr (e : ∀ z ∈ upper, m.onPlane z = m'.onPlane z) (e' : ∀ z ∈ upper, n.onPlane z = n'.onPlane z) : crossWidth m n = crossWidth m' n' := by
  have h : crossing m n = crossing m' n' := by
    ext S; constructor
    · rintro ⟨σ, h1, h2, h3, h4, h5⟩; exact ⟨σ, h1, h2, h3.congr e, h4.congr e', h5⟩
    · rintro ⟨σ, h1, h2, h3, h4, h5⟩; exact ⟨σ, h1, h2, h3.congr fun z hz => (e z hz).symm, h4.congr fun z hz => (e' z hz).symm, h5⟩
  rw [crossWidth, h]; rfl

/-- **The width of a pair of marks is invariant under real Möbius maps.** -/
theorem crossWidth_moebius (g : Moebius) : crossWidth (g.comp m) (g.comp n) = crossWidth m n := by
  refine le_antisymm ((crossWidth_moebius_le g.inv).trans (crossWidth_congr ?_ ?_).le) (crossWidth_moebius_le g) <;>
  · intro z hz
    rw [Moebius.onPlane_comp hz, Moebius.onPlane_comp hz, Moebius.onPlane_inv (Moebius.onPlane_im hz)]

/-- **The inclusion as a conformal map** `j` of the half plane onto a component of the preimage of the smaller domain, with its inverse `i`. -/
theorem exists_inclusion_iso (hP : IsDiscCov P (ball 0 1) Y) (hP' : IsDiscCov P' (ball 0 1) Y') (hY : IsOpen Y) (hY' : IsOpen Y') (hYc' : IsPreconnected Y') (hsub : Y' ⊆ Y) (hesc : Escapes Y Y') {z₀ : ℂ} (hz₀ : z₀ ∈ upper) (hz₀' : (P ∘ uncayley) z₀ ∈ Y') :
    ∃ i j : ℂ → ℂ, Iso (part (P ∘ uncayley) Y' z₀) upper i j ∧ (∀ x ∈ part (P ∘ uncayley) Y' z₀, (P' ∘ uncayley) (i x) = (P ∘ uncayley) x) ∧ ∀ z ∈ upper, (P ∘ uncayley) (j z) = (P' ∘ uncayley) z := by
  obtain ⟨Φ, Ψ, hI⟩ := exists_iso_part hP hY hY' hesc hz₀ hz₀'
  obtain ⟨g, hg, hgP⟩ := exists_aut hP' (isDiscCov_part hP hsub hI) hY' hYc'
  obtain ⟨m, hm⟩ := exists_moebius hg
  -- the Möbius map takes the coordinates of the component to those of the covering
  have hmQ : ∀ z ∈ upper, (P' ∘ uncayley) (m.onPlane z) = (P ∘ uncayley) (Ψ z) := fun z hz => by
    have h1 := hm _ (uncayley_mem hz)
    rw [cayley_uncayley hz] at h1
    rw [Function.comp_apply, ← h1, uncayley_cayley (hg.mapsTo (uncayley_mem hz)), hgP _ (uncayley_mem hz)]
    simp only [Function.comp_apply]; rw [cayley_uncayley hz]
  have hinv : ∀ z ∈ upper, m.onPlane (m.inv.onPlane z) = z := fun z hz => by have := Moebius.onPlane_inv (g := m.inv) (z := z) hz; rwa [Moebius.inv_inv] at this
  have hup : ∀ (g : Moebius), MapsTo g.onPlane upper upper := fun g z hz => Moebius.onPlane_im hz
  refine ⟨m.onPlane ∘ Φ, Ψ ∘ m.inv.onPlane, ⟨hI.openU, hI.openW, (Branch.onPlane_diff m).comp hI.holo hI.maps, hI.holo'.comp (Branch.onPlane_diff _) (hup _), (hup _).comp hI.maps, hI.maps'.comp (hup _), fun z hz => ?_, fun w hw => ?_⟩, fun x hx => ?_, fun z hz => ?_⟩
  · simp only [Function.comp_apply]; rw [Moebius.onPlane_inv (hI.maps hz), hI.left z hz]
  · simp only [Function.comp_apply]; rw [hI.right _ (hup _ hw), hinv w hw]
  · have := hmQ _ (hI.maps hx); rw [hI.left x hx] at this; exact this
  · have := hmQ _ (hup m.inv hz); rw [hinv z hz] at this; exact this.symm

/-- **The width of a class in a smaller domain is at most that in the larger one.** The path `γ` in the smaller domain has lifts to both coverings, from `m'` to `n'` and from `m` to `n`. -/
theorem crossWidth_le_of_subdomain (hP : IsDiscCov P (ball 0 1) Y) (hP' : IsDiscCov P' (ball 0 1) Y') (hY : IsOpen Y) (hY' : IsOpen Y') (hYc : IsPreconnected Y) (hYc' : IsPreconnected Y') (hsub : Y' ⊆ Y) (hesc : Escapes Y Y')
    (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hP₂ : IsDiscCov P₂ (ball 0 1) Y) (hK : RingEnd (P₁ ∘ uncayley) Y K l) (hK₂ : RingEnd (P₂ ∘ uncayley) Y K₂ l₂) (hK' : RingEnd (P₁' ∘ uncayley) Y' K l') (hK₂' : RingEnd (P₂' ∘ uncayley) Y' K₂ l₂')
    {σ' : ℝ → ℂ} (hσ : ContinuousOn σ' (Ioo 0 1)) (hσu : MapsTo σ' (Ioo 0 1) upper) (hm' : Coord P' P₁' m') (hn' : Coord P' P₂' n') (b : Begins σ' m') (e : Begins (rev σ') n') :
    ∃ (σ : ℝ → ℂ) (m n : Moebius), IsLift P (fun t => (P' ∘ uncayley) (σ' t)) σ ∧ Coord P P₁ m ∧ Coord P P₂ n ∧ Begins σ m ∧ Begins (rev σ) n ∧ crossWidth m' n' ≤ crossWidth m n ∧ ∃ j : ℂ → ℂ, (∀ τ : ℝ → ℂ, Begins τ m' → Begins (j ∘ τ) m) ∧ ∀ τ : ℝ → ℂ, Begins τ n' → Begins (j ∘ τ) n := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  -- a point of the larger half plane over the smaller domain
  have hy : (P' ∘ uncayley) (σ' (1 / 2)) ∈ Y' := hP'.halfPlane.2.1 (hσu hhalf)
  obtain ⟨b₀, hb₀, hbe⟩ := hP.surjOn hY hYc ⟨0, mem_ball_self one_pos⟩ (hsub hy)
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have hz₀ : cayley 1 b₀ ∈ upper := hC.mapsTo hb₀
  have hz₀' : (P ∘ uncayley) (cayley 1 b₀) ∈ Y' := by rw [Function.comp_apply, uncayley_cayley hb₀, hbe]; exact hy
  obtain ⟨i, j, hI, -, hj⟩ := exists_inclusion_iso hP hP' hY hY' hYc' hsub hesc hz₀ hz₀'
  have hju : MapsTo j upper upper := fun z hz => (part_subset (hI.maps' hz)).1
  have hs : ∀ q : Moebius, sector q 1 ⊆ upper := fun q => by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
  obtain ⟨m, hm, hm2⟩ := exists_begins_image hP hP₁ hY hYc hK hK' hI.holo'.continuousOn hju hj hm' one_pos (hs m')
  obtain ⟨n, hn, hn2⟩ := exists_begins_image hP hP₂ hY hYc hK₂ hK₂' hI.holo'.continuousOn hju hj hn' one_pos (hs n')
  exact ⟨j ∘ σ', m, n, ⟨hI.holo'.continuousOn.comp hσ hσu, hju.comp hσu, fun t ht => hj _ (hσu ht)⟩, hm, hn, hm2 _ b, hn2 _ e, crossWidth_le_of_map hI.holo' hI.symm.injOn hju hm2 hn2, j, hm2, hn2⟩

/-- **The covering of a domain over `Y`.** If `P' : ball → Y'` followed by a local homeomorphism `f : Y' → Y` is the universal covering of `Y`, then `P'` is the universal covering of `Y'`. -/
theorem isDiscCov_of_comp (hP : IsDiscCov P (ball 0 1) Y) (hf : Differentiable ℂ f) (hd : ∀ y ∈ Y', deriv f y ≠ 0) (hfm : MapsTo f Y' Y) (hP'd : DifferentiableOn ℂ P' (ball 0 1)) (hP'm : MapsTo P' (ball 0 1) Y') (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) : IsDiscCov P' (ball 0 1) Y' := by
  refine ⟨isOpen_ball, hP'd, hP'm, fun z hz h0 => ?_, fun h hh hhm a ha b hb e => ?_⟩
  · refine hP.ne z hz ?_
    have h1 : P =ᶠ[𝓝 z] f ∘ P' := by filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (he w hw).symm
    rw [h1.deriv_eq, deriv_comp z (hf _) (hP'd.differentiableAt (isOpen_ball.mem_nhds hz)), h0, mul_zero]
  · obtain ⟨F, F1, F2, F3, F4⟩ := hP.lift (f ∘ h) (hf.comp_differentiableOn hh) (hfm.comp hhm) a ha b hb (by rw [← he b hb, e]; rfl)
    refine ⟨F, F1, F2, ?_, F4⟩
    -- two lifts through `f` with a common value
    have g1 : DifferentiableOn ℂ (P' ∘ F) (ball 0 1) := hP'd.comp F1 F2
    have h0 : (P' ∘ F) a = h a := by rw [Function.comp_apply, F4, e]
    have hs : HasStrictDerivAt f (deriv f (h a)) (h a) := (hf.analyticAt _).hasStrictDerivAt
    have hinv := hs.eventually_left_inverse (hd _ (hhm ha))
    have c1 : Tendsto (P' ∘ F) (𝓝 a) (𝓝 (h a)) := by rw [← h0]; exact (g1.differentiableAt (isOpen_ball.mem_nhds ha)).continuousAt
    have c2 : Tendsto h (𝓝 a) (𝓝 (h a)) := (hh.differentiableAt (isOpen_ball.mem_nhds ha)).continuousAt
    refine (g1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (hh.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected ha ?_
    filter_upwards [c1.eventually hinv, c2.eventually hinv, isOpen_ball.mem_nhds ha] with z h2 h3 hz
    have h4 : f ((P' ∘ F) z) = f (h z) := by rw [Function.comp_apply, he _ (F2 hz)]; exact F3 z hz
    exact h2.symm.trans ((congrArg _ h4).trans h3)

/-! ### The width of the class of a path -/

/-- A connected domain with its covering by the disc. -/
structure Dom (Y : Set ℂ) (P : ℂ → ℂ) : Prop where
  isOpen : IsOpen Y
  conn : IsPreconnected Y
  cov : IsDiscCov P (ball 0 1) Y

/-- The annular covering at the hole `K`, in the coordinates in which the hole is over `(0, ∞)`. -/
structure RingCov (Y K : Set ℂ) (P₁ : ℂ → ℂ) : Prop where
  cov : IsDiscCov P₁ (ball 0 1) Y
  ring : ∃ l, RingEnd (P₁ ∘ uncayley) Y K l

/-- A path in `Y` from the hole `K` to the hole `K₂`. -/
structure IsPath (Y K K₂ : Set ℂ) (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Ioo 0 1)
  maps : MapsTo γ (Ioo 0 1) Y
  first : Tendsto (fun t => infDist (γ t) K) (𝓝[>] 0) (𝓝 0)
  last : Tendsto (fun t => infDist (rev γ t) K₂) (𝓝[>] 0) (𝓝 0)

/-- A lift of `γ` goes from the mark `m` to the mark `n`. -/
def HasMarks (P P₁ P₂ : ℂ → ℂ) (γ : ℝ → ℂ) (m n : Moebius) : Prop := ∃ σ, IsLift P γ σ ∧ Coord P P₁ m ∧ Coord P P₂ n ∧ Begins σ m ∧ Begins (rev σ) n

variable {γ γ' σ σ' : ℝ → ℂ} {Pt Pt₁ Pt₂ : ℂ → ℂ}

/-- The marks at which one path begins have the same collars. -/
theorem begins_iff (hK : RingCov Y K P₁) (hm : Coord P P₁ m) (hm' : Coord P P₁ m') (b : Begins σ m) (b' : Begins σ m') (τ : ℝ → ℂ) : Begins τ m ↔ Begins τ m' := by
  obtain ⟨l, hK⟩ := hK.ring
  obtain ⟨θ₀, hθ₀, hsep⟩ := hK.sep
  have heq : ∀ θ ∈ Ioc 0 θ₀, sector m θ = sector m' θ := fun θ hθ => by
    refine (sector_eq_or_disjoint hsep hθ.2 hm hm').resolve_right fun hd => ?_
    obtain ⟨t, h1, h2⟩ := ((b θ hθ.1).and (b' θ hθ.1)).exists
    exact disjoint_left.1 hd h1 h2
  have key : ∀ {q q' : Moebius}, (∀ θ ∈ Ioc 0 θ₀, sector q θ = sector q' θ) → Begins τ q → Begins τ q' := fun {q q'} h hq θ hθ => by
    filter_upwards [hq (min θ θ₀) (lt_min hθ hθ₀)] with t ht
    rw [h _ ⟨lt_min hθ hθ₀, min_le_right _ _⟩] at ht
    exact sector_mono q' (min_le_left _ _) ht
  exact ⟨key heq, key fun θ hθ => (heq θ hθ).symm⟩

lemma crossWidth_eq_of_begins (h : ∀ τ, Begins τ m ↔ Begins τ m') (h' : ∀ τ, Begins τ n ↔ Begins τ n') : crossWidth m n = crossWidth m' n' := by
  have e : crossing m n = crossing m' n' := by ext S; simp only [crossing, mem_ofPred_eq, h, h']
  rw [crossWidth, e]; rfl

/-- Two lifts of one path with a common value are equal. -/
theorem IsLift.eqOn (hP : IsDiscCov P (ball 0 1) Y) (h : IsLift P γ σ) (h' : IsLift P γ σ') {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (e : σ t = σ' t) : EqOn σ σ' (Ioo 0 1) := by
  obtain ⟨q1, -, q3, -⟩ := hP.halfPlane
  have hloc : IsLocallyInjective (upper.domRestrict (P ∘ uncayley)) := by
    intro x
    have h1 := ((q1.analyticOnNhd isOpen_upper) x x.2).hasStrictDerivAt
    have h2 := h1.eventually_left_inverse (q3 x x.2)
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 h2
    refine ⟨Subtype.val ⁻¹' V, hVo.preimage continuous_subtype_val, hxV, fun a ha b hb e => Subtype.ext ?_⟩
    have ha' := hV ha
    have hb' := hV hb
    exact ha'.symm.trans ((congrArg _ e).trans hb')
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have h3 := (T2Space.isSeparatedMap (upper.domRestrict (P ∘ uncayley))).eq_of_comp_eq hloc (A := Ioo (0 : ℝ) 1) (g₁ := fun s => ⟨σ s, h.maps s.2⟩) (g₂ := fun s => ⟨σ' s, h'.maps s.2⟩)
  have h4 := h3 ((continuousOn_iff_continuous_domRestrict.1 h.cont).subtype_mk _) ((continuousOn_iff_continuous_domRestrict.1 h'.cont).subtype_mk _) (funext fun s => (h.eq s s.2).trans (h'.eq s s.2).symm) ⟨t, ht⟩ (Subtype.ext e)
  exact fun s hs => congrArg Subtype.val (congrFun h4 ⟨s, hs⟩)

lemma Begins.congr_path (h : Begins σ m) (e : EqOn σ σ' (Ioo 0 1)) : Begins σ' m := fun θ hθ => by
  filter_upwards [h θ hθ, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht ht1
  rw [← e ht1]; exact ht

lemma rev_eqOn (e : EqOn σ σ' (Ioo 0 1)) : EqOn (rev σ) (rev σ') (Ioo 0 1) := fun t ht => e ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **The marks of a path are determined up to a deck transformation.** -/
theorem HasMarks.exists_deck (hP : IsDiscCov P (ball 0 1) Y) (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (h : HasMarks P P₁ P₂ γ m n) (h' : HasMarks P P₁ P₂ γ m' n') : ∃ g : Moebius, (∀ τ, Begins τ (g.comp m) ↔ Begins τ m') ∧ ∀ τ, Begins τ (g.comp n) ↔ Begins τ n' := by
  obtain ⟨σ, l1, hm, hn, b, e⟩ := h
  obtain ⟨σ', l2, hm', hn', b', e'⟩ := h'
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  -- a deck transformation takes one lift to the other
  obtain ⟨g, g1, g2, -⟩ := hP.halfPlane.2.2.2 _ (l1.maps hhalf) _ (l2.maps hhalf) ((l1.eq _ hhalf).trans (l2.eq _ hhalf).symm)
  have l3 : IsLift P γ (g.onPlane ∘ σ) := ⟨(Branch.onPlane_diff g).continuousOn.comp l1.cont l1.maps, fun t ht => Moebius.onPlane_im (l1.maps ht), fun t ht => (g2 _ (l1.maps ht)).trans (l1.eq t ht)⟩
  have h1 : EqOn (g.onPlane ∘ σ) σ' (Ioo 0 1) := l3.eqOn hP l2 hhalf g1
  have hc : ∀ {R : ℂ → ℂ} {q : Moebius}, Coord P R q → Coord P R (g.comp q) := fun {R q} hq z hz => by rw [Moebius.onPlane_comp hz, g2 _ (Moebius.onPlane_im hz)]; exact hq z hz
  exact ⟨g, begins_iff hK (hc hm) hm' ((b.moebius g).congr_path h1) b', begins_iff hK₂ (hc hn) hn' ((e.moebius g).congr_path (rev_eqOn h1)) e'⟩

/-- **The width does not depend on the lift.** -/
theorem HasMarks.width_eq (hP : IsDiscCov P (ball 0 1) Y) (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (h : HasMarks P P₁ P₂ γ m n) (h' : HasMarks P P₁ P₂ γ m' n') : crossWidth m n = crossWidth m' n' := by
  obtain ⟨g, h1, h2⟩ := h.exists_deck hP hK hK₂ h'
  rw [← crossWidth_moebius g]; exact crossWidth_eq_of_begins h1 h2

/-- **Every path between two holes has marks.** -/
theorem exists_hasMarks (hP : Dom Y P) (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (hγ : IsPath Y K K₂ γ) : ∃ m n, HasMarks P P₁ P₂ γ m n := by
  obtain ⟨l, hr⟩ := hK.ring
  obtain ⟨l₂, hr₂⟩ := hK₂.ring
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨b, hb, hbe⟩ := hP.cov.surjOn hP.isOpen hP.conn ⟨0, mem_ball_self one_pos⟩ (hγ.maps hhalf)
  obtain ⟨σ, s1, s2, s3, -⟩ := exists_path_lift hP.cov hP.isOpen hγ.cont hγ.maps hhalf ((bijOn_cayley (ζ₁ := 1) norm_one).mapsTo hb) (by rw [Function.comp_apply, uncayley_cayley hb, hbe])
  have hrev : MapsTo (fun t : ℝ => 1 - t) (Ioo 0 1) (Ioo 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  -- the collar at the beginning of a lift
  have key : ∀ {R : ℂ → ℂ} {L : Set ℂ} {s : ℝ} {τ : ℝ → ℂ}, IsDiscCov R (ball 0 1) Y → RingEnd (R ∘ uncayley) Y L s → ContinuousOn τ (Ioo 0 1) → MapsTo τ (Ioo 0 1) upper → Tendsto (fun t => infDist ((P ∘ uncayley) (τ t)) L) (𝓝[>] 0) (𝓝 0) → ∃ q, Coord P R q ∧ Begins τ q := by
    intro R L s τ hR hL c1 c2 c3
    obtain ⟨q, hq, hlim⟩ := exists_collar hP.cov hR hP.isOpen hP.conn hL c1 c2 c3
    refine ⟨q, hq, fun θ hθ => ?_⟩
    filter_upwards [hlim.eventually (gt_mem_nhds hθ), hI] with t ht ht1
    refine ⟨_, ⟨Moebius.onPlane_im (c2 ht1), ht⟩, ?_⟩
    have := Moebius.onPlane_inv (g := q.inv) (z := τ t) (c2 ht1); rwa [Moebius.inv_inv] at this
  obtain ⟨m, hm, hb1⟩ := key hK.cov hr s1 s2 (hγ.first.congr' (by filter_upwards [hI] with t ht; rw [s3 t ht]))
  obtain ⟨n, hn, hb2⟩ := key hK₂.cov hr₂ (τ := rev σ) (s1.comp (by fun_prop) hrev) (s2.comp hrev) (hγ.last.congr' (by filter_upwards [hI] with t ht; rw [rev, rev, s3 _ (hrev ht)]))
  exact ⟨m, n, σ, ⟨s1, s2, s3⟩, hm, hn, hb1, hb2⟩

/-- **The width of the class of `γ`** among the paths from `K` to `K₂` in `Y`. -/
def pathWidth (Y K K₂ : Set ℂ) (γ : ℝ → ℂ) : ENNReal := ⨆ (P) (P₁) (P₂) (m) (n) (_ : Dom Y P ∧ RingCov Y K P₁ ∧ RingCov Y K₂ P₂ ∧ HasMarks P P₁ P₂ γ m n), crossWidth m n

/-- The marks in the larger domain for a path in the smaller one. -/
theorem HasMarks.exists_subdomain (hP : Dom Y P) (hP' : Dom Y' P') (hsub : Y' ⊆ Y) (hesc : Escapes Y Y') (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (hK' : RingCov Y' K P₁') (hK₂' : RingCov Y' K₂ P₂') (h : HasMarks P' P₁' P₂' γ m' n') : ∃ m n, HasMarks P P₁ P₂ γ m n ∧ crossWidth m' n' ≤ crossWidth m n ∧ ∃ j : ℂ → ℂ, (∀ τ : ℝ → ℂ, Begins τ m' → Begins (j ∘ τ) m) ∧ ∀ τ : ℝ → ℂ, Begins τ n' → Begins (j ∘ τ) n := by
  obtain ⟨l, r1⟩ := hK.ring
  obtain ⟨l₂, r2⟩ := hK₂.ring
  obtain ⟨l', r1'⟩ := hK'.ring
  obtain ⟨l₂', r2'⟩ := hK₂'.ring
  obtain ⟨σ', l1, hm', hn', b, e⟩ := h
  obtain ⟨σ, m, n, l2, hm, hn, b', e', hw⟩ := crossWidth_le_of_subdomain hP.cov hP'.cov hP.isOpen hP'.isOpen hP.conn hP'.conn hsub hesc hK.cov hK₂.cov r1 r2 r1' r2' l1.cont l1.maps hm' hn' b e
  exact ⟨m, n, ⟨σ, ⟨l2.cont, l2.maps, fun t ht => (l2.eq t ht).trans (l1.eq t ht)⟩, hm, hn, b', e'⟩, hw⟩

lemma escapes_self : Escapes Y Y := fun _ hw => absurd hw.1 hw.2

/-- **It may be computed with any coverings and marks.** -/
theorem HasMarks.pathWidth_eq (hP : Dom Y P) (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (h : HasMarks P P₁ P₂ γ m n) : pathWidth Y K K₂ γ = crossWidth m n := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun R => iSup_le fun R₁ => iSup_le fun R₂ => iSup_le fun m' => iSup_le fun n' => iSup_le fun ⟨h1, h2, h3, h4⟩ => ?_
    obtain ⟨m₂, n₂, h5, h6, -⟩ := h4.exists_subdomain hP h1 Subset.rfl escapes_self hK hK₂ h2 h3
    exact h6.trans (h5.width_eq hP.cov hK hK₂ h).le
  · exact le_iSup_of_le P (le_iSup_of_le P₁ (le_iSup_of_le P₂ (le_iSup_of_le m (le_iSup_of_le n (le_iSup_of_le ⟨hP, hK, hK₂, h⟩ le_rfl)))))

/-- **The width of a class decreases when the domain shrinks.** -/
theorem pathWidth_le_of_subdomain (hP : Dom Y P) (hsub : Y' ⊆ Y) (hesc : Escapes Y Y') (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) : pathWidth Y' K K₂ γ ≤ pathWidth Y K K₂ γ := by
  refine iSup_le fun R => iSup_le fun R₁ => iSup_le fun R₂ => iSup_le fun m' => iSup_le fun n' => iSup_le fun ⟨h1, h2, h3, h4⟩ => ?_
  obtain ⟨m, n, h5, h6, -⟩ := h4.exists_subdomain hP h1 hsub hesc hK hK₂ h2 h3
  rwa [h5.pathWidth_eq hP hK hK₂]

/-- Paths of one class have the same width. -/
theorem SameLifts.pathWidth_eq (hP : Dom Y P) (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (h : SameLifts P P₁ P₂ γ γ') : pathWidth Y K K₂ γ = pathWidth Y K K₂ γ' := by
  obtain ⟨σ₁, σ₂, m, n, l1, l2, hm, hn, b1, b2, e1, e2⟩ := h
  rw [HasMarks.pathWidth_eq hP hK hK₂ ⟨σ₁, l1, hm, hn, b1, e1⟩, HasMarks.pathWidth_eq hP hK hK₂ ⟨σ₂, l2, hm, hn, b2, e2⟩]

/-- **The marks of the image of a path.** `P'` is the covering of `Y'` with `f ∘ P' = P`; `f` maps the holes `I`, `I₂` into `K`, `K₂`. What begins at a mark of `Y'` begins at the mark of `Y`. -/
theorem HasMarks.image (hP : Dom Y P) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) {I I₂ : Set ℂ} (hI : IsCompact I) (hI₂ : IsCompact I₂) (hIn : I.Nonempty) (hIn₂ : I₂.Nonempty) (hfI : MapsTo f I K) (hfI₂ : MapsTo f I₂ K₂)
    (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (hK' : RingCov Y' I P₁') (hK₂' : RingCov Y' I₂ P₂') (h : HasMarks P' P₁' P₂' γ m' n') :
    ∃ m n, HasMarks P P₁ P₂ (f ∘ γ) m n ∧ (∀ τ : ℝ → ℂ, Begins τ m' → Begins τ m) ∧ ∀ τ : ℝ → ℂ, Begins τ n' → Begins τ n := by
  obtain ⟨σ, l1, hm', hn', b, e⟩ := h
  -- points close to `I` are mapped close to `K`
  have hnear : ∀ {J L : Set ℂ} {R : ℂ → ℂ} {q : Moebius}, IsCompact J → J.Nonempty → MapsTo f J L → RingCov Y' J R → Coord P' R q → ∀ ε > 0, ∃ θ > 0, ∀ z ∈ sector q θ, z ∈ upper → infDist ((P ∘ uncayley) (id z)) L < ε := by
    intro J L R q hJ hJn hfJ hR hq ε hε
    obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ y, infDist y J < δ → infDist (f y) L < ε := by
      have hU : IsOpen {y | infDist (f y) L < ε} := isOpen_lt ((continuous_infDist_pt L).comp hf) continuous_const
      obtain ⟨δ, hδ, h2⟩ := hJ.exists_thickening_subset_open hU fun y hy => by show infDist (f y) L < ε; rw [infDist_zero_of_mem (hfJ hy)]; exact hε
      exact ⟨δ, hδ, fun y hy => h2 ((mem_thickening_iff_infDist_lt hJn).2 hy)⟩
    obtain ⟨s, hs⟩ := hR.ring
    obtain ⟨θ, hθ, h3⟩ := exists_low_near hs hδ
    refine ⟨θ, hθ, ?_⟩
    rintro _ ⟨w, ⟨hw, hwa⟩, rfl⟩ hz
    have h4 := h3 w hw hwa
    rw [← hq w hw] at h4
    have h5 := h1 _ h4
    rwa [Function.comp_apply, he _ (uncayley_mem hz)] at h5
  have hs : ∀ q : Moebius, sector q 1 ⊆ upper := fun q => by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
  obtain ⟨l, r1⟩ := hK.ring
  obtain ⟨l₂, r2⟩ := hK₂.ring
  obtain ⟨m, hm, hm2⟩ := exists_begins_of_near hP.cov hK.cov hP.isOpen hP.conn r1 (k := id) continuousOn_id (mapsTo_id _) one_pos (hs m') (hnear hI hIn hfI hK' hm')
  obtain ⟨n, hn, hn2⟩ := exists_begins_of_near hP.cov hK₂.cov hP.isOpen hP.conn r2 (k := id) continuousOn_id (mapsTo_id _) one_pos (hs n') (hnear hI₂ hIn₂ hfI₂ hK₂' hn')
  exact ⟨m, n, ⟨σ, ⟨l1.cont, l1.maps, fun t ht => by
    show _ = f (γ t)
    rw [← l1.eq t ht]; exact (he _ (uncayley_mem (l1.maps ht))).symm⟩, hm, hn, hm2 _ b, hn2 _ e⟩, hm2, hn2⟩

/-- **Pieces.** Let `P'` be the covering of `Y'` with `f ∘ P' = P`. A path in `Y'` between holes that `f` maps into the holes `K`, `K₂` of `Y` is in a class of at most the width of the class of its image. -/
theorem pathWidth_le_of_cover (hP : Dom Y P) (hP' : Dom Y' P') (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) {I I₂ : Set ℂ} (hI : IsCompact I) (hI₂ : IsCompact I₂) (hIn : I.Nonempty) (hIn₂ : I₂.Nonempty) (hfI : MapsTo f I K) (hfI₂ : MapsTo f I₂ K₂)
    (hK : RingCov Y K P₁) (hK₂ : RingCov Y K₂ P₂) (hK' : RingCov Y' I P₁') (hK₂' : RingCov Y' I₂ P₂') (hγ : IsPath Y' I I₂ γ) : pathWidth Y' I I₂ γ ≤ pathWidth Y K K₂ (f ∘ γ) := by
  obtain ⟨m', n', h⟩ := exists_hasMarks hP' hK' hK₂' hγ
  rw [h.pathWidth_eq hP' hK' hK₂']
  obtain ⟨m, n, h6, hm2, hn2⟩ := h.image hP hf he hI hI₂ hIn hIn₂ hfI hfI₂ hK hK₂ hK' hK₂'
  rw [h6.pathWidth_eq hP hK hK₂]
  exact crossWidth_le_of_map differentiableOn_id (injOn_id _) (mapsTo_id _) hm2 hn2

/-! ### Trivial paths -/

/-- A path from a hole to itself is trivial if it begins and ends at one mark. -/
def Trivial (Y A : Set ℂ) (γ : ℝ → ℂ) : Prop := ∃ (P P₁ : ℂ → ℂ) (m n : Moebius), Dom Y P ∧ RingCov Y A P₁ ∧ HasMarks P P₁ P₁ γ m n ∧ ∀ τ, Begins τ m ↔ Begins τ n

/-- A path that is trivial in the smaller domain has one mark in the larger one. -/
theorem Trivial.marks (h : Trivial Y' K γ) (hP : Dom Y P) (hsub : Y' ⊆ Y) (hesc : Escapes Y Y') (hK : RingCov Y K P₁) (hγ : HasMarks P P₁ P₁ γ m n) (τ : ℝ → ℂ) : Begins τ m ↔ Begins τ n := by
  obtain ⟨R, R₁, m', n', h1, h2, h3, h4⟩ := h
  obtain ⟨m₂, n₂, h5, -, j, hj1, hj2⟩ := h3.exists_subdomain hP h1 hsub hesc hK hK h2 h2
  obtain ⟨σ', -, -, -, b, -⟩ := h3
  obtain ⟨g, g1, g2⟩ := h5.exists_deck hP.cov hK hK hγ
  obtain ⟨σ, -, hm, hn, -⟩ := hγ
  have b1 := (g1 _).1 ((hj1 _ b).moebius g)
  have b2 := (g2 _).1 ((hj2 _ ((h4 _).1 b)).moebius g)
  exact begins_iff hK hm hn b1 b2 τ

/-- **Triviality may be checked with any coverings and marks.** -/
theorem trivial_iff (hP : Dom Y P) (hK : RingCov Y K P₁) (hγ : HasMarks P P₁ P₁ γ m n) : Trivial Y K γ ↔ ∀ τ, Begins τ m ↔ Begins τ n :=
  ⟨fun h => h.marks hP Subset.rfl escapes_self hK hγ, fun h => ⟨P, P₁, m, n, hP, hK, hγ, h⟩⟩

/-- **A trivial path of a smaller domain is trivial in the larger one.** -/
theorem Trivial.of_subdomain (h : Trivial Y' K γ) (hP : Dom Y P) (hsub : Y' ⊆ Y) (hesc : Escapes Y Y') (hK : RingCov Y K P₁) (hγ : IsPath Y K K γ) : Trivial Y K γ := by
  obtain ⟨m, n, h1⟩ := exists_hasMarks hP hK hK hγ
  exact (trivial_iff hP hK h1).2 (h.marks hP hsub hesc hK h1)

/-- **The image of a trivial path is trivial.** -/
theorem Trivial.image (hP : Dom Y P) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) {I : Set ℂ} (hP' : Dom Y' P') (hI : IsCompact I) (hIn : I.Nonempty) (hfI : MapsTo f I K) (hK : RingCov Y K P₁) (hK' : RingCov Y' I P₁') (hγ : IsPath Y' I I γ) (h : Trivial Y' I γ) : Trivial Y K (f ∘ γ) := by
  obtain ⟨m', n', h1⟩ := exists_hasMarks hP' hK' hK' hγ
  have h2 := (trivial_iff hP' hK' h1).1 h
  obtain ⟨m, n, h3, hm, hn⟩ := h1.image hP hf he hI hI hIn hIn hfI hfI hK hK hK' hK'
  obtain ⟨σ, -, -, -, b1, -⟩ := h1
  have h4 := h3
  obtain ⟨-, -, c1, c2, -⟩ := h4
  exact (trivial_iff hP hK h3).2 fun τ => begins_iff hK c1 c2 (hm _ b1) (hn _ ((h2 σ).1 b1)) τ

/-- Paths of one class are trivial together. -/
theorem SameLifts.trivial_iff (hP : Dom Y P) (hK : RingCov Y K P₁) (h : SameLifts P P₁ P₁ γ γ') : Trivial Y K γ ↔ Trivial Y K γ' := by
  obtain ⟨σ₁, σ₂, m, n, l1, l2, hm, hn, b1, b2, e1, e2⟩ := h
  rw [MLC.Waves.trivial_iff hP hK ⟨σ₁, l1, hm, hn, b1, e1⟩, MLC.Waves.trivial_iff hP hK ⟨σ₂, l2, hm, hn, b2, e2⟩]

end

end MLC.Waves

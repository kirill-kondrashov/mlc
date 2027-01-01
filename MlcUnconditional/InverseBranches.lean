import MlcUnconditional.HoleMarks
import MlcUnconditional.Levels
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

/-!
# Inverse branches of a covering, as maps of the half plane

For stages 5 to 7 of `docs/plans/bounded_satellites.md`: the alignment. No code of Kurik, no result of Jaswal.

Let `Q` be the covering of a bounded plane domain `Y` by the half plane, and `f` a polynomial-like map, a covering over `Y`, with `f⁻¹ Y ⊆ Y`. For instance `Y` is a disc without a cycle of small Julia sets, and `f` an iterate. An inverse branch of `f` is many-valued in `Y`, but in the half plane it is a holomorphic map `g` of the half plane into itself with `f (Q (g z)) = Q z`.

* `Branch f Q g`; **`exists_branch`**: there is one through every pair of points `z₀`, `w₀` with `f (Q w₀) = Q z₀`; `Branch.eqOn`: only one.
* `Branch.comp`, `Branch.deck_left`, `Branch.deck_right`, `Branch.exists_deck`: branches of `f` and of `f'` compose to one of `f' ∘ f`; two branches of `f` with a common value in `Y` differ by a deck transformation.
* `Branch.disjoint_image`: arcs over disjoint arcs are moved to arcs over disjoint arcs. This is the second step of the alignment.
* `Branch.tendsto_infDist`: points that tend to a hole `K` are moved to points that tend to `f⁻¹ K`.
* `below_hyps`, **`exists_branch_below`**: all this holds for the iterates of `z² + c`, for `Y = {G_c < 1} ∖ C` with a closed forward invariant `C` that contains the critical value, such as the cycle of a level.
* `Branch.dist_le`: a branch does not increase the hyperbolic distance (Schwarz and Pick). This is the tool for the third step.
-/

open Set Metric Filter Topology Complex MLC.Quadratic MLC.Foundations

namespace MLC.Waves

noncomputable section

/-- An inverse branch of `f` in the half plane. -/
structure Branch (f Q g : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ g upper
  maps : MapsTo g upper upper
  eq : ∀ z ∈ upper, f (Q (g z)) = Q z

variable {f f' Q g g' P : ℂ → ℂ} {Y : Set ℂ}

lemma differentiableOn_uncayley : DifferentiableOn ℂ uncayley upper := fun z hz => by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * I * w + 1) / (2 * I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
  exact h1.differentiableWithinAt

/-- A continuous map `τ` with `f ∘ τ` holomorphic is holomorphic where `f` is not critical. -/
lemma differentiableAt_of_comp_eventually {τ F : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f (τ x)) (hτ : ContinuousAt τ x) (hF : DifferentiableAt ℂ F x) (he : ∀ᶠ y in 𝓝 x, f (τ y) = F y) (h0 : deriv f (τ x) ≠ 0) : DifferentiableAt ℂ τ x := by
  have hs : HasStrictDerivAt f (deriv f (τ x)) (τ x) := hf.hasStrictDerivAt
  set e := hs.localInverse f (deriv f (τ x)) (τ x) h0 with hedef
  have he1 : ∀ᶠ y in 𝓝 (τ x), e (f y) = y := (hs.hasStrictFDerivAt_equiv h0).eventually_left_inverse
  have he2 : HasDerivAt e (deriv f (τ x))⁻¹ (F x) := by rw [← he.self_of_nhds]; exact (hs.to_localInverse h0).hasDerivAt
  refine ((he2.differentiableAt).comp x hF).congr_of_eventuallyEq ?_
  filter_upwards [hτ.eventually he1, he] with y hy hy'
  rw [Function.comp_apply, ← hy', hy]

/-- **Inverse branches exist.** -/
theorem exists_branch (hP : IsDiscCov P (ball 0 1) Y) (hf : Differentiable ℂ f) (hd : ∀ y, f y ∈ Y → deriv f y ≠ 0) (hcov : IsCoveringMapOn f Y) (hsub : f ⁻¹' Y ⊆ Y) {z₀ w₀ : ℂ} (hz₀ : z₀ ∈ upper) (hw₀ : w₀ ∈ upper) (h : f ((P ∘ uncayley) w₀) = (P ∘ uncayley) z₀) :
    ∃ g, Branch f (P ∘ uncayley) g ∧ g z₀ = w₀ := by
  classical
  have hzb := uncayley_mem hz₀
  have hwb := uncayley_mem hw₀
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  -- the lift of the covering through `f`
  have hc : IsCoveringMap (Y.restrictPreimage f) := hcov.isCoveringMap_restrictPreimage
  have hconv : Convex ℝ (ball (0 : ℂ) 1) := convex_ball 0 1
  have : ContractibleSpace (ball (0 : ℂ) 1) := hconv.contractibleSpace ⟨_, hzb⟩
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  set p : C(ball (0 : ℂ) 1, Y) := ⟨fun z => ⟨P z, hP.maps z.2⟩, (continuousOn_iff_continuous_domRestrict.1 hP.holo.continuousOn).subtype_mk _⟩ with hp
  have hwY : (P ∘ uncayley) w₀ ∈ f ⁻¹' Y := by rw [mem_preimage, h]; exact hP.maps hzb
  obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := hc.existsUnique_continuousMap_lifts p ⟨_, hzb⟩ ⟨_, hwY⟩ (Subtype.ext h)
  have hF : ∀ z : ball (0 : ℂ) 1, f (F z) = P z := fun z => congrArg Subtype.val (congrFun hF2 z)
  set τ : ℂ → ℂ := fun z => if h : z ∈ ball (0 : ℂ) 1 then F ⟨z, h⟩ else 0 with hτ
  have hτv : ∀ z (h : z ∈ ball (0 : ℂ) 1), τ z = F ⟨z, h⟩ := fun z h => by simp only [hτ, h, dite_true]
  have hτc : ContinuousOn τ (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (ball (0 : ℂ) 1).domRestrict τ = fun z => (F z : ℂ) := funext fun z => hτv z z.2
    rw [e]; exact continuous_subtype_val.comp F.continuous
  have hτf : ∀ z ∈ ball (0 : ℂ) 1, f (τ z) = P z := fun z hz => by rw [hτv z hz]; exact hF ⟨z, hz⟩
  have hτd : DifferentiableOn ℂ τ (ball 0 1) := fun z hz => by
    refine (differentiableAt_of_comp_eventually (F := P) (hf.analyticAt _) (hτc.continuousAt (isOpen_ball.mem_nhds hz)) (hP.holo.differentiableAt (isOpen_ball.mem_nhds hz)) ?_ (hd _ ?_)).differentiableWithinAt
    · filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hτf y hy
    · rw [hτf z hz]; exact hP.maps hz
  have hτY : MapsTo τ (ball 0 1) Y := fun z hz => hsub (by rw [mem_preimage, hτf z hz]; exact hP.maps hz)
  have hτ0 : τ (uncayley z₀) = P (uncayley w₀) := by rw [hτv _ hzb, hF1]; rfl
  -- and through the covering
  obtain ⟨G, hG, hGm, hGP, hG0⟩ := hP.lift τ hτd hτY _ hzb _ hwb hτ0.symm
  refine ⟨cayley 1 ∘ G ∘ uncayley, ⟨?_, fun z hz => hC.mapsTo (hGm (uncayley_mem hz)), fun z hz => ?_⟩, ?_⟩
  · exact (differentiableOn_cayley norm_one).comp (hG.comp differentiableOn_uncayley fun z hz => uncayley_mem hz) fun z hz => hGm (uncayley_mem hz)
  · simp only [Function.comp_apply]
    rw [uncayley_cayley (hGm (uncayley_mem hz)), hGP _ (uncayley_mem hz), hτf _ (uncayley_mem hz)]
  · simp only [Function.comp_apply]; rw [hG0, cayley_uncayley hw₀]

namespace Branch

/-- **Branches are unique.** -/
theorem eqOn (hP : IsDiscCov P (ball 0 1) Y) (hf : Differentiable ℂ f) (hd : ∀ y, f y ∈ Y → deriv f y ≠ 0) (h : Branch f (P ∘ uncayley) g) (h' : Branch f (P ∘ uncayley) g') {a : ℂ} (ha : a ∈ upper) (e : g a = g' a) : EqOn g g' upper := by
  obtain ⟨q1, q2, q3, -⟩ := hP.halfPlane
  -- the composition has a local inverse
  have hda : ∀ z ∈ upper, HasStrictDerivAt (f ∘ (P ∘ uncayley)) (deriv f ((P ∘ uncayley) (g z)) * deriv (P ∘ uncayley) (g z)) (g z) := fun z hz =>
    (hf.analyticAt _).hasStrictDerivAt.comp (g z) ((q1.analyticOnNhd isOpen_upper) _ (h.maps hz)).hasStrictDerivAt
  have hne : ∀ z ∈ upper, deriv f ((P ∘ uncayley) (g z)) * deriv (P ∘ uncayley) (g z) ≠ 0 := fun z hz => mul_ne_zero (hd _ (by rw [h.eq z hz]; exact q2 hz)) (q3 _ (h.maps hz))
  have h1 := (hda a ha).eventually_left_inverse (hne a ha)
  have hgc : Tendsto g (𝓝 a) (𝓝 (g a)) := (h.holo.differentiableAt (isOpen_upper.mem_nhds ha)).continuousAt
  have hgc' : Tendsto g' (𝓝 a) (𝓝 (g a)) := by rw [e]; exact (h'.holo.differentiableAt (isOpen_upper.mem_nhds ha)).continuousAt
  have hpre : IsPreconnected upper := (convex_halfSpace_im_gt 0).isPreconnected
  refine (h.holo.analyticOnNhd isOpen_upper).eqOn_of_preconnected_of_eventuallyEq (h'.holo.analyticOnNhd isOpen_upper) hpre ha ?_
  filter_upwards [hgc.eventually h1, hgc'.eventually h1, isOpen_upper.mem_nhds ha] with z h2 h3 hz
  exact h2.symm.trans ((congrArg _ ((h.eq z hz).trans (h'.eq z hz).symm)).trans h3)

/-- **Composition.** -/
lemma comp (h : Branch f Q g) (h' : Branch f' Q g') : Branch (f' ∘ f) Q (g ∘ g') :=
  ⟨h.holo.comp h'.holo h'.maps, h.maps.comp h'.maps, fun z hz => by simp only [Function.comp_apply]; rw [h.eq _ (h'.maps hz), h'.eq z hz]⟩

/-- The iterates of a branch are branches of the iterates. -/
lemma iterate (h : Branch f Q g) (n : ℕ) : Branch f^[n] Q g^[n] := by
  induction n with
  | zero => exact ⟨differentiableOn_id, fun _ hz => hz, fun _ _ => rfl⟩
  | succ n ih =>
    have := h.comp ih
    rwa [← Function.iterate_succ, ← Function.iterate_succ'] at this

lemma onPlane_diff (m : Moebius) : DifferentiableOn ℂ m.onPlane upper := fun z hz => by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (m.p * z + m.q) / (m.r * z + m.s)) z := by fun_prop (disch := exact Moebius.den_ne hz)
  exact h1.differentiableWithinAt

/-- A deck transformation after a branch. -/
lemma deck_left (h : Branch f Q g) {m : Moebius} (hm : IsDeck Q m) : Branch f Q (m.onPlane ∘ g) :=
  ⟨(onPlane_diff m).comp h.holo h.maps, fun _ hz => Moebius.onPlane_im (h.maps hz), fun z hz => by rw [Function.comp_apply, hm _ (h.maps hz), h.eq z hz]⟩

/-- A deck transformation before a branch. -/
lemma deck_right (h : Branch f Q g) {m : Moebius} (hm : IsDeck Q m) : Branch f Q (g ∘ m.onPlane) :=
  ⟨h.holo.comp (onPlane_diff m) fun _ hz => Moebius.onPlane_im hz, fun _ hz => h.maps (Moebius.onPlane_im hz), fun z hz => by rw [Function.comp_apply, h.eq _ (Moebius.onPlane_im hz), hm z hz]⟩

/-- **Two branches with a common value in the surface** differ by a deck transformation. -/
theorem exists_deck (hP : IsDiscCov P (ball 0 1) Y) (hf : Differentiable ℂ f) (hd : ∀ y, f y ∈ Y → deriv f y ≠ 0) (h : Branch f (P ∘ uncayley) g) (h' : Branch f (P ∘ uncayley) g') {a : ℂ} (ha : a ∈ upper) (e : (P ∘ uncayley) (g a) = (P ∘ uncayley) (g' a)) :
    ∃ m : Moebius, IsDeck (P ∘ uncayley) m ∧ EqOn g' (m.onPlane ∘ g) upper := by
  obtain ⟨m, m1, m2, -⟩ := hP.halfPlane.2.2.2 _ (h.maps ha) _ (h'.maps ha) e
  exact ⟨m, m2, h'.eqOn hP hf hd (h.deck_left m2) ha m1.symm⟩

/-- **Lifts of disjoint arcs are disjoint**, whatever branches are used. -/
theorem disjoint_image (h : Branch f Q g) (h' : Branch f Q g') {S S' : Set ℂ} (hS : S ⊆ upper) (hS' : S' ⊆ upper) (hd : Disjoint (Q '' S) (Q '' S')) : Disjoint (Q '' (g '' S)) (Q '' (g' '' S')) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, e⟩
  refine disjoint_left.1 hd ⟨z, hz, rfl⟩ ⟨w, hw, ?_⟩
  rw [← h.eq z (hS hz), ← e, h'.eq w (hS' hw)]

/-- A branch is injective on arcs that are embedded in the surface. -/
theorem injOn_image (h : Branch f Q g) {S : Set ℂ} (hS : S ⊆ upper) (hi : InjOn Q S) : InjOn Q (g '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
  have h1 : Q z = Q w := by rw [← h.eq z (hS hz), ← h.eq w (hS hw)]; exact congrArg f e
  rw [hi hz hw h1]

/-- **Towards a hole.** If the points `u` tend to the hole `K` in the surface, their images tend to `f⁻¹ K`. -/
theorem tendsto_infDist {α : Type*} {l : Filter α} [l.IsCountablyGenerated] (h : Branch f Q g) (hf : Continuous f) (hYb : Bornology.IsBounded Y) (hQ : MapsTo Q upper Y) {K : Set ℂ} (hK : IsClosed K) (hKn : K.Nonempty) {u : α → ℂ} (hu : ∀ a, u a ∈ upper)
    (hlim : Tendsto (fun a => infDist (Q (u a)) K) l (𝓝 0)) : Tendsto (fun a => infDist (Q (g (u a))) (f ⁻¹' K)) l (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun x hx => ?_
  -- a subsequence converges in the plane
  obtain ⟨y, -, φ, hφ, hy⟩ := tendsto_subseq_of_bounded hYb (x := fun n => Q (g (u (x n)))) fun n => hQ (h.maps (hu _))
  have h1 : Tendsto (fun n => Q (u (x (φ n)))) atTop (𝓝 (f y)) := ((hf.tendsto y).comp hy).congr fun n => h.eq _ (hu _)
  have h2 : Tendsto (fun n => infDist (Q (u (x (φ n)))) K) atTop (𝓝 (infDist (f y) K)) := ((continuous_infDist_pt K).tendsto _).comp h1
  have h3 : infDist (f y) K = 0 := tendsto_nhds_unique h2 (hlim.comp (hx.comp hφ.tendsto_atTop))
  have h4 : y ∈ f ⁻¹' K := (hK.mem_iff_infDist_zero hKn).2 h3
  refine ⟨φ, ?_⟩
  have h5 := ((continuous_infDist_pt (f ⁻¹' K)).tendsto y).comp hy
  rwa [infDist_zero_of_mem h4] at h5

/-- **Schwarz and Pick**: a branch does not increase the hyperbolic distance. -/
theorem dist_le (h : Branch f Q g) {z w : ℂ} (hz : z ∈ upper) (hw : w ∈ upper) :
    TauCeti.hyperbolicDist (uncayley (g z)) (uncayley (g w)) ≤ TauCeti.hyperbolicDist (uncayley z) (uncayley w) := by
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have h1 : DifferentiableOn ℂ (uncayley ∘ g ∘ cayley 1) (ball 0 1) := differentiableOn_uncayley.comp (h.holo.comp (differentiableOn_cayley norm_one) hC.mapsTo) (h.maps.comp hC.mapsTo)
  have h2 : MapsTo (uncayley ∘ g ∘ cayley 1) (ball 0 1) (ball 0 1) := fun z hz => uncayley_mem (h.maps (hC.mapsTo hz))
  have h3 := TauCeti.hyperbolicDist_map_le h1 h2 (uncayley_mem hz) (uncayley_mem hw)
  simp only [Function.comp_apply] at h3
  rwa [cayley_uncayley hz, cayley_uncayley hw] at h3

end Branch

/-! ### The domain of a level -/

/-- The disc `{G_c < 1}` without a set `C`. -/
def below (c : ℂ) (C : Set ℂ) : Set ℂ := {z | green_function c z < 1} \ C

variable {c : ℂ} {C : Set ℂ}

lemma isOpen_below (hC : IsClosed C) : IsOpen (below c C) := (isOpen_lt (continuous_green_function c) continuous_const).sdiff hC

lemma isBounded_below : Bornology.IsBounded (below c C) := isBounded_iff_forall_norm_le.mpr ⟨_, fun _ hz => norm_le_of_green_le c (le_of_lt hz.1)⟩

lemma iterate_mem (hC : fc c '' C ⊆ C) {z : ℂ} (hz : z ∈ C) (n : ℕ) : (fc c)^[n] z ∈ C := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact hC ⟨_, ih, rfl⟩

/-- **The iterates of a quadratic polynomial satisfy the hypotheses of `exists_branch`**, if `C` is closed, forward invariant and contains the critical value. -/
theorem below_hyps (hC : IsClosed C) (hinv : fc c '' C ⊆ C) (hcv : fc c 0 ∈ C) (N : ℕ) :
    Differentiable ℂ (fc c)^[N] ∧ (∀ y, (fc c)^[N] y ∈ below c C → deriv (fc c)^[N] y ≠ 0) ∧ IsCoveringMapOn (fc c)^[N] (below c C) ∧ (fc c)^[N] ⁻¹' below c C ⊆ below c C := by
  have horb : ∀ j, 1 ≤ j → (fc c)^[j] 0 ∈ C := fun j hj => by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]; exact iterate_mem hinv hcv k
  refine ⟨(differentiable_fc c).iterate N, fun y hy h0 => ?_, MLC.Quadratic.isCoveringMapOn_iterate c N (isOpen_below hC) fun j hj _ h => h.2 (horb j hj), fun z hz => ⟨?_, fun h => hz.2 (iterate_mem hinv h N)⟩⟩
  · obtain ⟨j, hj, h1⟩ := (Research.WDY.deriv_iterate_fc_eq_zero_iff c N y).1 h0
    have h2 : (fc c)^[N] y = (fc c)^[N - j] 0 := by rw [← h1, ← Function.iterate_add_apply]; congr 2; omega
    exact hy.2 (h2 ▸ horb (N - j) (by omega))
  · have h1 : green_function c ((fc c)^[N] z) < 1 := hz.1
    rw [green_iterate] at h1
    have h2 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    show green_function c z < 1
    nlinarith [green_function_nonneg c z]

/-- **Inverse branches for the levels.** -/
theorem exists_branch_below (hC : IsClosed C) (hinv : fc c '' C ⊆ C) (hcv : fc c 0 ∈ C) (N : ℕ) (hP : IsDiscCov P (ball 0 1) (below c C)) {z₀ w₀ : ℂ} (hz₀ : z₀ ∈ upper) (hw₀ : w₀ ∈ upper) (h : (fc c)^[N] ((P ∘ uncayley) w₀) = (P ∘ uncayley) z₀) :
    ∃ g, Branch (fc c)^[N] (P ∘ uncayley) g ∧ g z₀ = w₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := below_hyps hC hinv hcv N
  exact exists_branch hP h1 h2 h3 h4 hz₀ hw₀ h

end

end MLC.Waves

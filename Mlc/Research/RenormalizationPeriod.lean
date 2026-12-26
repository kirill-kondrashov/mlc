import Mlc.Research.FinitePuzzlePeriods
import Mlc.Research.Wave.WDYQuadratic
import Mlc.Foundations.FRiemEquiv

/-!
# Quadratic-like restrictions of `f_c^p`

`p` is a *renormalization period* of `c` (`RenormPeriod c p`) if a quadratic-like map (`QuadraticLike`) is a restriction of `f_c^p` and has `0` in its filled
Julia set.

* **`exists_quadraticLike`**: let `V` be bounded, open and simply connected, let `f_c^p(0) ∈ V` and `f_c^j(0) ∉ V` for `0 < j < p`, and let `U` be the component of
  the preimage of `V` under `f_c^p` that contains `0`. If the closure of `U` is in `V`, then `f_c^p : U → V` is quadratic-like. So the only thing to be shown for
  a renormalization is the inclusion `closure U ⊆ V`.
* `Thickening c p`: there is such a `V`, and the points `f_c^{kp}(0)` are in `U`. **`Thickening.renormPeriod`**: then `p` is a renormalization period.
  Every puzzle period has a thickening (`PuzzleThickening.lean`).
* `thickening_one`: for `p = 1` and `c ∈ M` a disc is a thickening, so the definitions are not empty.

The proof (section 4.6 of `docs/plans/finite_renormalization.md`). Write `f_c^p = h ∘ f_c`. By the hypothesis on the critical orbit, `h` has a branch `g : V → ℂ` of the inverse with
`g(f_c^p(0)) = c`; it is built by square roots (`exists_branch_of_hasSqrtProperty`). Then `h` is one-to-one from `g(V)` onto `V`, and `U` is the preimage of
`g(V)` under `f_c`. So the degree is that of `f_c`. Let `ψ` map `g(V)` conformally onto the unit disc with `ψ(c) = 0`, and let `s` be a root of `ψ(w)/(w - c)`; then
`z ↦ z s(z² + c)` maps `U` conformally onto the unit disc, so `U` is simply connected (`exists_isConformalOntoDisc_preimage`). Neither coverings nor the formula of
Riemann and Hurwitz are used. The proof has no independent reader.
-/

open Complex Filter Topology Set Metric
open MLC.Foundations.Riem MLC.Research.WDY

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {p : ℕ}

/-! ## The preimage of a disc around the critical value -/

/-- **The preimage under `f_c` of a simply connected domain that contains `c`** is mapped conformally onto the unit disc by an odd root of the map of the
domain. -/
theorem exists_isConformalOntoDisc_preimage {D : Set ℂ} (hD : IsOpen D) {ψ : ℂ → ℂ} (hψ : IsConformalOntoDisc D ψ) (hc : c ∈ D) (h0 : ψ c = 0) :
    ∃ Ψ, IsConformalOntoDisc (fc c ⁻¹' D) Ψ := by
  obtain ⟨hd, hinj, him⟩ := hψ
  -- `ψ(w) / (w - c)` has a root
  have hk : DifferentiableOn ℂ (dslope ψ c) D := (Complex.differentiableOn_dslope (hD.mem_nhds hc)).2 hd
  have hk0 : ∀ w ∈ D, dslope ψ c w ≠ 0 := fun w hw => by
    rcases eq_or_ne w c with rfl | hne
    · rw [dslope_same]; exact deriv_ne_zero_of_injOn hD hd hinj hw
    · rw [dslope_of_ne _ hne, slope_def_field, h0, sub_zero]
      exact div_ne_zero (fun h => hne (hinj hw hc (h.trans h0.symm))) (sub_ne_zero.2 hne)
  obtain ⟨s, hs, hs2⟩ := hasSqrtProperty_of_isSimplyConnected hD (isSimplyConnected_of_isConformalOntoDisc hD ⟨hd, hinj, him⟩) _ hk hk0
  have hfd : Differentiable ℂ (fc c) := differentiable_fc c
  have hsq : ∀ z ∈ fc c ⁻¹' D, (z * s (fc c z)) ^ 2 = ψ (fc c z) := fun z hz => by
    rw [mul_pow, hs2 _ hz]
    have h1 := sub_smul_dslope ψ c (fc c z)
    rw [h0, sub_zero, smul_eq_mul, show fc c z - c = z ^ 2 by rw [fc_eq]; ring] at h1
    exact h1
  have hneg : ∀ z, fc c (-z) = fc c z := fun z => by rw [fc_eq, fc_eq, neg_sq]
  refine ⟨fun z => z * s (fc c z), differentiableOn_id.mul (hs.comp hfd.differentiableOn fun z hz => hz), fun z hz z' hz' e => ?_, ?_⟩
  · have e : z * s (fc c z) = z' * s (fc c z') := e
    have h1 : fc c z = fc c z' := hinj hz hz' (by rw [← hsq z hz, ← hsq z' hz', e])
    rcases fc_eq_fc_iff.1 h1 with h | h
    · exact h
    · rw [h1] at e
      have h2 : s (fc c z') ≠ 0 := fun h3 => hk0 _ hz' (by rw [← hs2 _ hz', h3]; ring)
      exact mul_right_cancel₀ h2 e
  · ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : ψ (fc c z) ∈ ball (0 : ℂ) 1 := him ▸ mem_image_of_mem ψ hz
      rw [mem_ball_zero_iff, ← hsq z hz, norm_pow] at h1
      rw [mem_ball_zero_iff]
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    · intro hu
      have h1 : u ^ 2 ∈ ψ '' D := by
        rw [him, mem_ball_zero_iff, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hu) two_ne_zero
      obtain ⟨w, hw, e⟩ := h1
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) (two_pos : 0 < 2)
      have hzw : fc c z = w := by rw [fc_eq, hz]; ring
      have hzD : z ∈ fc c ⁻¹' D := by show fc c z ∈ D; rwa [hzw]
      have h2 : (z * s (fc c z)) ^ 2 = u ^ 2 := by rw [hsq z hzD, hzw, e]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
      · exact ⟨z, hzD, h⟩
      · refine ⟨-z, by show fc c (-z) ∈ D; rw [hneg]; exact hzD, ?_⟩
        show -z * s (fc c (-z)) = u
        rw [hneg, neg_mul, h, neg_neg]

/-! ## The quadratic-like map -/

/-- The multiplicities of `h ∘ f_c` over `h(y)` are those of `f_c` over `y`, if `h` is one-to-one on the image. -/
lemma fiberMult_comp_fc {h : ℂ → ℂ} {S : Set ℂ} {y : ℂ} (hh : AnalyticAt ℂ h y) (hd : deriv h y ≠ 0) (hS : ∀ z ∈ S, h (fc c z) = h y → fc c z = y) :
    fiberMult (h ∘ fc c) S (h y) = fiberMult (fc c) S y := by
  unfold fiberMult
  have e : {z | z ∈ S ∧ (h ∘ fc c) z = h y} = {z | z ∈ S ∧ fc c z = y} := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hS z hz.1 hz.2⟩, fun hz => ⟨hz.1, congrArg h hz.2⟩⟩
  rw [e]
  refine finsum_mem_congr rfl fun z hz => ?_
  obtain ⟨-, hz⟩ := hz
  have h1 : AnalyticAt ℂ (fun x => h x - h y) (fc c z) := by rw [hz]; exact hh.sub analyticAt_const
  have h2 := h1.analyticOrderAt_comp ((differentiable_fc c).analyticAt z)
  have h3 : analyticOrderAt (fun x => h x - h y) (fc c z) = 1 := by
    rw [hz]; exact hh.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
  rw [h3, one_mul, hz] at h2
  exact h2

/-- **A quadratic-like restriction of `f_c^p`.** Let `V` be bounded, open and simply connected, `f_c^j(0) ∉ V` for `0 < j < p`, and let the component `U` of the
preimage of `V` under `f_c^p` that contains `0` have its closure in `V`. Then `f_c^p : U → V` is quadratic-like. -/
theorem exists_quadraticLike (hp : 1 ≤ p) {V : Set ℂ} (hV : IsOpen V) (hsc : IsSimplyConnected V) (hb : Bornology.IsBounded V)
    (hj : ∀ j, 0 < j → j < p → (fc c)^[j] 0 ∉ V) (h0 : (fc c)^[p] 0 ∈ V) (hcl : closure (connectedComponentIn ((fc c)^[p] ⁻¹' V) 0) ⊆ V) :
    ∃ g : QuadraticLike, g.dom = connectedComponentIn ((fc c)^[p] ⁻¹' V) 0 ∧ g.cod = V ∧ g.toFun = (fc c)^[p] := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hF : (fc c)^[q + 1] = (fc c)^[q] ∘ fc c := Function.iterate_succ _ _
  have hs : ∀ i, (fc c)^[i] c = (fc c)^[i + 1] 0 := fun i => by rw [Function.iterate_succ_apply, fc_zero_eq]
  have hhd : Differentiable ℂ (fc c)^[q] := (differentiable_fc c).iterate q
  have hFc : Continuous (fc c)^[q + 1] := continuous_iterate_fc c (q + 1)
  -- the inverse branch of `h = f^q` on `V`
  obtain ⟨g, hgd, hg, hgc⟩ := exists_branch_of_hasSqrtProperty (c := c) (hasSqrtProperty_of_isSimplyConnected hV hsc) (x₀ := (fc c)^[q + 1] 0) h0 q
    (fun j hjq => by rw [hs]; exact hj (j + 1) (by omega) (by omega)) c (hs q)
  have hginj : InjOn g V := fun x hx y hy e => by rw [← hg x hx, ← hg y hy, e]
  have hDo : IsOpen (g '' V) := (exists_holomorphic_inverse hV hgd hginj).1
  have hcD : c ∈ g '' V := ⟨_, h0, hgc⟩
  have hhinj : InjOn (fc c)^[q] (g '' V) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [hg x hx, hg y hy] at e; rw [e]
  have hhim : (fc c)^[q] '' (g '' V) = V := by
    rw [image_image]
    exact (image_congr hg).trans (image_id V)
  have hhd0 : ∀ y ∈ g '' V, deriv (fc c)^[q] y ≠ 0 := fun y hy => deriv_ne_zero_of_injOn hDo hhd.differentiableOn hhinj hy
  -- the conformal map of `g(V)`, and the one of its preimage
  have hne : V ≠ univ := fun e => NormedSpace.unbounded_univ ℝ ℂ (e ▸ hb)
  obtain ⟨φ, hφd, hφi, hφim, hφ0, -⟩ := riemann_mapping hV hsc hne h0
  have hψ : IsConformalOntoDisc (g '' V) (φ ∘ (fc c)^[q]) := by
    refine ⟨hφd.comp hhd.differentiableOn fun y hy => hhim ▸ mem_image_of_mem _ hy,
      hφi.comp hhinj fun y hy => hhim ▸ mem_image_of_mem _ hy, ?_⟩
    rw [image_comp, hhim, hφim]
  obtain ⟨Ψ, hΨ⟩ := exists_isConformalOntoDisc_preimage hDo hψ hcD (by show φ ((fc c)^[q] c) = 0; rw [hs, hφ0])
  have hUo : IsOpen (fc c ⁻¹' (g '' V)) := hDo.preimage (continuous_fc c)
  have hUsc := isSimplyConnected_of_isConformalOntoDisc hUo hΨ
  have h0U : (0 : ℂ) ∈ fc c ⁻¹' (g '' V) := by rw [mem_preimage, fc_zero_eq]; exact hcD
  have hmaps : ∀ z ∈ fc c ⁻¹' (g '' V), (fc c)^[q + 1] z ∈ V := fun z hz => by
    rw [hF]; exact hhim ▸ mem_image_of_mem _ hz
  have hgF : ∀ z ∈ fc c ⁻¹' (g '' V), g ((fc c)^[q + 1] z) = fc c z := by
    rintro z ⟨x, hx, e⟩
    rw [hF, Function.comp_apply, ← e, hg x hx]
  -- it is the component of `0`
  have hU : connectedComponentIn ((fc c)^[q + 1] ⁻¹' V) 0 = fc c ⁻¹' (g '' V) := by
    refine Subset.antisymm ?_ (hUsc.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn h0U hmaps)
    have hWo : IsOpen ((fc c)^[q + 1] ⁻¹' V) := hV.preimage hFc
    have hcont : ContinuousOn (fun z => g ((fc c)^[q + 1] z) - fc c z) ((fc c)^[q + 1] ⁻¹' V) :=
      (hgd.continuousOn.comp hFc.continuousOn fun z hz => hz).sub (continuous_fc c).continuousOn
    have hW' : IsOpen ((fc c)^[q + 1] ⁻¹' V ∩ (fun z => g ((fc c)^[q + 1] z) - fc c z) ⁻¹' {0}ᶜ) := hcont.isOpen_inter_preimage hWo isOpen_compl_singleton
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo hW' ?_ (fun z hz => ?_) ⟨0, mem_connectedComponentIn h0, h0U⟩
    · exact disjoint_left.2 fun z hz hz' => hz'.2 (sub_eq_zero.2 (hgF z hz))
    · have hzV : (fc c)^[q + 1] z ∈ V := connectedComponentIn_subset ((fc c)^[q + 1] ⁻¹' V) 0 hz
      by_cases h : g ((fc c)^[q + 1] z) - fc c z = 0
      · exact Or.inl ⟨_, hzV, sub_eq_zero.1 h⟩
      · exact Or.inr ⟨hzV, h⟩
  rw [hU] at hcl ⊢
  have hUb : Bornology.IsBounded (fc c ⁻¹' (g '' V)) := hb.subset (subset_closure.trans hcl)
  refine ⟨{ dom := fc c ⁻¹' (g '' V)
            cod := V
            toFun := (fc c)^[q + 1]
            isOpen_dom := hUo
            isOpen_cod := hV
            simplyConnected_dom := hUsc
            simplyConnected_cod := hsc
            isCompact_closure_dom := hUb.isCompact_closure
            closure_dom_subset := hcl
            differentiableOn := ((differentiable_fc c).iterate (q + 1)).differentiableOn
            mapsTo := hmaps
            proper := fun K hK hKc => ?_
            degree_pos := two_pos
            degree := fun w hw => ?_ }, rfl, rfl, rfl⟩
  · have e : fc c ⁻¹' (g '' V) ∩ (fc c)^[q + 1] ⁻¹' K = fc c ⁻¹' (g '' K) := by
      ext z
      constructor
      · rintro ⟨hz, hzK⟩
        exact ⟨_, hzK, hgF z hz⟩
      · rintro ⟨x, hx, e⟩
        have hz : z ∈ fc c ⁻¹' (g '' V) := ⟨x, hK hx, e⟩
        refine ⟨hz, ?_⟩
        show (fc c)^[q + 1] z ∈ K
        rw [hF, Function.comp_apply, ← e, hg x (hK hx)]; exact hx
    rw [e]
    have h1 := (isProperMap_iterate_fc c 1).isCompact_preimage (hKc.image_of_continuousOn (hgd.continuousOn.mono hK))
    rwa [Function.iterate_one] at h1
  · have hy : g w ∈ g '' V := mem_image_of_mem g hw
    have h1 := fiberMult_comp_fc (c := c) (S := fc c ⁻¹' (g '' V)) (hhd.analyticAt (g w)) (hhd0 _ hy) fun z hz e => hhinj hz hy e
    rw [hg w hw, ← hF] at h1
    rw [h1]
    by_cases hwc : g w = c
    · rw [hwc]; exact fiberMult_fc_critical_value c _ h0U
    · exact fiberMult_fc_of_ne c _ hwc fun z hz => by rw [mem_preimage, hz]; exact hy

/-! ## Renormalization periods -/

/-- **`p` is a renormalization period of `c`**: a quadratic-like map is a restriction of `f_c^p` and has the critical point in its filled Julia set. -/
def RenormPeriod (c : ℂ) (p : ℕ) : Prop := 1 ≤ p ∧ ∃ g : QuadraticLike, (∀ z ∈ g.dom, g.toFun z = (fc c)^[p] z) ∧ (0 : ℂ) ∈ g.filled

/-- **A thickening for the period `p`**: a bounded simply connected domain `V` that does not contain `f_c^j(0)`, `0 < j < p`, such that the component `U` of its
preimage under `f_c^p` that contains `0` has its closure in `V` and contains all the points `f_c^{pk}(0)`. -/
def Thickening (c : ℂ) (p : ℕ) : Prop :=
  1 ≤ p ∧ ∃ V : Set ℂ, IsOpen V ∧ IsSimplyConnected V ∧ Bornology.IsBounded V ∧ (∀ j, 0 < j → j < p → (fc c)^[j] 0 ∉ V) ∧
    closure (connectedComponentIn ((fc c)^[p] ⁻¹' V) 0) ⊆ V ∧ ∀ k, (fc c)^[p * k] 0 ∈ connectedComponentIn ((fc c)^[p] ⁻¹' V) 0

/-- **A thickening gives a renormalization.** -/
theorem Thickening.renormPeriod (h : Thickening c p) : RenormPeriod c p := by
  obtain ⟨hp, V, hV, hsc, hb, hj, hcl, horb⟩ := h
  have h0 : (0 : ℂ) ∈ (fc c)^[p] ⁻¹' V := connectedComponentIn_nonempty_iff.1 ⟨_, horb 0⟩
  obtain ⟨g, h1, -, h3⟩ := exists_quadraticLike hp hV hsc hb hj h0 hcl
  refine ⟨hp, g, fun z _ => by rw [h3], g.mem_filled_iff.2 fun k => ?_⟩
  rw [h1, h3, ← Function.iterate_mul]
  exact horb k

/-- For `c ∈ M` a large disc is a thickening for the period `1`. -/
theorem thickening_one (hc : c ∈ MandelbrotSet) : Thickening c 1 := by
  set ρ := R c + 1 with hρ
  have hR : R c < ρ := by rw [hρ]; linarith
  have hR2 : 2 ≤ ρ := (R_ge_two c).trans hR.le
  have hcρ : ‖c‖ < ρ := by linarith [R_ge_one_plus_c c]
  have h0 : (0 : ℂ) ∈ qlDom c ρ := zero_mem_qlDom hcρ
  have e : (fc c)^[1] ⁻¹' ball 0 ρ = qlDom c ρ := by
    ext z; rw [Function.iterate_one, mem_preimage, mem_ball_zero_iff]; rfl
  have hconn : IsPreconnected (qlDom c ρ) := ((starConvex_qlDom hcρ).isPathConnected h0).isConnected.isPreconnected
  have hcomp : connectedComponentIn ((fc c)^[1] ⁻¹' ball 0 ρ) 0 = qlDom c ρ := by
    rw [e]
    exact Subset.antisymm (connectedComponentIn_subset _ _)
      (hconn.subset_connectedComponentIn h0 Subset.rfl)
  refine ⟨le_rfl, ball 0 ρ, isOpen_ball, isSimplyConnected_of_convex (convex_ball 0 ρ) ⟨0, mem_ball_self (by linarith)⟩, isBounded_ball, fun j h1 h2 => by omega,
    ?_, fun k => ?_⟩
  · rw [hcomp]; exact closure_qlDom_subset c ρ hR2 hcρ
  · rw [hcomp, one_mul]
    have h1 := (filled_quadraticLike hR).symm ▸ zero_mem_K hc
    have h2 := (PolynomialLike.mem_filled_iff _).1 h1 k
    rwa [quadraticLike_dom, quadraticLike_toFun] at h2

end

end MLC.Quadratic

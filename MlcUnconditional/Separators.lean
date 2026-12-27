import MlcUnconditional.Primitive

/-!
# Separating functions: large copies cannot come near a nest that does not shrink

A function `u` that is `1` on a copy and `0` on the intersection of a nest, with energy `∫ |∇u|² ≤ C`, is a separating ring of modulus `≥ 1/C` in the language of capacities.

* **`log_le_energy`**: if a continuum where `u = 1` and one where `u = 0` both cross the annulus `a < |z - c| < b`, then `∫ |∇u|² ≥ log (b/a) / 2π`: every circle of the annulus meets both.
* `accumulation_at`: large copies of a family come arbitrarily near every point of a continuum in the intersection of a nest that does not shrink.
* `Separated S`: near every point of the intersection of a nest that does not shrink, the copies of `S` have separating functions of bounded energy.
* **`finite_large_of_separated`**, `shrinks_of_separated`: then only finitely many copies of `S` are large, and nests with fast levels from `S` shrink. The types may be primitive.

So what is left for the fast primitive levels is `Separated` for the primitive types: a bound for energies, in one annulus and for one copy at a time. The energy estimate over the parameter pieces
(`GraphFamily.energy_bound`) is the tool of this repository for such bounds. `Separated` is not proved here.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

/-! ## The energy of a function that separates two continua -/

section energy
variable {u : ℂ → ℝ}

/-- One circle: the function takes the values `1` and `0` on it. -/
lemma circle_le (hu : ContDiff ℝ 1 u) {r : ℝ} (hr : 0 < r) {z w : ℂ} (hz : ‖z‖ = r) (hw : ‖w‖ = r) (h1 : u z = 1) (h0 : u w = 0) :
    1 / (2 * π * r) ≤ ∫ θ in Ioo (-π) π, r * ‖fderiv ℝ u (Complex.polarCoord.symm (r, θ))‖ ^ 2 := by
  let γ : ℝ → ℂ := fun θ => r * Complex.exp (θ * Complex.I)
  have hγ : ∀ θ, Complex.polarCoord.symm (r, θ) = γ θ := fun θ => by simp [γ, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  have hγd : ∀ θ : ℝ, HasDerivAt γ (r * (Complex.exp (θ * Complex.I) * Complex.I)) θ := fun θ => by
    have := (((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp).const_mul (r : ℂ)
    simpa using this
  have hγc : Continuous γ := by fun_prop
  set g : ℝ → ℝ := fun θ => ‖fderiv ℝ u (γ θ)‖ with hg
  have hgc : Continuous g := ((hu.continuous_fderiv one_ne_zero).comp hγc).norm
  have hd : ∀ θ, HasDerivAt (fun θ => u (γ θ)) (fderiv ℝ u (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))) θ := fun θ =>
    ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ (hγd θ)
  have hbd : ∀ θ, ‖fderiv ℝ u (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))‖ ≤ r * g θ := fun θ => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Real.norm_of_nonneg hr.le]; ring
  have harg : ∀ {z : ℂ}, ‖z‖ = r → γ z.arg = z ∧ z.arg ∈ Icc (-π) π := fun {z} hz =>
    ⟨by simp only [γ]; rw [← hz]; exact Complex.norm_mul_exp_arg_mul_I z, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  obtain ⟨ez, mz⟩ := harg hz
  obtain ⟨ew, mw⟩ := harg hw
  -- the variation of `u` on the circle
  have hvar : 1 ≤ ∫ θ in Ioo (-π) π, r * g θ := by
    have hcont : Continuous fun θ => fderiv ℝ u (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I)) :=
      ((hu.continuous_fderiv one_ne_zero).comp hγc).clm_apply (by fun_prop)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := w.arg) (b := z.arg) (fun θ _ => hd θ) (hcont.intervalIntegrable _ _)
    rw [ez, ew, h1, h0, sub_zero] at hint
    have h2 : (1 : ℝ) ≤ |∫ θ in w.arg..z.arg, r * g θ| := by
      have h3 := intervalIntegral.norm_integral_le_abs_integral_norm (f := fun θ => fderiv ℝ u (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))) (a := w.arg) (b := z.arg) (μ := volume)
      rw [hint, norm_one] at h3
      refine h3.trans ?_
      rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc, intervalIntegral.abs_integral_eq_abs_integral_uIoc]
      rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), abs_of_nonneg (integral_nonneg fun θ => mul_nonneg hr.le (norm_nonneg _))]
      refine integral_mono_ae (hcont.norm.integrableOn_uIoc) ((continuous_const.mul hgc).integrableOn_uIoc) (Eventually.of_forall hbd)
    refine h2.trans ?_
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc, abs_of_nonneg (integral_nonneg fun θ => mul_nonneg hr.le (norm_nonneg _)), ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_set ((continuous_const.mul hgc).integrableOn_Ioc) (Eventually.of_forall fun θ => mul_nonneg hr.le (norm_nonneg _)) (Eventually.of_forall fun θ hθ => ?_)
    have hθ : θ ∈ uIoc w.arg z.arg := hθ
    rw [uIoc, mem_Ioc] at hθ
    exact ⟨lt_of_le_of_lt (le_min mw.1 mz.1) hθ.1, hθ.2.trans (max_le mw.2 mz.2)⟩
  -- `r g ≤ π r² g² + 1/(4π)`
  have hI1 : IntegrableOn (fun θ => r * g θ) (Ioo (-π) π) := ((continuous_const.mul hgc).integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
  have hI2 : IntegrableOn (fun θ => r * g θ ^ 2) (Ioo (-π) π) := ((continuous_const.mul (hgc.pow 2)).integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
  have hle : ∫ θ in Ioo (-π) π, r * g θ ≤ ∫ θ in Ioo (-π) π, (π * r * (r * g θ ^ 2) + 1 / (4 * π)) := by
    refine setIntegral_mono hI1 ((hI2.const_mul _).add (integrableOn_const (by simp))) fun θ => ?_
    have hp := Real.pi_pos
    have h3 : 0 ≤ (2 * π * (r * g θ) - 1) ^ 2 / (4 * π) := by positivity
    have h4 : (2 * π * (r * g θ) - 1) ^ 2 / (4 * π) = π * r * (r * g θ ^ 2) + 1 / (4 * π) - r * g θ := by field_simp; ring
    show r * g θ ≤ π * r * (r * g θ ^ 2) + 1 / (4 * π)
    linarith
  have e1 : ∫ θ in Ioo (-π) π, π * r * (r * g θ ^ 2) = π * r * ∫ θ in Ioo (-π) π, r * g θ ^ 2 := integral_const_mul _ _
  rw [integral_add (hI2.const_mul _) (integrableOn_const (by simp)), e1, setIntegral_const, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hle
  have hp := Real.pi_pos
  have h5 : (π - -π) • (1 / (4 * π)) = 1 / 2 := by rw [smul_eq_mul]; field_simp; ring
  rw [h5] at hle
  simp only [hγ]
  rw [div_le_iff₀ (by positivity)]
  show 1 ≤ (∫ θ in Ioo (-π) π, r * g θ ^ 2) * (2 * π * r)
  nlinarith

/-- **The energy of a separating function.** If every circle `|z - c| = r`, `a < r < b`, has a point with `u = 1` and one with `u = 0`, then `∫ |∇u|² ≥ log (b/a) / 2π`. -/
theorem log_le_energy (hu : ContDiff ℝ 1 u) {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℂ} (h1 : ∀ r ∈ Ioo a b, ∃ z, dist z c = r ∧ u z = 1)
    (h0 : ∀ r ∈ Ioo a b, ∃ z, dist z c = r ∧ u z = 0) : ENNReal.ofReal (Real.log (b / a) / (2 * π)) ≤ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  -- the center is `0`
  let v : ℂ → ℝ := fun z => u (z + c)
  have hv : ContDiff ℝ 1 v := hu.comp (contDiff_id.add contDiff_const)
  have hfd : ∀ z, fderiv ℝ v z = fderiv ℝ u (z + c) := fun z => fderiv_comp_add_right c
  have e1 : ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) := by
    simp only [hfd]
    exact (lintegral_add_right_eq_self (fun z => ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)) c).symm
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm]
  set f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 • ENNReal.ofReal (‖fderiv ℝ v (Complex.polarCoord.symm p)‖ ^ 2) with hf
  have hsym : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hfc : Continuous fun p : ℝ × ℝ => ‖fderiv ℝ v (Complex.polarCoord.symm p)‖ := ((hv.continuous_fderiv one_ne_zero).comp hsym).norm
  have hfm : Measurable f := (measurable_fst.ennreal_ofReal).smul ((hfc.pow 2).measurable.ennreal_ofReal)
  have hsub : Ioo a b ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact prod_mono (fun r hr => ha.trans hr.1) subset_rfl
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hfm.aemeasurable]
  have hcirc : ∀ r ∈ Ioo a b, ENNReal.ofReal (1 / (2 * π * r)) ≤ ∫⁻ θ in Ioo (-π) π, f (r, θ) := fun r hr => by
    have hr0 : 0 < r := ha.trans hr.1
    obtain ⟨z, hz, hz1⟩ := h1 r hr
    obtain ⟨w, hw, hw0⟩ := h0 r hr
    have hcθ : Continuous fun θ : ℝ => r * ‖fderiv ℝ v (Complex.polarCoord.symm (r, θ))‖ ^ 2 := continuous_const.mul ((hfc.comp (Continuous.prodMk_right r)).pow 2)
    have h := circle_le hv hr0 (z := z - c) (w := w - c) (by rw [← dist_eq_norm]; exact hz) (by rw [← dist_eq_norm]; exact hw) (by simp [v, hz1]) (by simp [v, hw0])
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    have hi : IntegrableOn (fun θ : ℝ => r * ‖fderiv ℝ v (Complex.polarCoord.symm (r, θ))‖ ^ 2) (Ioo (-π) π) := (hcθ.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun θ => mul_nonneg hr0.le (sq_nonneg _))]
    refine le_of_eq (lintegral_congr fun θ => ?_)
    show ENNReal.ofReal (r * _) = ENNReal.ofReal r * _
    exact ENNReal.ofReal_mul hr0.le
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo hcirc)
  have hcr : ContinuousOn (fun r : ℝ => 1 / (2 * π * r)) (Icc a b) := by
    refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun r hr => ?_
    have h2 := ha.trans_le hr.1
    have h3 := Real.pi_pos
    exact (mul_pos (mul_pos two_pos h3) h2).ne'
  have hint : IntegrableOn (fun r : ℝ => 1 / (2 * π * r)) (Ioo a b) := hcr.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
    have := ha.trans hr.1; have := Real.pi_pos; show 0 ≤ 1 / (2 * π * r); positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have e2 : (fun r : ℝ => 1 / (2 * π * r)) = fun r => (1 / (2 * π)) * (1 / r) := by funext r; rw [one_div_mul_one_div]
  rw [e2, intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (ha.trans hab)]; ring

end energy

/-! ## The copies near a nest that does not shrink -/

/-- A continuum that comes near a point and is not small crosses the circles about the point. -/
lemma exists_dist_eq {E : Set M} (hE : IsPreconnected E) {c p : M} (hp : p ∈ E) {a r δ : ℝ} (hpa : dist p c ≤ a) (har : a < r) (hr : 2 * r < δ) (hδ : δ ≤ diam E) : ∃ q ∈ E, dist q c = r := by
  obtain ⟨q, hq, hqr⟩ : ∃ q ∈ E, r ≤ dist q c := by
    by_contra h
    push Not at h
    have h1 := (diam_mono (fun q hq => mem_ball.2 (h q hq)) isBounded_ball).trans (diam_ball (x := c) (dist_nonneg.trans (hpa.trans har.le)))
    linarith
  exact hE.intermediate_value hp hq (by fun_prop : Continuous fun q : M => dist q c).continuousOn ⟨hpa.trans har.le, hqr⟩

/-- **Large copies come near every point of a continuum in a nest that does not shrink.** -/
theorem accumulation_at {S : Set T.P} {δ : ℝ} (hδ : 0 < δ) (hS : {i ∈ S | δ ≤ diam (T.copy [i])}.Infinite) :
    ∃ (l : ℕ → T.P) (A : Set M), A ⊆ ⋂ n, T.copy (T.pre l n) ∧ IsClosed A ∧ IsPreconnected A ∧ A.Nonempty ∧ δ ≤ diam A ∧
      (∀ a ∈ A, ∀ b ∈ A, Research.LocallyConnectedAtSet M a → Research.LocallyConnectedAtSet M b → a = b) ∧
      ∀ c ∈ A, ∀ V ∈ 𝓝 c, ∀ J : Set T.P, J.Finite → ∃ i ∈ S, i ∉ J ∧ δ ≤ diam (T.copy [i]) ∧ (T.copy [i] ∩ V).Nonempty := by
  set I := {i ∈ S | δ ≤ diam (T.copy [i])} with hI
  have hne : NeBot (cofinite ⊓ 𝓟 I) := cofinite_inf_principal_neBot_iff.2 hS
  let 𝒰 : Ultrafilter T.P := Ultrafilter.of (cofinite ⊓ 𝓟 I)
  have hle : (𝒰 : Filter T.P) ≤ cofinite ⊓ 𝓟 I := Ultrafilter.of_le _
  have hIU : ∀ᶠ i in (𝒰 : Filter T.P), i ∈ I := (hle.trans inf_le_right) (mem_principal_self I)
  have hfin : ∀ J : Set T.P, J.Finite → ∀ᶠ i in (𝒰 : Filter T.P), i ∉ J := fun J hJ => (hle.trans inf_le_left) hJ.compl_mem_cofinite
  have h𝒰 : ∀ s ∈ 𝒰, s.Infinite := fun s hs hs' => by
    obtain ⟨i, h2, h3⟩ := (Filter.nonempty_of_mem (Filter.inter_mem hs (hfin s hs')))
    exact h3 h2
  have hdiam : δ ≤ diam (limitSet 𝒰) := le_diam_limitSet (hIU.mono fun i hi => hi.2)
  choose f hf using fun w : {w : List T.P // limitSet 𝒰 ⊆ T.copy w} => exists_next h𝒰 (hδ.trans_le hdiam) w.2
  let L : ℕ → {w : List T.P // limitSet 𝒰 ⊆ T.copy w} := fun n => Nat.rec ⟨[], fun x _ => ⟨x, rfl⟩⟩ (fun _ w => ⟨w.1 ++ [f w], hf w⟩) n
  let l : ℕ → T.P := fun n => f (L n)
  have hL : ∀ n, T.pre l n = (L n).1 := fun n => by
    induction n with
    | zero => simp [TuningData.pre, L]
    | succ n ih => rw [T.pre_add, ih]; rfl
  refine ⟨l, limitSet 𝒰, subset_iInter fun n => by rw [hL]; exact (L n).2, isClosed_limitSet, isPreconnected_limitSet, limitSet_nonempty, hdiam,
    fun a ha b hb ha' hb' => eq_of_locallyConnectedAt h𝒰 ha hb ha' hb', fun c hc V hV J hJ => ?_⟩
  obtain ⟨i, ⟨h1, h2⟩, h3⟩ := ((hIU.and (hfin J hJ)).and (hc V hV)).exists
  exact ⟨i, h1.1, h2, h1.2, h3⟩

/-- **Separating functions of bounded energy.** Near every point `c` of the intersection of a nest that does not shrink, all but finitely many copies of the family that come near `c` have a `C¹`
function that is `1` on the copy and `0` on the intersection, in a disc about `c`, with an energy bounded by one constant. -/
def Separated (S : Set T.P) : Prop := ∀ l : ℕ → T.P, ¬ Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) → ∀ c ∈ ⋂ n, T.copy (T.pre l n),
  ∃ s > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ V ∈ 𝓝 c, ∃ J : Set T.P, J.Finite ∧ ∀ i ∈ S, i ∉ J → (T.copy [i] ∩ V).Nonempty → ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧
    (∀ x ∈ T.copy [i], dist x c < s → u x = 1) ∧ (∀ x ∈ ⋂ n, T.copy (T.pre l n), dist x c < s → u x = 0) ∧ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤ C

/-- **In a separated family only finitely many copies are large.** -/
theorem finite_large_of_separated {S : Set T.P} (hS : Separated S) {δ : ℝ} (hδ : 0 < δ) : {i ∈ S | δ ≤ diam (T.copy [i])}.Finite := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  by_contra h
  obtain ⟨l, A, hA, -, hAc, ⟨c, hc⟩, hAd, -, hacc⟩ := accumulation_at hδ h
  obtain ⟨s, hs, C, hC, V, hV, J, hJ, hsep⟩ := hS l (fun h' => by
    obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds hδ)).exists
    exact absurd (hAd.trans (diam_mono (hA.trans (iInter_subset _ n)) isBounded_of_compactSpace)) (not_le.2 hn)) c (hA hc)
  -- an annulus with a large ratio
  set b := min s (δ / 3) with hb
  have hb0 : 0 < b := lt_min hs (by linarith)
  set a := b * Real.exp (-(2 * π * (C.toReal + 1))) with ha
  have ha0 : 0 < a := by positivity
  have hab : a < b := by
    rw [ha]; refine mul_lt_of_lt_one_right hb0 ((Real.exp_lt_exp.2 ?_).trans_eq Real.exp_zero)
    have := Real.pi_pos; have := ENNReal.toReal_nonneg (a := C); nlinarith
  obtain ⟨i, hi, hiJ, hid, p, hp, hpV⟩ := hacc c hc (V ∩ ball c a) (inter_mem hV (ball_mem_nhds c ha0)) J hJ
  obtain ⟨u, hu, u1, u0, hE⟩ := hsep i hi hiJ ⟨p, hp, hpV.1⟩
  have hrange : ∀ r ∈ Ioo a b, r < s ∧ 2 * r < δ := fun r hr => ⟨hr.2.trans_le (min_le_left _ _), by have := hr.2.trans_le (min_le_right s (δ / 3)); linarith⟩
  have h1 := log_le_energy hu ha0 hab (c := (c : ℂ))
    (fun r hr => by
      obtain ⟨q, hq, hqr⟩ := exists_dist_eq (isPreconnected_copy [i]) hp (mem_ball.1 hpV.2).le hr.1 (hrange r hr).2 hid
      exact ⟨q, hqr, u1 q hq (hqr.trans_lt (hrange r hr).1)⟩)
    fun r hr => by
      obtain ⟨q, hq, hqr⟩ := exists_dist_eq hAc hc (a := a) (by rw [dist_self]; exact ha0.le) hr.1 (hrange r hr).2 hAd
      exact ⟨q, hqr, u0 q (hA hq) (hqr.trans_lt (hrange r hr).1)⟩
  have h2 : Real.log (b / a) / (2 * π) = C.toReal + 1 := by
    have e : b / a = Real.exp (2 * π * (C.toReal + 1)) := by rw [ha, Real.exp_neg]; field_simp
    rw [e, Real.log_exp]; have := Real.pi_pos; field_simp
  rw [h2] at h1
  have h3 := (h1.trans hE).trans_eq (ENNReal.ofReal_toReal hC).symm
  rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h3
  linarith

/-- **Nests with fast levels from a separated family shrink.** -/
theorem shrinks_of_separated {S : Set T.P} (hS : Separated S) : ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m, l m ∈ S ∧ Q (T.pre l m) k ≤ T.period (l m)) →
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := shrinks_of_finite_large fun _ hδ => finite_large_of_separated hS hδ

end MLC.Necklace

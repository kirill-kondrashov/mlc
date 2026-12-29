import MlcUnconditional.BeltramiLocal

/-!
# Gluing of quasiconformal maps

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemmas on strips and on the joining of conjugacies. The statement is known (S. Rickman; A. Douady and J. H. Hubbard); the proof is by absolute continuity on lines. No code of Kurik, no result of Jaswal.

* `ac_indicator`: an absolutely continuous function on the line that vanishes on the frontier of an open set stays absolutely continuous if it is replaced by `0` off this set.
* **`isQCAnalytic_glue`**: let `h₁`, `h₂` be quasiconformal maps of the plane and let the homeomorphism `h` be equal to `h₁` on an open set `W` and to `h₂` off `W`. Then `h` is quasiconformal, and its coefficient is that of `h₁` on `W` and that of `h₂` off `W`.
* `isQCGeometric_glue`: with one constant for both maps the constant is not changed.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains

namespace MLC.Qc

noncomputable section

/-- A real function on the line, replaced by `0` off an open set at whose frontier it vanishes. -/
lemma ac_indicator_real {f : ℝ → ℝ} (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) {O : Set ℝ} (h0 : ∀ t ∈ frontier O, f t = 0) (a b : ℝ) : AbsolutelyContinuousOnInterval (O.indicator f) a b := by
  classical
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => ((hf (x - 1) (x + 1)).continuousOn).continuousAt (by rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith))
  have key : ∀ s t, s ≤ t → |O.indicator f t - O.indicator f s| ≤ ∫ x in s..t, |deriv f x| := by
    -- the increments of `f`
    have hi : ∀ s t, IntervalIntegrable (deriv f) volume s t := fun s t => (hf s t).intervalIntegrable_deriv
    have hinc : ∀ s t, s ≤ t → |f t - f s| ≤ ∫ x in s..t, |deriv f x| := fun s t hst => by
      rw [← (hf s t).integral_deriv_eq_sub]; exact intervalIntegral.abs_integral_le_integral_abs hst
    have hmono : ∀ s p t, s ≤ p → p ≤ t → (∫ x in s..p, |deriv f x|) ≤ ∫ x in s..t, |deriv f x| ∧ (∫ x in p..t, |deriv f x|) ≤ ∫ x in s..t, |deriv f x| := fun s p t h1 h2 => by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi s p).abs (hi p t).abs]
      have p1 := intervalIntegral.integral_nonneg (μ := volume) h1 fun x _ => abs_nonneg (deriv f x)
      have p2 := intervalIntegral.integral_nonneg (μ := volume) h2 fun x _ => abs_nonneg (deriv f x)
      constructor <;> linarith
    -- a point of the frontier between a point of `O` and one off `O`
    have hfr : ∀ s t, s ≤ t → ((s ∈ O ∧ t ∉ O) ∨ (s ∉ O ∧ t ∈ O)) → ∃ p ∈ Icc s t, f p = 0 := fun s t hst h => by
      have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
      have ht : t ∈ Icc s t := ⟨hst, le_rfl⟩
      have h1 : (Icc s t ∩ frontier O).Nonempty := by
        by_contra hno
        have hd : Disjoint (Icc s t) (frontier O) := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hno)
        have h2 := isPreconnected_Icc.subset_or_subset (u := interior O) (v := (closure O)ᶜ) isOpen_interior isClosed_closure.isOpen_compl (disjoint_left.2 fun x hx hx' => hx' (subset_closure (interior_subset hx))) fun x hx => by
          by_cases hxO : x ∈ interior O
          · exact .inl hxO
          · exact .inr fun hx' => disjoint_left.1 hd hx ⟨hx', hxO⟩
        rcases h2 with h2 | h2
        · have a1 := interior_subset (h2 hs); have a2 := interior_subset (h2 ht); tauto
        · have a1 : s ∉ O := fun h => h2 hs (subset_closure h); have a2 : t ∉ O := fun h => h2 ht (subset_closure h); tauto
      obtain ⟨p, hp, hp'⟩ := h1
      exact ⟨p, hp, h0 p hp'⟩
    intro s t hst
    by_cases hs : s ∈ O <;> by_cases ht : t ∈ O
    · rw [indicator_of_mem hs, indicator_of_mem ht]; exact hinc s t hst
    · obtain ⟨p, hp, hp0⟩ := hfr s t hst (.inl ⟨hs, ht⟩)
      rw [indicator_of_mem hs, indicator_of_notMem ht, ← hp0]
      exact (hinc s p hp.1).trans (hmono s p t hp.1 hp.2).1
    · obtain ⟨p, hp, hp0⟩ := hfr s t hst (.inr ⟨hs, ht⟩)
      rw [indicator_of_notMem hs, indicator_of_mem ht, ← hp0]
      exact (hinc p t hp.2).trans (hmono s p t hp.1 hp.2).2
    · rw [indicator_of_notMem hs, indicator_of_notMem ht, sub_self, abs_zero]
      exact intervalIntegral.integral_nonneg hst fun x _ => abs_nonneg _
  have hφ : ∀ u v : ℝ, IntervalIntegrable (fun x => |deriv f x|) volume u v := fun u v => (hf u v).intervalIntegrable_deriv.abs
  rcases le_total a b with hab | hab
  · exact absolutelyContinuousOnInterval_of_increment_le_integral hab (fun x => abs_nonneg _) hφ fun x y _ hxy _ => key x y hxy
  · exact (absolutelyContinuousOnInterval_of_increment_le_integral hab (fun x => abs_nonneg _) hφ fun x y _ hxy _ => key x y hxy).symm

/-- The same for complex functions. -/
lemma ac_indicator {f : ℝ → ℂ} (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) {O : Set ℝ} (h0 : ∀ t ∈ frontier O, f t = 0) (a b : ℝ) : AbsolutelyContinuousOnInterval (O.indicator f) a b := by
  classical
  have hcomp : ∀ {l : ℂ → ℝ}, LipschitzWith 1 l → ∀ a b, AbsolutelyContinuousOnInterval (fun x => l (f x)) a b := fun {l} hl a b => by
    have h1 := hf a b
    rw [absolutelyContinuousOnInterval_iff] at h1 ⊢
    intro ε hε
    obtain ⟨δ, hδ, h2⟩ := h1 ε hε
    refine ⟨δ, hδ, fun E hE hlen => (Finset.sum_le_sum fun i _ => ?_).trans_lt (h2 E hE hlen)⟩
    simpa using hl.dist_le_mul _ _
  refine absolutelyContinuousOnInterval_of_re_im ?_ ?_
  · have := ac_indicator_real (hcomp (l := Complex.re) (LipschitzWith.of_dist_le_mul fun x y => by rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _)) (O := O) (fun t ht => by show (f t).re = 0; rw [h0 t ht]; rfl) a b
    refine this.congr fun x _ => ?_
    by_cases hx : x ∈ O <;> simp [hx]
  · have := ac_indicator_real (hcomp (l := Complex.im) (LipschitzWith.of_dist_le_mul fun x y => by rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _)) (O := O) (fun t ht => by show (f t).im = 0; rw [h0 t ht]; rfl) a b
    refine this.congr fun x _ => ?_
    by_cases hx : x ∈ O <;> simp [hx]

/-- Its derivative. -/
lemma ae_hasDerivAt_indicator {f f' : ℝ → ℂ} {O : Set ℝ} (hO : IsOpen O) (hf : ∀ᵐ t, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ frontier O, f t = 0) : ∀ᵐ t, HasDerivAt (O.indicator f) (O.indicator f' t) t := by
  classical
  have hcount : {t ∈ frontier O | 𝓝[frontier O ∩ Ioi t] t = ⊥}.Countable := countable_setOfPred_isolated_right_within
  filter_upwards [hf, measure_eq_zero_iff_ae_notMem.1 (hcount.measure_zero volume)] with t ht hiso
  by_cases htO : t ∈ O
  · rw [indicator_of_mem htO]
    exact ht.congr_of_eventuallyEq (by filter_upwards [hO.mem_nhds htO] with x hx using indicator_of_mem hx f)
  rw [indicator_of_notMem htO]
  by_cases htc : t ∈ closure O
  · have htf : t ∈ frontier O := ⟨htc, by rwa [hO.interior_eq]⟩
    -- the derivative at an accumulation point of zeros is `0`
    have hne : (𝓝[frontier O ∩ Ioi t] t).NeBot := neBot_iff.2 fun h => hiso ⟨htf, h⟩
    have hz : f' t = 0 := by
      by_contra hne'
      have h1 := ht.eventually_ne (c := 0) hne'
      have h2 : 𝓝[frontier O ∩ Ioi t] t ≤ 𝓝[≠] t := nhdsWithin_mono _ fun x hx => (ne_of_gt hx.2 : x ≠ t)
      have h3 : ∀ᶠ x in 𝓝[frontier O ∩ Ioi t] t, f x ≠ 0 := h2 h1
      have h4 : ∀ᶠ x in 𝓝[frontier O ∩ Ioi t] t, x ∈ frontier O ∩ Ioi t := self_mem_nhdsWithin
      obtain ⟨x, hx1, hx2⟩ := (h3.and h4).exists
      exact hx1 (h0 x hx2.1)
    rw [hz] at ht
    rw [hasDerivAt_iff_isLittleO] at ht ⊢
    refine (Asymptotics.IsBigO.of_bound 1 (.of_forall fun x => ?_)).trans_isLittleO ht
    simp only [indicator_of_notMem htO, h0 t htf, smul_zero, sub_zero, one_mul]
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  · refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds htc] with x hx using indicator_of_notMem (fun h => hx (subset_closure h)) f

/-- Two functions on the line glued along the frontier of an open set. -/
lemma ac_glue {f₁ f₂ f f₁' f₂' : ℝ → ℂ} {O : Set ℝ} (hO : IsOpen O) (h1 : ∀ t ∈ O, f t = f₁ t) (h2 : ∀ t ∉ O, f t = f₂ t) (h0 : ∀ t ∈ frontier O, f₁ t = f₂ t) (a1 : ∀ a b, AbsolutelyContinuousOnInterval f₁ a b) (a2 : ∀ a b, AbsolutelyContinuousOnInterval f₂ a b)
    (d1 : ∀ᵐ t, HasDerivAt f₁ (f₁' t) t) (d2 : ∀ᵐ t, HasDerivAt f₂ (f₂' t) t) {f' : ℝ → ℂ} (h1' : ∀ t ∈ O, f' t = f₁' t) (h2' : ∀ t ∉ O, f' t = f₂' t) : (∀ a b, AbsolutelyContinuousOnInterval f a b) ∧ ∀ᵐ t, HasDerivAt f (f' t) t := by
  classical
  have e : f = f₂ + O.indicator (f₁ - f₂) := funext fun t => by
    by_cases ht : t ∈ O
    · simp [ht, h1 t ht]
    · simp [ht, h2 t ht]
  have h0' : ∀ t ∈ frontier O, (f₁ - f₂) t = 0 := fun t ht => by rw [Pi.sub_apply, h0 t ht, sub_self]
  refine ⟨fun a b => ?_, ?_⟩
  · rw [e]; exact (a2 a b).add (ac_indicator (fun a b => (a1 a b).sub (a2 a b)) h0' a b)
  · have h3 : ∀ᵐ t, HasDerivAt (f₁ - f₂) ((f₁' - f₂') t) t := by filter_upwards [d1, d2] with t a b using a.sub b
    filter_upwards [d2, ae_hasDerivAt_indicator hO h3 h0'] with t a b
    rw [e]
    refine (a.add b).congr_deriv ?_
    by_cases ht : t ∈ O
    · simp [ht, h1' t ht]
    · simp [ht, h2' t ht]

/-- **Gluing of quasiconformal maps** along the frontier of an open set. -/
theorem isQCAnalytic_glue {h₁ h₂ h : ℂ → ℂ} {b₁ b₂ : BeltramiCoeff} (hh₁ : IsQCAnalytic h₁ b₁) (hh₂ : IsQCAnalytic h₂ b₂) (hh : IsHomeomorph h) {W : Set ℂ} (hW : IsOpen W) (h1 : ∀ z ∈ W, h z = h₁ z) (h2 : ∀ z ∉ W, h z = h₂ z) :
    ∃ b : BeltramiCoeff, IsQCAnalytic h b ∧ (∀ z ∈ W, b.μ z = b₁.μ z) ∧ ∀ z ∉ W, b.μ z = b₂.μ z := by
  classical
  have c1 := hh₁.1.1.continuous
  have c2 := hh₂.1.1.continuous
  have ch := hh.continuous
  -- the two maps agree on the frontier
  have hfr : ∀ z ∈ frontier W, h₁ z = h₂ z := fun z hz => by
    have hzW : z ∉ W := fun h => hz.2 (by rwa [hW.interior_eq])
    rw [← h2 z hzW]
    have hcl : IsClosed {z | h₁ z = h z} := isClosed_eq c1 ch
    exact closure_minimal (fun w hw => (h1 w hw).symm) hcl hz.1
  -- the partial derivatives
  obtain ⟨x1, y1, ax1, ay1, mx1, my1⟩ := (geometric hh₁).exists_acl_weakGradient
  obtain ⟨x2, y2, ax2, ay2, mx2, my2⟩ := (geometric hh₂).exists_acl_weakGradient
  have li : ∀ {g : ℂ → ℂ}, MemLpLocOn g 2 univ → LocallyIntegrable g := fun hg => locallyIntegrableOn_univ.1 (locallyIntegrableOn_of_memLpLocOn (p := 2) (by norm_num) (by rw [ENNReal.ofReal_ofNat]; exact hg))
  set gx : ℂ → ℂ := W.piecewise x1 x2 with hgx
  set gy : ℂ → ℂ := W.piecewise y1 y2 with hgy
  have mem : ∀ {u v : ℂ → ℂ}, MemLpLocOn u 2 univ → MemLpLocOn v 2 univ → MemLpLocOn (W.piecewise u v) 2 univ := fun {u v} hu hv K hK hKc => by
    have e : W.piecewise u v = W.indicator u + Wᶜ.indicator v := funext fun z => by
      by_cases hz : z ∈ W <;> simp [hz]
    rw [e]
    exact ((hu K hK hKc).indicator hW.measurableSet.nullMeasurableSet).add ((hv K hK hKc).indicator hW.measurableSet.compl.nullMeasurableSet)
  have mx : MemLpLocOn gx 2 univ := mem mx1 mx2
  have my : MemLpLocOn gy 2 univ := mem my1 my2
  -- slices
  have hslice : ∀ {l : ℝ → ℂ}, Continuous l → IsOpen (l ⁻¹' W) ∧ ∀ t ∈ frontier (l ⁻¹' W), h₁ (l t) = h₂ (l t) := fun {l} hl => ⟨hW.preimage hl, fun t ht => hfr _ (hl.frontier_preimage_subset W ht)⟩
  have cx : ∀ y : ℝ, Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) := fun y => by
    have : (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + y * Complex.I := funext fun x => by apply Complex.ext <;> simp
    rw [this]; fun_prop
  have cy : ∀ x : ℝ, Continuous fun y : ℝ => (⟨x, y⟩ : ℂ) := fun x => by
    have : (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => (x : ℂ) + y * Complex.I := funext fun y => by apply Complex.ext <;> simp
    rw [this]; fun_prop
  have aclx : ACLHorizontal h gx := by
    filter_upwards [ax1, ax2] with y a b
    obtain ⟨s1, s2⟩ := hslice (cx y)
    exact ac_glue s1 (fun t ht => h1 _ ht) (fun t ht => h2 _ ht) s2 a.1 b.1 a.2 b.2 (fun t ht => piecewise_eq_of_mem _ _ _ ht) fun t ht => piecewise_eq_of_notMem _ _ _ ht
  have acly : ACLVertical h gy := by
    filter_upwards [ay1, ay2] with x a b
    obtain ⟨s1, s2⟩ := hslice (cy x)
    exact ac_glue s1 (fun t ht => h1 _ ht) (fun t ht => h2 _ ht) s2 a.1 b.1 a.2 b.2 (fun t ht => piecewise_eq_of_mem _ _ _ ht) fun t ht => piecewise_eq_of_notMem _ _ _ ht
  have hwg := hasWeakGradient_of_acl ch.locallyIntegrable (li mx) (li my) aclx acly
  have hwg1 := hasWeakGradient_of_acl c1.locallyIntegrable (li mx1) (li my1) ax1 ay1
  have hwg2 := hasWeakGradient_of_acl c2.locallyIntegrable (li mx2) (li my2) ax2 ay2
  have hd := GehringLehto.ae_differentiableAt_of_W12loc_homeomorph hh hwg mx my
  -- the classical derivatives
  have pd : ∀ {f u v : ℂ → ℂ}, Continuous f → HasWeakGradient u v f univ → MemLpLocOn u 2 univ → MemLpLocOn v 2 univ → (∀ᵐ z, DifferentiableAt ℝ f z) → ∀ᵐ z, fderiv ℝ f z 1 = u z ∧ fderiv ℝ f z Complex.I = v z := fun {f u v} hf hw hu hv hdf => by
    filter_upwards [fderiv_ae_eq_weakDirDeriv hw.1 (locallyIntegrableOn_univ.2 (li hu)) hdf (.inl rfl) hf.locallyIntegrable, fderiv_ae_eq_weakDirDeriv hw.2 (locallyIntegrableOn_univ.2 (li hv)) hdf (.inr rfl) hf.locallyIntegrable] with z a b using ⟨a, b⟩
  have p0 := pd ch hwg mx my hd
  have p1 := pd c1 hwg1 mx1 my1 (IsQCAnalytic.ae_differentiableAt hh₁)
  have p2 := pd c2 hwg2 mx2 my2 (IsQCAnalytic.ae_differentiableAt hh₂)
  have hdz : ∀ᵐ z, (z ∈ W → dz h z = dz h₁ z ∧ dzbar h z = dzbar h₁ z) ∧ (z ∉ W → dz h z = dz h₂ z ∧ dzbar h z = dzbar h₂ z) := by
    filter_upwards [p0, p1, p2] with z a b c
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have e1 : gx z = x1 z := piecewise_eq_of_mem _ _ _ hz
      have e2 : gy z = y1 z := piecewise_eq_of_mem _ _ _ hz
      simp only [dz, dzbar]
      rw [a.1, a.2, b.1, b.2, e1, e2]; exact ⟨rfl, rfl⟩
    · have e1 : gx z = x2 z := piecewise_eq_of_notMem _ _ _ hz
      have e2 : gy z = y2 z := piecewise_eq_of_notMem _ _ _ hz
      simp only [dz, dzbar]
      rw [a.1, a.2, c.1, c.2, e1, e2]; exact ⟨rfl, rfl⟩
  -- the coefficient
  have hbd : eLpNormEssSup (W.piecewise b₁.μ b₂.μ) volume < 1 := by
    refine lt_of_le_of_lt (essSup_le_of_ae_le (max (eLpNormEssSup b₁.μ volume) (eLpNormEssSup b₂.μ volume)) ?_) (max_lt b₁.bound b₂.bound)
    filter_upwards [ae_le_eLpNormEssSup (f := b₁.μ) (μ := volume), ae_le_eLpNormEssSup (f := b₂.μ) (μ := volume)] with z a b
    by_cases hz : z ∈ W
    · rw [piecewise_eq_of_mem _ _ _ hz]; exact a.trans (le_max_left _ _)
    · rw [piecewise_eq_of_notMem _ _ _ hz]; exact b.trans (le_max_right _ _)
  refine ⟨⟨W.piecewise b₁.μ b₂.μ, b₁.measurable.piecewise hW.measurableSet b₂.measurable, hbd⟩, ⟨⟨hh, ?_⟩, memW12loc_of_continuous_weakGradient ch hwg mx my, ?_⟩, fun z hz => piecewise_eq_of_mem _ _ _ hz, fun z hz => piecewise_eq_of_notMem _ _ _ hz⟩
  · filter_upwards [hdz, hh₁.1.2, hh₂.1.2] with z a b c
    rw [det_fderiv_eq_wirtinger] at b c ⊢
    by_cases hz : z ∈ W
    · rw [(a.1 hz).1, (a.1 hz).2]; exact b
    · rw [(a.2 hz).1, (a.2 hz).2]; exact c
  · filter_upwards [hdz, hh₁.2.2, hh₂.2.2] with z a b c
    show dzbar h z = W.piecewise b₁.μ b₂.μ z * dz h z
    by_cases hz : z ∈ W
    · rw [(a.1 hz).1, (a.1 hz).2, piecewise_eq_of_mem _ _ _ hz]; exact b
    · rw [(a.2 hz).1, (a.2 hz).2, piecewise_eq_of_notMem _ _ _ hz]; exact c

/-- **Gluing with one constant.** -/
theorem isQCGeometric_glue {h₁ h₂ h : ℂ → ℂ} {Q : ℝ} (hh₁ : IsQCGeometric h₁ Q) (hh₂ : IsQCGeometric h₂ Q) (hh : IsHomeomorph h) {W : Set ℂ} (hW : IsOpen W) (h1 : ∀ z ∈ W, h z = h₁ z) (h2 : ∀ z ∉ W, h z = h₂ z) : IsQCGeometric h Q := by
  obtain ⟨b₁, n1, a1⟩ := isQCAnalytic_of_isQCGeometric hh₁.1 hh₁
  obtain ⟨b₂, n2, a2⟩ := isQCAnalytic_of_isQCGeometric hh₂.1 hh₂
  obtain ⟨b, hb, e1, e2⟩ := isQCAnalytic_glue a1 a2 hh hW h1 h2
  refine isQCGeometric_of_isQCAnalytic hh₁.1 ?_ hb
  have hk : 0 ≤ (Q - 1) / (Q + 1) := div_nonneg (by linarith [hh₁.1]) (by linarith [hh₁.1])
  have key : ∀ {b' : BeltramiCoeff}, b'.normInf ≤ (Q - 1) / (Q + 1) → ∀ᵐ z, ‖b'.μ z‖ₑ ≤ ENNReal.ofReal ((Q - 1) / (Q + 1)) := fun {b'} hn => by
    filter_upwards [ae_le_eLpNormEssSup (f := b'.μ) (μ := volume)] with z hz
    exact hz.trans (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt b'.bound) hk |>.2 hn)
  refine ENNReal.toReal_le_of_le_ofReal hk (essSup_le_of_ae_le _ ?_)
  filter_upwards [key n1, key n2] with z a c
  by_cases hz : z ∈ W
  · rw [e1 z hz]; exact a
  · rw [e2 z hz]; exact c

end

end MLC.Qc

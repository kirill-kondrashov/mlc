import MlcUnconditional.QcRigidity
import MlcUnconditional.GreenDomains
import NoWanderingDomains.QC.Calculus.Compactness
import NoWanderingDomains.QC.Equivalence

/-!
# Conjugacy from uniformly quasiconformal extensions

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "Conjugacy from uniform extensions". No code of Kurik, no result of Jaswal.

* **`qcConj_of_extensions`**: let `B` be a conformal conjugacy of `z² + x` to `z² + y` off the filled Julia sets, and let the filled Julia set of `x` have no interior. If `B` on `{G ≥ ε}` has a `K`-quasiconformal extension to the plane for every `ε > 0`, with one `K`, the two maps are quasiconformally conjugate.
* `exists_lift`: a quasiconformal map that takes the critical value to the critical value has a lift with the same constant.
* **`qcConj_of_lifts`**: so it is enough to have maps with one constant that agree with `B` on `{G ≥ 1}` and can be lifted `N` times, for every `N`.
-/

open Set Filter Topology Metric Complex MeasureTheory NoWanderingDomains
open scoped ENNReal ComplexConjugate

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

/-- **The lift of a quasiconformal map** under the quadratic polynomials, if it takes the critical value to the critical value. The coefficient is the pulled back one. -/
theorem exists_lift_analytic {x y : ℂ} {H : ℂ → ℂ} {b : BeltramiCoeff} (hH : IsQCAnalytic H b) (hxy : H x = y) : ∃ (L : ℂ → ℂ) (ν : BeltramiCoeff), IsQCAnalytic L ν ∧ ν.normInf ≤ b.normInf ∧ L 0 = 0 ∧ ∀ z, fc y (L z) = H (fc x z) := by
  -- the coefficient
  set μ : ℂ → ℂ := fun z => b.μ (fc x z) * (conj (2 * z) / (2 * z)) with hμ
  have hm : Measurable μ := by
    have h1 : Measurable (conj : ℂ → ℂ) := Complex.continuous_conj.measurable
    exact (b.measurable.comp (continuous_fc x).measurable).mul ((h1.comp (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))
  have hle : ∀ z, ‖μ z‖ₑ ≤ ‖b.μ (fc x z)‖ₑ := fun z => by
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hμ]; simp only [norm_mul, norm_div, RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)
  have hess : eLpNormEssSup μ volume ≤ eLpNormEssSup b.μ volume := by
    refine essSup_le_of_ae_le _ ?_
    have h1 : ∀ᵐ w, ‖b.μ w‖ₑ ≤ eLpNormEssSup b.μ volume := ae_le_eLpNormEssSup
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
    refine ae_iff.2 (measure_mono_null (fun z hz => ?_) (volume_preimage_fc_null x hNm hN0))
    exact hN fun h => hz ((hle z).trans h)
  set ν : BeltramiCoeff := ⟨μ, hm, hess.trans_lt b.bound⟩ with hν
  have hνb : ν.normInf ≤ b.normInf := ENNReal.toReal_mono (ne_top_of_lt b.bound) hess
  obtain ⟨ψ, ⟨hψ, ψ0, -⟩, -⟩ := mrmt_unique_normalized ν
  set g : ℂ → ℂ := ⇑(hψ.1.1.homeomorph ψ).symm with hg
  have hψg : ∀ w, ψ (g w) = w := fun w => (hψ.1.1.homeomorph ψ).apply_symm_apply w
  have hgψ : ∀ z, g (ψ z) = z := fun z => hψ.1.1.injective (hψg (ψ z))
  have hgc : Continuous g := (hψ.1.1.homeomorph ψ).continuous_symm
  have hg0 : g 0 = 0 := (congrArg g ψ0.symm).trans (hgψ 0)
  -- the composition is entire
  set P : ℂ → ℂ := H ∘ fc x ∘ g with hP
  have hPc : Continuous P := hH.1.1.continuous.comp ((continuous_fc x).comp hgc)
  have hoff : ∀ w, w ≠ 0 → DifferentiableAt ℂ P w := fun w hw => by
    have hgw : g w ≠ 0 := fun h => hw (by rw [← hψg w, h, ψ0])
    have := differentiableAt_semiconj hH hψ hψg (z₀ := g w) (G := fc x) (((differentiable_fc x).analyticAt _).contDiffAt.restrict_scalars ℝ) (by
      rw [det_fderiv_eq_wirtinger, (dz_fc x _).1, (dz_fc x _).2, norm_zero]
      have h2 : 0 < ‖2 * g w‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero hgw)
      nlinarith) univ_mem (.of_forall fun z _ => by
        rw [(dz_fc x z).1, (dz_fc x z).2, map_zero, mul_zero, add_zero, zero_add]
        show b.μ (fc x z) * (conj (2 * z) / (2 * z)) * (2 * z) = b.μ (fc x z) * conj (2 * z)
        by_cases hz : z = 0
        · subst hz; simp
        · rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hz)])
    rwa [hψg] at this
  have hPd : Differentiable ℂ P := fun w => by
    by_cases hw : w = 0
    · subst hw
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (univ_mem)).mp ⟨fun v hv => (hoff v hv.2).differentiableWithinAt, hPc.continuousAt⟩).differentiableAt univ_mem
    · exact hoff w hw
  obtain ⟨α, β, hα, hPq⟩ := quadratic_of_fold (P := P) (v := g) (w := ψ) hPd hgc hψ.1.1.continuous hgψ hψg fun u v => by
    rw [← fc_eq_fc_iff (c := x)]
    exact ⟨fun e => hH.1.1.injective e, fun e => congrArg H e⟩
  have hq : ∀ z, H (fc x z) = α * ψ z ^ 2 + β := fun z => by
    have := hPq (ψ z)
    rw [ψ0, zero_add] at this
    rw [← this]; show _ = H (fc x (g (ψ z))); rw [hgψ]
  have hβ : β = y := by
    have := hq 0
    rw [ψ0, fc_eq, zero_pow two_ne_zero, zero_add, hxy] at this
    simpa using this.symm
  obtain ⟨a, ha⟩ := IsSquare.exists_sq α (IsAlgClosed.exists_pow_nat_eq α two_pos |>.elim fun a h => ⟨a, by rw [← h, sq]⟩)
  have ha0 : a ≠ 0 := fun h => hα (by rw [ha, h, zero_pow two_ne_zero])
  refine ⟨fun z => a * ψ z + 0, ν, isQCAnalytic_affine hψ ha0 0, hνb, by simp [ψ0], fun z => ?_⟩
  show fc y (a * ψ z + 0) = H (fc x z)
  rw [hq, hβ, fc_eq, add_zero, mul_pow, ← ha]

/-- **The lift**, for the geometric definition with the same constant. -/
theorem exists_lift {x y : ℂ} {H : ℂ → ℂ} {Q : ℝ} (hH : IsQCGeometric H Q) (hxy : H x = y) : ∃ L : ℂ → ℂ, IsQCGeometric L Q ∧ L 0 = 0 ∧ ∀ z, fc y (L z) = H (fc x z) := by
  obtain ⟨b, hb, hb'⟩ := isQCAnalytic_of_isQCGeometric hH.1 hH
  obtain ⟨L, ν, h1, h2, h3, h4⟩ := exists_lift_analytic hb' hxy
  exact ⟨L, isQCGeometric_of_isQCAnalytic hH.1 (h2.trans hb) h1, h3, h4⟩

/-- The coefficient may be set to `0` on an open set where the map is holomorphic. -/
lemma exists_coeff_zero {h : ℂ → ℂ} {b : BeltramiCoeff} (hb : IsQCAnalytic h b) {W : Set ℂ} (hW : IsOpen W) (hh : DifferentiableOn ℂ h W) : ∃ b' : BeltramiCoeff, IsQCAnalytic h b' ∧ ∀ z ∈ W, b'.μ z = 0 := by
  have hle : ∀ z, ‖Wᶜ.indicator b.μ z‖ₑ ≤ ‖b.μ z‖ₑ := fun z => by
    by_cases hz : z ∈ Wᶜ
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; simp
  refine ⟨⟨Wᶜ.indicator b.μ, b.measurable.indicator hW.measurableSet.compl, (essSup_mono_ae (.of_forall hle)).trans_lt b.bound⟩, ⟨hb.1, hb.2.1, ?_⟩, fun z hz => indicator_of_notMem (not_not_intro hz) _⟩
  filter_upwards [hb.2.2] with z hz
  by_cases hzW : z ∈ W
  · have h1 : dzbar h z = 0 := by
      have h2 := ((hh z hzW).differentiableAt (hW.mem_nhds hzW)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
      refine (dz_of_hasFDerivAt (a := deriv h z) (b := 0) h2 fun v => ?_).2
      simp [mul_comm]
    show dzbar h z = Wᶜ.indicator b.μ z * dz h z
    rw [h1, indicator_of_notMem (not_not_intro hzW), zero_mul]
  · show dzbar h z = Wᶜ.indicator b.μ z * dz h z
    rw [indicator_of_mem hzW]; exact hz

/-- **Uniform extensions give a conjugacy.** -/
theorem qcConj_of_extensions {x y : ℂ} (hint : interior (K x) = ∅) {B : ℂ → ℂ} (hBd : DifferentiableOn ℂ B (K x)ᶜ) (hB : ∀ z ∉ K x, B (fc x z) = fc y (B z)) {Q : ℝ} (hQ : ∀ ε > 0, ∃ h : ℂ → ℂ, IsQCGeometric h Q ∧ ∀ z, ε ≤ green_function x z → h z = B z) : QcConj x y := by
  have hoff : ∀ {z}, z ∉ K x → 0 < green_function x z := fun {z} hz => lt_of_le_of_ne (green_function_nonneg x z) fun h => hz ((green_function_eq_zero_iff_mem_K x z).1 h.symm)
  choose h hh hhB using fun n : ℕ => hQ (1 / (n + 1)) (by positivity)
  have hQ1 : 1 ≤ Q := (hh 0).1
  -- two anchors
  obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q : ℂ, p ≠ q ∧ 1 ≤ green_function x p ∧ 1 ≤ green_function x q := by
    have hb := MLC.Waves.isBounded_sublevel (c := x) 1
    have h1 : ∃ p, 1 ≤ green_function x p := by
      by_contra hno; push Not at hno
      exact NormedSpace.unbounded_univ ℝ ℂ (hb.subset fun z _ => hno z)
    obtain ⟨p, hp⟩ := h1
    have h2 : ∃ q, q ≠ p ∧ 1 ≤ green_function x q := by
      by_contra hno; push Not at hno
      refine NormedSpace.unbounded_univ ℝ ℂ ((hb.union (Bornology.isBounded_singleton (x := p))).subset fun z _ => ?_)
      by_cases hz : z = p
      · exact .inr hz
      · exact .inl (hno z hz)
    obtain ⟨q, hq, hq'⟩ := h2
    exact ⟨p, q, hq.symm, hp, hq'⟩
  have h1n : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have hhp : ∀ n, h n p = B p := fun n => hhB n p ((h1n n).trans hp)
  have hhq : ∀ n, h n q = B q := fun n => hhB n q ((h1n n).trans hq)
  have hab : B p ≠ B q := fun e => hpq ((hh 0).2.1.isHomeomorph.injective (by rw [hhp, hhq, e]))
  obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric hh hpq hab hhp hhq
  -- the limit is `B` off the filled Julia set
  have hgB : ∀ z ∉ K x, g z = B z := fun z hz => by
    refine tendsto_nhds_unique ((tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ z)) (tendsto_const_nhds.congr' ?_)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hoff hz)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (hhB (φ n) z (le_trans ?_ hN.le)).symm
    exact one_div_le_one_div_of_le (by positivity) (by have := hn.trans (hφ.id_le n); have : (N : ℝ) ≤ φ n := by exact_mod_cast this
                                                       linarith)
  have hgc : Continuous g := hg.2.1.isHomeomorph.continuous
  have hKf : ∀ z ∉ K x, fc x z ∉ K x := fun z hz hz' => by
    have h1 := hoff hz
    have h2 := (green_function_eq_zero_iff_mem_K x _).2 hz'
    rw [green_function_functional_eq] at h2; linarith
  have hdense : Dense (K x)ᶜ := interior_eq_empty_iff_dense_compl.1 hint
  have hconj : ∀ z, g (fc x z) = fc y (g z) := by
    have hfc : ∀ a, Continuous (fc a) := fun a => by
      have : fc a = fun z => z ^ 2 + a := funext fun z => fc_eq a z
      rw [this]; fun_prop
    exact congrFun (Continuous.ext_on hdense (hgc.comp (hfc x)) ((hfc y).comp hgc) fun z hz => by
      show g (fc x z) = fc y (g z)
      rw [hgB _ (hKf z hz), hgB z hz, hB z hz])
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hQ1 hg
  -- holomorphic near infinity
  obtain ⟨R, hR⟩ := (MLC.Waves.isBounded_sublevel (c := x) 1).subset_closedBall 0
  have hsub : (closedBall (0 : ℂ) R)ᶜ ⊆ (K x)ᶜ := fun z hz hzK => hz (hR (by
    show green_function x z < 1
    rw [(green_function_eq_zero_iff_mem_K x z).2 hzK]; exact one_pos))
  obtain ⟨b', hb', hb0⟩ := exists_coeff_zero hb (W := (closedBall (0 : ℂ) R)ᶜ) isClosed_closedBall.isOpen_compl ((hBd.mono hsub).congr fun z hz => hgB z (hsub hz))
  exact ⟨g, b', R, hb', fun z hz => hb0 z (by rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hz), hconj⟩

/-- **Two lifts are equal up to the sign.** -/
lemma lift_unique {y : ℂ} {F L L' : ℂ → ℂ} (hL : Continuous L) (hLi : Function.Injective L) (h0 : L 0 = 0) (hL' : Continuous L') (h : ∀ z, fc y (L z) = F z) (h' : ∀ z, fc y (L' z) = F z) : L' = L ∨ L' = -L := by
  have hsq : ∀ z, L' z ^ 2 = L z ^ 2 := fun z => by
    have := (h' z).trans (h z).symm
    rwa [fc_eq, fc_eq, add_left_inj] at this
  have hne : ∀ z ∈ ({0}ᶜ : Set ℂ), L z ≠ 0 := fun z hz e => hz (hLi (e.trans h0.symm))
  have hc : IsPreconnected ({0}ᶜ : Set ℂ) := (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
  have h0' : L' 0 = 0 := by have := hsq 0; rw [h0, zero_pow two_ne_zero] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
  rcases hc.eq_or_eq_neg_of_sq_eq hL'.continuousOn hL.continuousOn (fun z _ => hsq z) (fun {z} hz => hne z hz) with e | e
  · refine .inl (funext fun z => ?_)
    by_cases hz : z = 0
    · rw [hz, h0, h0']
    · exact e hz
  · refine .inr (funext fun z => ?_)
    by_cases hz : z = 0
    · rw [hz, h0', Pi.neg_apply, h0, neg_zero]
    · exact e hz

/-- A lift that agrees with the conjugacy `B` far out agrees with it on a larger set. -/
theorem lift_eq {x y : ℂ} (hx : x ∈ MandelbrotSet) {B H L : ℂ → ℂ} (hBc : ContinuousOn B (K x)ᶜ) (hB : ∀ z ∉ K x, B (fc x z) = fc y (B z)) {Q s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hH : IsQCGeometric H Q) (hxy : H x = y) (hHB : ∀ z, s ≤ green_function x z → H z = B z)
    (hL : Continuous L) (hLH : ∀ z, fc y (L z) = H (fc x z)) (hLB : ∀ z, 1 ≤ green_function x z → L z = B z) : IsQCGeometric L Q ∧ ∀ z, s / 2 ≤ green_function x z → L z = B z := by
  obtain ⟨L₀, h1, h2, h3⟩ := exists_lift hH hxy
  have h1i := h1.2.1.isHomeomorph
  -- the lift is quasiconformal
  have hLQ : IsQCGeometric L Q ∧ (∀ z, z ≠ 0 → L z ≠ 0) := by
    have hne : ∀ z, z ≠ 0 → L₀ z ≠ 0 := fun z hz e => hz (h1i.injective (e.trans h2.symm))
    rcases lift_unique h1i.continuous h1i.injective h2 hL h3 hLH with e | e
    · rw [e]; exact ⟨h1, hne⟩
    · rw [e]
      refine ⟨?_, fun z hz => neg_ne_zero.2 (hne z hz)⟩
      obtain ⟨b, hb, hb'⟩ := isQCAnalytic_of_isQCGeometric h1.1 h1
      have h4 := isQCAnalytic_affine hb' (neg_ne_zero.2 one_ne_zero) 0
      have h5 : (fun z => -1 * L₀ z + 0) = -L₀ := funext fun z => by simp
      rw [h5] at h4
      exact isQCGeometric_of_isQCAnalytic h1.1 hb h4
  refine ⟨hLQ.1, ?_⟩
  have hs2 : 0 < s / 2 := by positivity
  set A : Set ℂ := {z | s / 2 ≤ green_function x z} with hA
  have hAK : A ⊆ (K x)ᶜ := fun z hz hzK => by
    have : s / 2 ≤ green_function x z := hz
    rw [(green_function_eq_zero_iff_mem_K x z).2 hzK] at this; linarith
  have hsq : ∀ z ∈ A, B z ^ 2 = L z ^ 2 := fun z hz => by
    have h4 : s ≤ green_function x (fc x z) := by
      have : s / 2 ≤ green_function x z := hz
      rw [green_function_functional_eq]; linarith
    have h5 := hLH z
    rw [hHB _ h4, hB z (hAK hz), fc_eq, fc_eq, add_left_inj] at h5
    exact h5.symm
  have hne : ∀ z ∈ A, L z ≠ 0 := fun z hz => hLQ.2 z fun e => hAK hz (e ▸ zero_mem_K hx)
  obtain ⟨p, hp⟩ : ∃ p, 1 ≤ green_function x p := by
    by_contra hno; push Not at hno
    exact NormedSpace.unbounded_univ ℝ ℂ ((MLC.Waves.isBounded_sublevel (c := x) 1).subset fun z _ => hno z)
  have hpA : p ∈ A := by show s / 2 ≤ green_function x p; linarith
  rcases (MLC.Waves.isPreconnected_superlevel hx hs2).eq_or_eq_neg_of_sq_eq (hBc.mono hAK) hL.continuousOn hsq (fun {z} hz => hne z hz) with e | e
  · exact fun z hz => (e hz).symm
  · exfalso
    have h6 := e hpA
    rw [Pi.neg_apply, ← hLB p hp] at h6
    exact hne p hpA (self_eq_neg.1 h6)

/-- **Conjugacy by lifting.** It is enough to have, with one constant `Q`, quasiconformal maps that agree with `B` on `{G ≥ 1}` and can be lifted `N` times, for every `N`. -/
theorem qcConj_of_lifts {x y : ℂ} (hx : x ∈ MandelbrotSet) (hint : interior (K x) = ∅) {B : ℂ → ℂ} (hBd : DifferentiableOn ℂ B (K x)ᶜ) (hB : ∀ z ∉ K x, B (fc x z) = fc y (B z)) {Q : ℝ}
    (hQ : ∀ N : ℕ, ∃ H : ℕ → ℂ → ℂ, IsQCGeometric (H 0) Q ∧ (∀ z, 1 ≤ green_function x z → H 0 z = B z) ∧ ∀ i < N, H i x = y ∧ Continuous (H (i + 1)) ∧ (∀ z, fc y (H (i + 1) z) = H i (fc x z)) ∧ ∀ z, 1 ≤ green_function x z → H (i + 1) z = B z) : QcConj x y := by
  refine qcConj_of_extensions hint hBd hB (Q := Q) fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨H, h1, h2, h3⟩ := hQ N
  have key : ∀ i ≤ N, IsQCGeometric (H i) Q ∧ ∀ z, (1 / 2 : ℝ) ^ i ≤ green_function x z → H i z = B z := fun i => by
    induction i with
    | zero => exact fun _ => ⟨h1, fun z hz => h2 z (by simpa using hz)⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2⟩ := ih (by omega)
      obtain ⟨b1, b2, b3, b4⟩ := h3 i (by omega)
      obtain ⟨c1, c2⟩ := lift_eq hx hBd.continuousOn hB (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) a1 b1 a2 b2 b3 b4
      exact ⟨c1, fun z hz => c2 z (by rw [pow_succ] at hz; linarith)⟩
  obtain ⟨a1, a2⟩ := key N le_rfl
  exact ⟨H N, a1, fun z hz => a2 z (hN.le.trans hz)⟩

end

end MLC.Qc

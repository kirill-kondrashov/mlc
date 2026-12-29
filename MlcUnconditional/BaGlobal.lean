import MlcUnconditional.BeurlingAhlfors
import MlcUnconditional.QcPiecewise
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# The extension of Beurling and Ahlfors as a homeomorphism of the plane

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on the strip. The theorem is that of Beurling and Ahlfors (1956); invariance of domain is from Tau Ceti. No code of Kurik, no result of Jaswal.

* `baExt_lt`: along the curves on which the real part of the extension is constant the imaginary part increases with the height; so the extension is injective.
* `isHomeomorph_of_proper`: a continuous injective proper map of the plane is a homeomorphism.
* **`exists_qc_extension`**: an `M`-quasisymmetric function of the line is the restriction of a quasiconformal map `baGlob u` of the plane that keeps the upper half plane and is `baExt u` there; the dilatation has a bound that depends on `M` only.
-/

open Set Filter Topology MeasureTheory Complex NoWanderingDomains
open scoped ComplexConjugate

namespace MLC.Qc

noncomputable section

variable {u : ℝ → ℝ} {M : ℝ}

/-- **Proper injective maps of the plane.** -/
theorem isHomeomorph_of_proper {f : ℂ → ℂ} (hf : Continuous f) (hi : Function.Injective f) (hp : ∀ R : ℝ, ∃ C : ℝ, ∀ z, ‖f z‖ ≤ R → ‖z‖ ≤ C) : IsHomeomorph f := by
  have ho : IsOpenMap f := fun U hU => IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (M := ℂ) (N := ℂ) hU hf.continuousOn hi.injOn rfl
  refine ⟨hf, ho, hi, ?_⟩
  -- the image is open and closed
  have hcl : IsClosed (range f) := by
    refine isClosed_of_closure_subset fun w hw => ?_
    obtain ⟨s, hs, hsw⟩ := mem_closure_iff_seq_limit.1 hw
    choose z hz using hs
    obtain ⟨R, hR⟩ := hsw.norm.bddAbove_range
    obtain ⟨C, hC⟩ := hp R
    have hzC : ∀ n, z n ∈ Metric.closedBall (0 : ℂ) C := fun n => by
      rw [mem_closedBall_zero_iff]
      exact hC _ (by rw [hz]; exact hR ⟨n, rfl⟩)
    obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_closedBall (0 : ℂ) C).tendsto_subseq hzC
    refine ⟨a, tendsto_nhds_unique ((hf.tendsto a).comp ha) ?_⟩
    have := hsw.comp hφ.tendsto_atTop
    refine this.congr fun n => ?_
    simp [hz]
  have := IsClopen.eq_univ ⟨hcl, ho.isOpen_range⟩ (range_nonempty f)
  exact range_eq_univ.1 this

/-- Means over intervals that are shifted to the right are larger. -/
lemma mean_lt (hu : Continuous u) (hm : StrictMono u) {x t x' t' : ℝ} (ht : t ≠ 0) (ht' : t' ≠ 0) (h0 : x ≤ x') (h1 : x + t ≤ x' + t') (hne : x < x' ∨ x + t < x' + t') : mean u x t < mean u x' t' := by
  rw [mean_eq hu x ht, mean_eq hu x' ht']
  have c1 : Continuous fun s : ℝ => u (x + t * s) := hu.comp (by fun_prop)
  have c2 : Continuous fun s : ℝ => u (x' + t' * s) := hu.comp (by fun_prop)
  have key : ∀ s ∈ Icc (0 : ℝ) 1, x + t * s ≤ x' + t' * s := fun s hs => by nlinarith [hs.1, hs.2]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos c1.continuousOn c2.continuousOn (fun s hs => hm.monotone (key s ⟨hs.1.le, hs.2⟩)) ?_
  rcases hne with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, hm (by simpa using h)⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hm (by simpa using h)⟩

/-- **Along a curve of constant real part the imaginary part increases with the height.** -/
theorem baExt_lt (h : QuasiSym u M) {z z' : ℂ} (hz : 0 < z.im) (hzz : z.im < z'.im) (hre : (baExt u z).re = (baExt u z').re) : (baExt u z).im < (baExt u z').im := by
  have hz' : 0 < z'.im := hz.trans hzz
  have r1 : ∀ w : ℂ, (baExt u w).re = (mean u w.re w.im + mean u w.re (-w.im)) / 2 := fun w => by simp [baExt]
  have r2 : ∀ w : ℂ, (baExt u w).im = (mean u w.re w.im - mean u w.re (-w.im)) / 2 := fun w => by simp [baExt]
  rw [r1, r1] at hre
  rw [r2, r2]
  rcases le_total z.re z'.re with h1 | h1
  · have := mean_lt h.cont h.mono hz.ne' hz'.ne' h1 (by linarith) (.inr (by linarith))
    linarith
  · have h2 := mean_lt h.cont h.mono (x := z'.re) (t := -z'.im) (x' := z.re) (t' := -z.im) (by linarith) (by linarith) h1 (by linarith) (.inr (by linarith))
    linarith

/-- The extension is injective in the upper half plane. -/
theorem baExt_injOn (h : QuasiSym u M) : InjOn (baExt u) {z | 0 < z.im} := by
  intro z hz z' hz' e
  have hre := congrArg Complex.re e
  have him := congrArg Complex.im e
  rcases lt_trichotomy z.im z'.im with h1 | h1 | h1
  · exact absurd him (baExt_lt h hz h1 hre).ne
  · have r1 : ∀ w : ℂ, (baExt u w).re = (mean u w.re w.im + mean u w.re (-w.im)) / 2 := fun w => by simp [baExt]
    rw [r1, r1] at hre
    have hz0 : 0 < z.im := hz
    rcases lt_trichotomy z.re z'.re with h2 | h2 | h2
    · have a1 := mean_lt h.cont h.mono (t := z.im) (t' := z'.im) hz0.ne' (h1 ▸ hz0.ne') h2.le (by linarith) (.inl h2)
      have a2 := mean_lt h.cont h.mono (t := -z.im) (t' := -z'.im) (by linarith) (by linarith) h2.le (by linarith) (.inl h2)
      linarith
    · exact Complex.ext h2 h1
    · have a1 := mean_lt h.cont h.mono (t := z'.im) (t' := z.im) (h1 ▸ hz0.ne') hz0.ne' h2.le (by linarith) (.inl h2)
      have a2 := mean_lt h.cont h.mono (t := -z'.im) (t' := -z.im) (by linarith) (by linarith) h2.le (by linarith) (.inl h2)
      linarith
  · exact absurd him (baExt_lt h hz' h1 hre.symm).ne'

lemma QuasiSym.pos (h : QuasiSym u M) : 0 < M := by
  have h1 := h.le 0 1 one_pos
  have h2 := h.mono (show (0 : ℝ) < 0 + 1 by norm_num)
  have h3 := h.mono (show (0 : ℝ) - 1 < 0 by norm_num)
  by_contra hno; nlinarith

/-- Quasisymmetric functions are not bounded above. -/
lemma QuasiSym.tendsto_atTop (h : QuasiSym u M) : Tendsto u atTop atTop := by
  have hM := h.pos
  set r : ℝ := 1 + 1 / M with hr
  have hr1 : 1 < r := by rw [hr]; have : 0 < 1 / M := by positivity
                         linarith
  have h1 : 0 < u 1 - u 0 := sub_pos.2 (h.mono one_pos)
  have key : ∀ n : ℕ, r ^ n * (u 1 - u 0) ≤ u (2 ^ n) - u 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := h.ge (2 ^ n) (2 ^ n) (by positivity)
      rw [sub_self, ← two_mul, ← pow_succ'] at h2
      have h3 : (u (2 ^ n) - u 0) / M ≤ u (2 ^ (n + 1)) - u (2 ^ n) := by rw [div_le_iff₀ hM]; linarith
      have h4 : r ^ (n + 1) * (u 1 - u 0) = r * (r ^ n * (u 1 - u 0)) := by ring
      have h5 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ r)
      have h6 : r * (u (2 ^ n) - u 0) = (u (2 ^ n) - u 0) + (u (2 ^ n) - u 0) / M := by rw [hr]; ring
      linarith
  refine tendsto_atTop_atTop_of_monotone h.mono.monotone fun b => ?_
  have h2 : Tendsto (fun n : ℕ => r ^ n * (u 1 - u 0)) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt hr1).atTop_mul_const h1
  obtain ⟨n, hn⟩ := (h2.eventually_ge_atTop (b - u 0)).exists
  exact ⟨2 ^ n, by linarith [key n]⟩

lemma QuasiSym.tendsto_atBot (h : QuasiSym u M) : Tendsto u atBot atBot := by
  have h1 := h.reflect.tendsto_atTop
  have h2 : Tendsto (fun x => -(-u (- -x))) atBot atBot := tendsto_neg_atTop_atBot.comp (h1.comp tendsto_neg_atBot_atTop)
  simpa using h2

/-- The extension to the plane. -/
def baGlob (u : ℝ → ℝ) (z : ℂ) : ℂ := if 0 < z.im then baExt u z else if z.im = 0 then (u z.re : ℂ) else conj (baExt u (conj z))

lemma baGlob_pos {z : ℂ} (hz : 0 < z.im) : baGlob u z = baExt u z := if_pos hz

lemma baGlob_zero {z : ℂ} (hz : z.im = 0) : baGlob u z = u z.re := by rw [baGlob, if_neg (by rw [hz]; exact lt_irrefl _), if_pos hz]

lemma baGlob_neg {z : ℂ} (hz : z.im < 0) : baGlob u z = conj (baExt u (conj z)) := by rw [baGlob, if_neg (not_lt.2 hz.le), if_neg hz.ne]

lemma baGlob_conj (z : ℂ) : baGlob u (conj z) = conj (baGlob u z) := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [baGlob_neg h, baGlob_pos (by rw [conj_im]; linarith), conj_conj]
  · rw [baGlob_zero h, baGlob_zero (by rw [conj_im, h, neg_zero]), conj_re, conj_ofReal]
  · rw [baGlob_pos h, baGlob_neg (by rw [conj_im]; linarith), conj_conj]

lemma continuous_baGlob (h : QuasiSym u M) : Continuous (baGlob u) := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have cp : ∀ z : ℂ, 0 < z.im → ContinuousAt (baGlob u) z := fun z hz => ((hasFDerivAt_baExt h.cont hz).continuousAt).congr (by filter_upwards [hU.mem_nhds hz] with w hw using (baGlob_pos hw).symm)
  have cc : ∀ z : ℂ, ContinuousAt (baGlob u) (conj z) → ContinuousAt (baGlob u) z := fun z hz => by
    have h1 : ContinuousAt (fun w => conj (baGlob u (conj w))) z := continuous_conj.continuousAt.comp (ContinuousAt.comp (f := conj) hz continuous_conj.continuousAt)
    refine h1.congr (.of_forall fun w => ?_)
    show conj (baGlob u (conj w)) = baGlob u w
    rw [baGlob_conj, conj_conj]
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · exact cc z (cp _ (by rw [conj_im]; linarith))
  · -- a point of the line
    have hzx : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hz])
    have l1 := tendsto_baExt h z.re
    rw [← hzx] at l1
    show Tendsto (baGlob u) (𝓝 z) (𝓝 (baGlob u z))
    rw [baGlob_zero hz]
    have hcover : (𝓝 z) = 𝓝[{w | 0 < w.im}] z ⊔ (𝓝[{w | w.im = 0}] z ⊔ 𝓝[{w | w.im < 0}] z) := by
      rw [← nhdsWithin_union, ← nhdsWithin_union, ← nhdsWithin_univ]
      congr 1
      ext w; simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
      rcases lt_trichotomy w.im 0 with h | h | h <;> tauto
    rw [hcover]
    refine Tendsto.sup ?_ (Tendsto.sup ?_ ?_)
    · refine l1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (baGlob_pos hw).symm
    · have l2 : Tendsto (fun w : ℂ => ((u w.re : ℝ) : ℂ)) (𝓝[{w | w.im = 0}] z) (𝓝 (u z.re : ℂ)) := (continuous_ofReal.comp (h.cont.comp continuous_re)).continuousAt.continuousWithinAt
      refine l2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (baGlob_zero hw).symm
    · have hzc : conj z = z := by rw [hzx, conj_ofReal]
      have l3 : Tendsto conj (𝓝[{w : ℂ | w.im < 0}] z) (𝓝[{w | 0 < w.im}] z) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (continuous_conj.tendsto z).mono_left (nhdsWithin_le_nhds (s := {w : ℂ | w.im < 0}))
          rwa [hzc] at this
        · filter_upwards [self_mem_nhdsWithin] with w hw
          show 0 < (conj w).im
          rw [conj_im]; have : w.im < 0 := hw; linarith
      have l4 := (continuous_conj.tendsto _).comp (l1.comp l3)
      rw [conj_ofReal] at l4
      refine l4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (baGlob_neg hw).symm
  · exact cp z hz

lemma baGlob_im_pos (h : QuasiSym u M) {z : ℂ} : 0 < (baGlob u z).im ↔ 0 < z.im := by
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · rw [baGlob_neg hz, conj_im]
    have := baExt_im_pos h (z := conj z) (by rw [conj_im]; linarith)
    constructor <;> intro <;> linarith
  · rw [baGlob_zero hz, ofReal_im, hz]
  · rw [baGlob_pos hz]; exact ⟨fun _ => hz, fun _ => baExt_im_pos h hz⟩

lemma injective_baGlob (h : QuasiSym u M) : Function.Injective (baGlob u) := by
  have hc : ∀ z, 0 < (baGlob u (conj z)).im ↔ z.im < 0 := fun z => by rw [baGlob_im_pos h, conj_im]; constructor <;> intro <;> linarith
  intro z w e
  have e' : baGlob u (conj z) = baGlob u (conj w) := by rw [baGlob_conj, baGlob_conj, e]
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have hw : w.im < 0 := by rw [← hc, ← e', hc]; exact hz
    have hz' : 0 < (conj z).im := by rw [conj_im]; linarith
    have hw' : 0 < (conj w).im := by rw [conj_im]; linarith
    rw [baGlob_pos hz', baGlob_pos hw'] at e'
    exact (starRingEnd ℂ).injective (baExt_injOn h hz' hw' e')
  · have hw : w.im = 0 := by
      rcases lt_trichotomy w.im 0 with h1 | h1 | h1
      · rw [← hc, ← e', hc] at h1; linarith
      · exact h1
      · rw [← baGlob_im_pos h, ← e, baGlob_im_pos h] at h1; linarith
    rw [baGlob_zero hz, baGlob_zero hw] at e
    exact Complex.ext (h.mono.injective (ofReal_injective e)) (hz.trans hw.symm)
  · have hw : 0 < w.im := by rw [← baGlob_im_pos h, ← e, baGlob_im_pos h]; exact hz
    rw [baGlob_pos hz, baGlob_pos hw] at e
    exact baExt_injOn h hz hw e

lemma proper_baGlob (h : QuasiSym u M) (R : ℝ) : ∃ C : ℝ, ∀ z, ‖baGlob u z‖ ≤ R → ‖z‖ ≤ C := by
  have hM := h.pos
  set η : ℝ := 1 / (2 * (1 + M)) with hη
  have hη0 : 0 < η := by positivity
  set T : ℝ := 2 * |R| + 4 * |R| / η with hT
  have hT0 : 0 ≤ 4 * |R| / η := by positivity
  obtain ⟨a, ha⟩ := (h.tendsto_atBot.eventually_lt_atBot (-T)).exists
  obtain ⟨b, hb⟩ := (h.tendsto_atTop.eventually_gt_atTop T).exists
  -- a point with value in `[-T, T]` is between `a` and `b`
  have hbd : ∀ y, |u y| ≤ T → a ≤ y ∧ y ≤ b := fun y hy => by
    rw [abs_le] at hy
    constructor
    · by_contra hno; linarith [h.mono (not_le.1 hno)]
    · by_contra hno; linarith [h.mono (not_le.1 hno)]
  -- the upper half plane
  have up : ∀ z : ℂ, 0 < z.im → ‖baExt u z‖ ≤ R → ‖z‖ ≤ 2 * (|a| + |b|) := fun z hz hR => by
    have hR' : ‖baExt u z‖ ≤ |R| := hR.trans (le_abs_self R)
    have r1 : (baExt u z).re = (mean u z.re z.im + mean u z.re (-z.im)) / 2 := by simp [baExt]
    have r2 : (baExt u z).im = (mean u z.re z.im - mean u z.re (-z.im)) / 2 := by simp [baExt]
    have q1 := abs_le.1 ((abs_re_le_norm (baExt u z)).trans hR')
    have q2 := abs_le.1 ((abs_im_le_norm (baExt u z)).trans hR')
    rw [r1] at q1; rw [r2] at q2
    obtain ⟨m1, m2⟩ := h.mean_right z.re hz
    obtain ⟨l1, l2⟩ := h.mean_left z.re hz
    have g1 : 0 < u (z.re + z.im) - u z.re := sub_pos.2 (h.mono (by linarith))
    have g2 : 0 < u z.re - u (z.re - z.im) := sub_pos.2 (h.mono (by linarith))
    have p1 := mul_pos hη0 g1
    have p2 := mul_pos hη0 g2
    have ux1 : u z.re ≤ 2 * |R| := by linarith [q1.2, q2.2]
    have ux2 : -(2 * |R|) ≤ u z.re := by linarith [q1.1, q2.2]
    have uy : u (z.re + z.im) ≤ T := by
      have h3 : u (z.re + z.im) - u z.re ≤ 4 * |R| / η := by rw [le_div_iff₀ hη0]; linarith [q1.2, q2.2]
      rw [hT]; linarith
    have k1 := hbd z.re (by rw [abs_le, hT]; constructor <;> linarith)
    have k2 := hbd (z.re + z.im) (by rw [abs_le]; constructor <;> linarith)
    have n1 := Complex.norm_le_abs_re_add_abs_im z
    have n2 : |z.re| ≤ |a| + |b| := by rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b, le_abs_self a, neg_abs_le b]
    have n3 : |z.im| ≤ |a| + |b| := by rw [abs_of_pos hz]; linarith [neg_abs_le a, le_abs_self b]
    linarith
  refine ⟨2 * (|a| + |b|), fun z hz => ?_⟩
  rcases lt_trichotomy z.im 0 with h1 | h1 | h1
  · rw [baGlob_neg h1, RCLike.norm_conj] at hz
    have := up (conj z) (by rw [conj_im]; linarith) hz
    rwa [RCLike.norm_conj] at this
  · rw [baGlob_zero h1, norm_real, Real.norm_eq_abs] at hz
    have h2 : |u z.re| ≤ T := by rw [hT]; linarith [le_abs_self R, abs_nonneg R]
    have k1 := hbd _ h2
    have n1 := Complex.norm_le_abs_re_add_abs_im z
    rw [h1, abs_zero] at n1
    have n2 : |z.re| ≤ |a| + |b| := by rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b, le_abs_self a, neg_abs_le b]
    linarith [abs_nonneg a, abs_nonneg b]
  · rw [baGlob_pos h1] at hz; exact up z h1 hz

/-- The Wirtinger derivatives after conjugation on both sides. -/
lemma dz_conj_conj {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (conj z)) : DifferentiableAt ℝ (fun w => conj (F (conj w))) z ∧ dz (fun w => conj (F (conj w))) z = conj (dz F (conj z)) ∧ dzbar (fun w => conj (F (conj w))) z = conj (dzbar F (conj z)) := by
  have h1 : HasFDerivAt (conj : ℂ → ℂ) (conjCLE : ℂ →L[ℝ] ℂ) z := conjCLE.hasFDerivAt
  have h2 : HasFDerivAt (fun w => F (conj w)) _ z := HasFDerivAt.comp (g := F) (f := conj) z hF.hasFDerivAt h1
  have h3 : HasFDerivAt (fun w => conj (F (conj w))) _ z := HasFDerivAt.comp (g := conj) (f := fun w => F (conj w)) z (conjCLE.hasFDerivAt (x := F (conj z))) h2
  refine ⟨h3.differentiableAt, dz_of_hasFDerivAt h3 fun v => ?_⟩
  show conj (fderiv ℝ F (conj z) (conj v)) = _
  rw [fderiv_apply_eq, map_add, map_mul, map_mul, conj_conj]

/-- The dilatation of the extension off the real line. -/
theorem baGlob_dilatation (M : ℝ) : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ u : ℝ → ℝ, QuasiSym u M → ∀ z : ℂ, z.im ≠ 0 → DifferentiableAt ℝ (baGlob u) z ∧ dz (baGlob u) z ≠ 0 ∧ ‖dzbar (baGlob u) z‖ ≤ k * ‖dz (baGlob u) z‖ := by
  obtain ⟨k, hk0, hk1, hk⟩ := baExt_dilatation M
  refine ⟨k, hk0, hk1, fun u h z hz0 => ?_⟩
  rcases lt_or_gt_of_ne hz0 with h1 | h1
  · have hzc : 0 < (conj z).im := by rw [conj_im]; linarith
    obtain ⟨a1, a2, a3⟩ := hk u h (conj z) hzc
    obtain ⟨b1, b2, b3⟩ := dz_conj_conj a1
    have he : baGlob u =ᶠ[𝓝 z] fun w => conj (baExt u (conj w)) := by
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h1] with w hw using baGlob_neg hw
    have e1 : dz (baGlob u) z = conj (dz (baExt u) (conj z)) := by rw [← b2, dz, dz, he.fderiv_eq]
    have e2 : dzbar (baGlob u) z = conj (dzbar (baExt u) (conj z)) := by rw [← b3, dzbar, dzbar, he.fderiv_eq]
    refine ⟨b1.congr_of_eventuallyEq he, ?_, ?_⟩
    · rw [e1]; exact (map_ne_zero _).2 a2
    · rw [e1, e2, RCLike.norm_conj, RCLike.norm_conj]; exact a3
  · obtain ⟨a1, a2, a3⟩ := hk u h z h1
    have he : baGlob u =ᶠ[𝓝 z] baExt u := by
      filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℂ => (0 : ℝ)) continuous_im).mem_nhds h1] with w hw using baGlob_pos hw
    have e1 : dz (baGlob u) z = dz (baExt u) z := by rw [dz, dz, he.fderiv_eq]
    have e2 : dzbar (baGlob u) z = dzbar (baExt u) z := by rw [dzbar, dzbar, he.fderiv_eq]
    exact ⟨a1.congr_of_eventuallyEq he, by rwa [e1], by rwa [e1, e2]⟩

/-- **The theorem of Beurling and Ahlfors**: a quasisymmetric function of the line extends to a quasiconformal map of the plane, with a constant that depends on the constant of quasisymmetry only. -/
theorem exists_qc_extension (M : ℝ) : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ u : ℝ → ℝ, QuasiSym u M → ∃ b : BeltramiCoeff, IsQCAnalytic (baGlob u) b ∧ b.normInf ≤ k := by
  obtain ⟨k, hk0, hk1, hk⟩ := baGlob_dilatation M
  exact ⟨k, hk0, hk1, fun u h => isQCAnalytic_of_off_lines (isHomeomorph_of_proper (continuous_baGlob h) (injective_baGlob h) (proper_baGlob h)) (finite_singleton (0 : ℝ)) hk0 hk1 fun z hz => hk u h z hz⟩

end

end MLC.Qc

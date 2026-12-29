import MlcUnconditional.BaGlobal

/-!
# From the extension of Beurling and Ahlfors to horizontal lines

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on the strip. No code of Kurik, no result of Jaswal.

* `flat u ε l m`: the extension of `u` below the height `ε`; above the height `2 ε` it maps horizontal lines to horizontal lines, with the first component `mid u ε`, the mean of `u` over intervals of length `2 ε`; between these heights the second component is linear in the height.
* **`flat_qc`**: it is a quasiconformal map of the plane, with a constant that depends on the constant of quasisymmetry, on `ε`, `l`, `m` and on bounds of the increments of `u` over intervals of length `2 ε` only.
-/

open Set Filter Topology MeasureTheory Complex NoWanderingDomains
open scoped ComplexConjugate

namespace MLC.Qc

noncomputable section

variable {u : ℝ → ℝ} {M ε l m p₁ p₂ : ℝ}

/-- The mean over `[x - ε, x + ε]`. -/
def mid (u : ℝ → ℝ) (ε x : ℝ) : ℝ := (mean u x ε + mean u x (-ε)) / 2

/-- The height of the extension over `x` at the height `ε`. -/
def hgt (u : ℝ → ℝ) (ε x : ℝ) : ℝ := (mean u x ε - mean u x (-ε)) / 2

lemma hasDerivAt_mean (hu : Continuous u) (x : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (fun x => mean u x t) ((u (x + t) - u x) / t) x := by
  have h1 : HasDerivAt (fun x => prim u (x + t)) (u (x + t)) x := (hasDerivAt_prim hu (x + t)).comp_add_const x t
  have h2 := (h1.sub (hasDerivAt_prim hu x)).div_const t
  refine h2.congr_of_eventuallyEq (.of_forall fun y => ?_)
  unfold mean; rfl

lemma hasDerivAt_mid (hu : Continuous u) (x : ℝ) (hε : 0 < ε) : HasDerivAt (mid u ε) ((u (x + ε) - u (x - ε)) / (2 * ε)) x := by
  refine (((hasDerivAt_mean hu x hε.ne').add (hasDerivAt_mean hu x (neg_ne_zero.2 hε.ne'))).div_const 2).congr_deriv ?_
  rw [← sub_eq_add_neg]; field_simp; ring

lemma hasDerivAt_hgt (hu : Continuous u) (x : ℝ) (hε : 0 < ε) : HasDerivAt (hgt u ε) ((u (x + ε) + u (x - ε) - 2 * u x) / (2 * ε)) x := by
  refine (((hasDerivAt_mean hu x hε.ne').sub (hasDerivAt_mean hu x (neg_ne_zero.2 hε.ne'))).div_const 2).congr_deriv ?_
  rw [← sub_eq_add_neg]; field_simp; ring

lemma mid_mem (h : QuasiSym u M) (hε : 0 < ε) (x : ℝ) : u (x - ε) ≤ mid u ε x ∧ mid u ε x ≤ u (x + ε) := by
  obtain ⟨a, b, c, d⟩ := mean_mem h.cont h.mono.monotone x hε
  have h1 := h.mono (show x - ε < x by linarith)
  have h2 := h.mono (show x < x + ε by linarith)
  unfold mid; constructor <;> linarith

lemma strictMono_mid (h : QuasiSym u M) (hε : 0 < ε) : StrictMono (mid u ε) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(hasDerivAt_mid h.cont x hε).deriv]
  exact div_pos (sub_pos.2 (h.mono (by linarith))) (by linarith)

lemma hgt_pos (h : QuasiSym u M) (hε : 0 < ε) (x : ℝ) : 0 < hgt u ε x := by
  have h1 := baExt_im_pos h (z := (⟨x, ε⟩ : ℂ)) hε
  have e : (baExt u ⟨x, ε⟩).im = hgt u ε x := by simp [baExt, hgt]
  rwa [e] at h1

lemma hgt_le (h : QuasiSym u M) (hε : 0 < ε) (x : ℝ) : hgt u ε x ≤ (u (x + ε) - u (x - ε)) / 2 := by
  obtain ⟨a, b, c, d⟩ := mean_mem h.cont h.mono.monotone x hε
  unfold hgt; linarith

/-- The second component above the height `ε`. -/
def lift' (u : ℝ → ℝ) (ε l m : ℝ) (z : ℂ) : ℝ := if z.im ≤ 2 * ε then hgt u ε z.re + (z.im - ε) / ε * (l - hgt u ε z.re) else l + m * (z.im - 2 * ε)

/-- **The straightened extension.** -/
def flat (u : ℝ → ℝ) (ε l m : ℝ) (z : ℂ) : ℂ := if z.im ≤ ε then baGlob u z else (mid u ε z.re : ℂ) + (lift' u ε l m z : ℂ) * I

lemma flat_low {z : ℂ} (hz : z.im ≤ ε) : flat u ε l m z = baGlob u z := ite_eq_left hz

lemma flat_high {z : ℂ} (hz : ε < z.im) : flat u ε l m z = (mid u ε z.re : ℂ) + (lift' u ε l m z : ℂ) * I := ite_eq_right (not_le.2 hz)

lemma flat_top (hε : 0 < ε) {z : ℂ} (hz : 2 * ε ≤ z.im) : flat u ε l m z = (mid u ε z.re : ℂ) + ((l + m * (z.im - 2 * ε) : ℝ) : ℂ) * I := by
  rw [flat_high (by linarith), lift']
  split_ifs with h
  · have e : z.im = 2 * ε := le_antisymm h hz
    rw [e]; congr 3
    have : (2 * ε - ε) / ε = 1 := by field_simp; ring
    rw [this]; ring
  · rfl

lemma baGlob_line (hε : 0 < ε) (x : ℝ) : baGlob u ⟨x, ε⟩ = (mid u ε x : ℂ) + (hgt u ε x : ℂ) * I := by rw [baGlob_pos (z := ⟨x, ε⟩) hε]; rfl

lemma lift'_line (hε : 0 < ε) {z : ℂ} (hz : z.im = ε) : lift' u ε l m z = hgt u ε z.re := by
  rw [lift', ite_eq_left (by linarith), hz, sub_self, zero_div, zero_mul, add_zero]

lemma lift'_top (hε : 0 < ε) {z : ℂ} (hz : z.im = 2 * ε) : hgt u ε z.re + (z.im - ε) / ε * (l - hgt u ε z.re) = l + m * (z.im - 2 * ε) := by
  rw [hz]; field_simp; ring

/-- The second component increases with the height. -/
lemma lift'_lt (hε : 0 < ε) (hm : 0 < m) (hl : ∀ x, hgt u ε x < l) {x s t : ℝ} (hs : ε ≤ s) (hst : s < t) : lift' u ε l m ⟨x, s⟩ < lift' u ε l m ⟨x, t⟩ := by
  have hd := sub_pos.2 (hl x)
  unfold lift'
  dsimp only
  split_ifs with h1 h2 h2
  · have : (s - ε) / ε < (t - ε) / ε := div_lt_div_of_pos_right (by linarith) hε
    nlinarith
  · have h3 : (s - ε) / ε ≤ 1 := by rw [div_le_one hε]; linarith
    have h4 : 0 < m * (t - 2 * ε) := mul_pos hm (by linarith)
    nlinarith
  · linarith
  · nlinarith

lemma continuous_flat (h : QuasiSym u M) (hε : 0 < ε) : Continuous (flat u ε l m) := by
  have cm : Continuous (mid u ε) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_mid h.cont x hε).continuousAt
  have ch : Continuous (hgt u ε) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_hgt h.cont x hε).continuousAt
  have c1 : Continuous (lift' u ε l m) := by
    refine Continuous.if_le ?_ (by fun_prop) continuous_im continuous_const fun z hz => lift'_top hε hz
    have := ch.comp continuous_re
    have e : (fun z : ℂ => hgt u ε z.re + (z.im - ε) / ε * (l - hgt u ε z.re)) = fun z : ℂ => (hgt u ε ∘ re) z + (z.im - ε) / ε * (l - (hgt u ε ∘ re) z) := rfl
    rw [e]; fun_prop
  refine Continuous.if_le (continuous_baGlob h) ?_ continuous_im continuous_const fun z hz => ?_
  · exact (continuous_ofReal.comp (cm.comp continuous_re)).add ((continuous_ofReal.comp c1).mul continuous_const)
  · have e : z = ⟨z.re, ε⟩ := Complex.ext rfl hz
    rw [lift'_line hε hz]
    conv_lhs => rw [e]
    exact baGlob_line hε z.re

lemma flat_re_im (z : ℂ) (hz : ε < z.im) : (flat u ε l m z).re = mid u ε z.re ∧ (flat u ε l m z).im = lift' u ε l m z := by
  rw [flat_high hz]; simp

lemma injective_flat (h : QuasiSym u M) (hε : 0 < ε) (hm : 0 < m) (hl : ∀ x, hgt u ε x < l) : Function.Injective (flat u ε l m) := by
  -- a point below and a point above the line
  have key : ∀ z w : ℂ, z.im ≤ ε → ε < w.im → flat u ε l m z ≠ flat u ε l m w := fun z w hz hw e => by
    obtain ⟨r1, r2⟩ := flat_re_im (u := u) (l := l) (m := m) w hw
    rw [← e, flat_low hz] at r1 r2
    have h1 : hgt u ε w.re < lift' u ε l m w := by
      have := lift'_lt (u := u) (l := l) (m := m) hε hm hl (x := w.re) le_rfl hw
      rwa [lift'_line hε rfl] at this
    have h0 := hgt_pos h hε w.re
    have b1 : (baGlob u ⟨w.re, ε⟩).re = mid u ε w.re := by rw [baGlob_line hε]; simp
    have b2 : (baGlob u ⟨w.re, ε⟩).im = hgt u ε w.re := by rw [baGlob_line hε]; simp
    have hz0 : 0 < z.im := (baGlob_im_pos h).1 (by rw [r2]; linarith)
    rcases hz.lt_or_eq with h2 | h2
    · have h3 := baExt_lt h (z := z) (z' := ⟨w.re, ε⟩) hz0 h2 (by rw [← baGlob_pos hz0, ← baGlob_pos (z := (⟨w.re, ε⟩ : ℂ)) hε, r1, b1])
      rw [← baGlob_pos hz0, ← baGlob_pos (z := (⟨w.re, ε⟩ : ℂ)) hε, r2, b2] at h3
      linarith
    · have e1 : z = ⟨z.re, ε⟩ := Complex.ext rfl h2
      rw [e1, baGlob_line hε] at r1 r2
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] at r1 r2
      rw [(strictMono_mid h hε).injective r1] at r2
      linarith
  intro z w e
  rcases le_or_gt z.im ε with hz | hz <;> rcases le_or_gt w.im ε with hw | hw
  · rw [flat_low hz, flat_low hw] at e; exact injective_baGlob h e
  · exact absurd e (key z w hz hw)
  · exact absurd e.symm (key w z hw hz)
  · obtain ⟨a1, a2⟩ := flat_re_im (u := u) (l := l) (m := m) z hz
    obtain ⟨b1, b2⟩ := flat_re_im (u := u) (l := l) (m := m) w hw
    rw [e, b1] at a1; rw [e, b2] at a2
    have hx := (strictMono_mid h hε).injective a1
    refine Complex.ext hx.symm ?_
    rcases lt_trichotomy z.im w.im with h1 | h1 | h1
    · have := lift'_lt (u := u) (l := l) (m := m) hε hm hl (x := z.re) hz.le h1
      have e1 : (⟨z.re, w.im⟩ : ℂ) = w := Complex.ext hx.symm rfl
      rw [e1] at this; exact absurd a2 (ne_of_gt this)
    · exact h1
    · have := lift'_lt (u := u) (l := l) (m := m) hε hm hl (x := w.re) hw.le h1
      have e1 : (⟨w.re, z.im⟩ : ℂ) = z := Complex.ext hx rfl
      rw [e1] at this; exact absurd a2 (ne_of_lt this)

lemma proper_flat (h : QuasiSym u M) (hε : 0 < ε) (hm : 0 < m) (hl0 : 0 < l) (R : ℝ) : ∃ C : ℝ, ∀ z, ‖flat u ε l m z‖ ≤ R → ‖z‖ ≤ C := by
  obtain ⟨C₁, h1⟩ := proper_baGlob h R
  obtain ⟨a, ha⟩ := (h.tendsto_atBot.eventually_lt_atBot (-R)).exists
  obtain ⟨b, hb⟩ := (h.tendsto_atTop.eventually_gt_atTop R).exists
  refine ⟨max C₁ ((|a| + |b| + ε) + (2 * ε + |R| / m)), fun z hz => ?_⟩
  rcases le_or_gt z.im ε with h2 | h2
  · rw [flat_low h2] at hz; exact (h1 z hz).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  obtain ⟨a1, a2⟩ := flat_re_im (u := u) (l := l) (m := m) z h2
  have q1 := abs_le.1 ((abs_re_le_norm _).trans hz)
  have q2 := abs_le.1 ((abs_im_le_norm _).trans hz)
  rw [a1] at q1; rw [a2] at q2
  obtain ⟨m1, m2⟩ := mid_mem h hε z.re
  have n1 : a ≤ z.re + ε := by by_contra hno; linarith [h.mono (not_le.1 hno)]
  have n2 : z.re - ε ≤ b := by by_contra hno; linarith [h.mono (not_le.1 hno)]
  have n3 : |z.re| ≤ |a| + |b| + ε := by rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have n4 : |z.im| ≤ 2 * ε + |R| / m := by
    rw [abs_of_pos (by linarith)]
    have h3 : 0 ≤ |R| / m := by positivity
    unfold lift' at q2
    split_ifs at q2 with h4
    · linarith
    · have h5 : z.im - 2 * ε ≤ |R| / m := by rw [le_div_iff₀ hm]; linarith [q2.2, le_abs_self R]
      linarith
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add n3 n4)

/-- A map with real components. -/
lemma hasFDerivAt_linC {A B : ℂ → ℝ} {z : ℂ} {p q r s : ℝ} (hA : HasFDerivAt A (p • reCLM + q • imCLM) z) (hB : HasFDerivAt B (r • reCLM + s • imCLM) z) : HasFDerivAt (fun w => (A w : ℂ) + (B w : ℂ) * I) (linC p q r s) z := by
  have h1 : HasFDerivAt (fun w => (A w : ℂ)) (ofRealCLM.comp (p • reCLM + q • imCLM)) z := (ofRealCLM.hasFDerivAt (x := A z)).comp z hA
  have h2 : HasFDerivAt (fun w => (B w : ℂ)) (ofRealCLM.comp (r • reCLM + s • imCLM)) z := (ofRealCLM.hasFDerivAt (x := B z)).comp z hB
  refine (h1.add (h2.mul_const I)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [linC_apply]
  apply Complex.ext <;> simp

lemma hasFDerivAt_comp_re {f : ℝ → ℝ} {f' : ℝ} {z : ℂ} (h : HasDerivAt f f' z.re) : HasFDerivAt (fun w : ℂ => f w.re) (f' • reCLM + (0 : ℝ) • imCLM) z :=
  (h.comp_hasFDerivAt z reCLM.hasFDerivAt).congr_fderiv (by rw [zero_smul, add_zero])

lemma hasFDerivAt_comp_im {f : ℝ → ℝ} {f' : ℝ} {z : ℂ} (h : HasDerivAt f f' z.im) : HasFDerivAt (fun w : ℂ => f w.im) ((0 : ℝ) • reCLM + f' • imCLM) z :=
  (h.comp_hasFDerivAt z imCLM.hasFDerivAt).congr_fderiv (by rw [zero_smul, zero_add])

/-- The derivative between the heights `ε` and `2 ε`. -/
lemma flat_deriv_mid (hu : Continuous u) (hε : 0 < ε) {z : ℂ} (h1 : ε < z.im) (h2 : z.im < 2 * ε) : HasFDerivAt (flat u ε l m) (linC ((u (z.re + ε) - u (z.re - ε)) / (2 * ε)) 0 ((1 - (z.im - ε) / ε) * ((u (z.re + ε) + u (z.re - ε) - 2 * u z.re) / (2 * ε))) ((l - hgt u ε z.re) / ε)) z := by
  have d1 := hasFDerivAt_comp_re (hasDerivAt_mid hu z.re hε)
  have d2 := hasFDerivAt_comp_re (hasDerivAt_hgt hu z.re hε)
  have d3 : HasFDerivAt (fun w : ℂ => (w.im - ε) / ε) ((0 : ℝ) • reCLM + (1 / ε) • imCLM) z := hasFDerivAt_comp_im (f := fun t => (t - ε) / ε) (((hasDerivAt_id z.im).sub_const ε).div_const ε)
  have d4 := d2.add (d3.mul ((hasFDerivAt_const l z).sub d2))
  have d5 : HasFDerivAt (fun w : ℂ => hgt u ε w.re + (w.im - ε) / ε * (l - hgt u ε w.re)) (((1 - (z.im - ε) / ε) * ((u (z.re + ε) + u (z.re - ε) - 2 * u z.re) / (2 * ε))) • reCLM + ((l - hgt u ε z.re) / ε) • imCLM) z := d4.congr_fderiv (by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [Pi.sub_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, _root_.zero_apply, reCLM_apply, imCLM_apply, smul_eq_mul]
    ring)
  refine (hasFDerivAt_linC d1 d5).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℂ => ε) continuous_im).mem_nhds (show z ∈ {w : ℂ | ε < w.im} from h1), (isOpen_lt continuous_im (continuous_const : Continuous fun _ : ℂ => 2 * ε)).mem_nhds (show z ∈ {w : ℂ | w.im < 2 * ε} from h2)] with w hw hw'
  rw [flat_high hw, lift', ite_eq_left (le_of_lt hw')]

/-- The derivative above the height `2 ε`. -/
lemma flat_deriv_top (hu : Continuous u) (hε : 0 < ε) {z : ℂ} (h2 : 2 * ε < z.im) : HasFDerivAt (flat u ε l m) (linC ((u (z.re + ε) - u (z.re - ε)) / (2 * ε)) 0 0 m) z := by
  have d1 := hasFDerivAt_comp_re (hasDerivAt_mid hu z.re hε)
  have d3 : HasFDerivAt (fun w : ℂ => l + m * (w.im - 2 * ε)) ((0 : ℝ) • reCLM + m • imCLM) z := hasFDerivAt_comp_im (f := fun t => l + m * (t - 2 * ε)) (((((hasDerivAt_id z.im).sub_const (2 * ε)).const_mul m).const_add l).congr_deriv (mul_one m))
  refine (hasFDerivAt_linC d1 d3).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℂ => 2 * ε) continuous_im).mem_nhds (show z ∈ {w : ℂ | 2 * ε < w.im} from h2)] with w hw using flat_top hε (le_of_lt hw)

/-- **The straightened extension is quasiconformal.** -/
theorem flat_qc (M ε l m p₁ p₂ : ℝ) (hε : 0 < ε) (hm : 0 < m) (hp₁ : 0 < p₁) (hl : p₂ ≤ l) : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ u : ℝ → ℝ, QuasiSym u M → (∀ x, p₁ ≤ u (x + ε) - u (x - ε) ∧ u (x + ε) - u (x - ε) ≤ p₂) → ∃ b : BeltramiCoeff, IsQCAnalytic (flat u ε l m) b ∧ b.normInf ≤ k := by
  obtain ⟨k₀, a0, a1, hk₀⟩ := baGlob_dilatation M
  by_cases hp : p₁ ≤ p₂
  swap
  · exact ⟨0, le_rfl, one_pos, fun u _ h => absurd ((h 0).1.trans (h 0).2) hp⟩
  have hp₂ : 0 < p₂ := hp₁.trans_le hp
  have hl0 : 0 < l := hp₂.trans_le hl
  set J₂ : ℝ := p₁ / (2 * ε) * (l / (2 * ε)) with hJ₂
  set J₃ : ℝ := p₁ / (2 * ε) * m with hJ₃
  have hJ₂0 : 0 < J₂ := by positivity
  have hJ₃0 : 0 < J₃ := by positivity
  set S₂ : ℝ := 2 * (p₂ / (2 * ε)) ^ 2 + (l / ε) ^ 2 with hS₂
  set S₃ : ℝ := (p₂ / (2 * ε)) ^ 2 + m ^ 2 with hS₃
  set C : ℝ := max 1 (max (S₂ / (2 * J₂)) (S₃ / (2 * J₃))) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : S₂ ≤ 2 * C * J₂ := by
    have := (le_max_left _ _).trans (le_max_right 1 (max (S₂ / (2 * J₂)) (S₃ / (2 * J₃))))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hC3 : S₃ ≤ 2 * C * J₃ := by
    have := (le_max_right _ _).trans (le_max_right 1 (max (S₂ / (2 * J₂)) (S₃ / (2 * J₃))))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  set k₁ : ℝ := √((C - 1) / (C + 1)) with hk₁
  have hk₁1 : k₁ < 1 := by rw [hk₁, Real.sqrt_lt' one_pos, div_lt_iff₀ (by linarith)]; linarith
  refine ⟨max k₀ k₁, a0.trans (le_max_left _ _), max_lt a1 hk₁1, fun u h hb => ?_⟩
  have hgl : ∀ x, hgt u ε x ≤ l / 2 := fun x => (hgt_le h hε x).trans (by linarith [(hb x).2])
  have hgl' : ∀ x, hgt u ε x < l := fun x => (hgl x).trans_lt (by linarith)
  have hF : ({0, ε, 2 * ε} : Set ℝ).Finite := by simp
  refine isQCAnalytic_of_off_lines (isHomeomorph_of_proper (continuous_flat h hε) (injective_flat h hε hm hgl') (proper_flat h hε hm hl0)) hF (a0.trans (le_max_left _ _)) (max_lt a1 hk₁1) fun z hz => ?_
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  obtain ⟨z0, z1, z2⟩ := hz
  have ho : ∀ c : ℝ, IsOpen {w : ℂ | c < w.im} := fun c => isOpen_lt continuous_const continuous_im
  have ho' : ∀ c : ℝ, IsOpen {w : ℂ | w.im < c} := fun c => isOpen_lt continuous_im continuous_const
  -- the derivatives of the two components
  set P : ℝ := (u (z.re + ε) - u (z.re - ε)) / (2 * ε) with hP
  set V : ℝ := (u (z.re + ε) + u (z.re - ε) - 2 * u z.re) / (2 * ε) with hV
  have e2 : 0 < 2 * ε := by linarith
  have P1 : p₁ / (2 * ε) ≤ P := div_le_div_of_nonneg_right (hb z.re).1 e2.le
  have P2 : P ≤ p₂ / (2 * ε) := div_le_div_of_nonneg_right (hb z.re).2 e2.le
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) P1
  have V2 : |V| ≤ p₂ / (2 * ε) := by
    rw [hV, abs_div, abs_of_pos e2]
    refine div_le_div_of_nonneg_right ?_ e2.le
    have g1 := h.mono (show z.re < z.re + ε by linarith)
    have g2 := h.mono (show z.re - ε < z.re by linarith)
    rw [abs_le]; constructor <;> linarith [(hb z.re).2]
  have hle1 : ∀ {a : ℝ}, 0 ≤ a → k₁ * a ≤ max k₀ k₁ * a := fun ha => mul_le_mul_of_nonneg_right (le_max_right _ _) ha
  -- from the matrix to the dilatation
  have fin : ∀ {r s : ℝ}, HasFDerivAt (flat u ε l m) (linC P 0 r s) z → 0 < P * s → P ^ 2 + 0 ^ 2 + r ^ 2 + s ^ 2 ≤ 2 * C * (P * s - 0 * r) → DifferentiableAt ℝ (flat u ε l m) z ∧ dz (flat u ε l m) z ≠ 0 ∧ ‖dzbar (flat u ε l m) z‖ ≤ max k₀ k₁ * ‖dz (flat u ε l m) z‖ := fun {r s} hG hs hS => by
    obtain ⟨b1, b2⟩ := dilatation_le hG (by linarith) hC1 hS
    exact ⟨hG.differentiableAt, b1, b2.trans (hle1 (norm_nonneg _))⟩
  rcases lt_or_gt_of_ne z1 with h1 | h1
  · -- the lowest part
    obtain ⟨b1, b2, b3⟩ := hk₀ u h z z0
    have he : flat u ε l m =ᶠ[𝓝 z] baGlob u := by
      filter_upwards [(ho' ε).mem_nhds (show z ∈ {w : ℂ | w.im < ε} from h1)] with w hw using flat_low (le_of_lt hw)
    have e1 : dz (flat u ε l m) z = dz (baGlob u) z := by rw [dz, dz, he.fderiv_eq]
    have e3 : dzbar (flat u ε l m) z = dzbar (baGlob u) z := by rw [dzbar, dzbar, he.fderiv_eq]
    refine ⟨b1.congr_of_eventuallyEq he, by rwa [e1], ?_⟩
    rw [e1, e3]; exact b3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rcases lt_or_gt_of_ne z2 with h2 | h2
  · -- the middle part
    set v := hgt u ε z.re with hv
    set σ := (z.im - ε) / ε with hσ
    have σ0 : 0 ≤ σ := div_nonneg (by linarith) hε.le
    have σ1 : σ ≤ 1 := by rw [hσ, div_le_one hε]; linarith
    have hv0 := hgt_pos h hε z.re
    refine fin (flat_deriv_mid h.cont hε h1 h2) ?_ ?_
    · exact mul_pos P0 (div_pos (by linarith [hgl' z.re]) hε)
    · have s1 : l / (2 * ε) ≤ (l - v) / ε := by rw [div_le_div_iff₀ e2 hε]; nlinarith [hgl z.re]
      have s2 : (l - v) / ε ≤ l / ε := div_le_div_of_nonneg_right (by linarith) hε.le
      have s0 : 0 < l / (2 * ε) := by positivity
      have t1 : J₂ ≤ P * ((l - v) / ε) := mul_le_mul P1 s1 s0.le P0.le
      have t2 : P ^ 2 ≤ (p₂ / (2 * ε)) ^ 2 := pow_le_pow_left₀ P0.le P2 2
      have t3 : ((l - v) / ε) ^ 2 ≤ (l / ε) ^ 2 := pow_le_pow_left₀ (s0.le.trans s1) s2 2
      have t4 : ((1 - σ) * V) ^ 2 ≤ (p₂ / (2 * ε)) ^ 2 := by
        rw [mul_pow, ← sq_abs V]
        have := pow_le_pow_left₀ (abs_nonneg V) V2 2
        have q : (1 - σ) ^ 2 ≤ 1 := by nlinarith
        calc (1 - σ) ^ 2 * |V| ^ 2 ≤ 1 * |V| ^ 2 := mul_le_mul_of_nonneg_right q (by positivity)
          _ ≤ _ := by rw [one_mul]; exact this
      have t5 := mul_le_mul_of_nonneg_left t1 (by linarith : 0 ≤ 2 * C)
      rw [zero_mul, sub_zero]
      linarith
  · -- the upper part
    refine fin (flat_deriv_top h.cont hε h2) ?_ ?_
    · exact mul_pos P0 hm
    · have t1 : J₃ ≤ P * m := mul_le_mul_of_nonneg_right P1 hm.le
      have t2 : P ^ 2 ≤ (p₂ / (2 * ε)) ^ 2 := pow_le_pow_left₀ P0.le P2 2
      have t5 := mul_le_mul_of_nonneg_left t1 (by linarith : 0 ≤ 2 * C)
      rw [zero_mul, sub_zero]
      linarith

end

end MLC.Qc

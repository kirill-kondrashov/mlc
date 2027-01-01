import MlcUnconditional.HoleEnd
import MlcUnconditional.MarkedIntervals

/-!
# There are marks over the holes

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* `IsDiscCov.surjOn`, `exists_aut`: a covering of a connected domain is onto, and two coverings by the disc differ by an automorphism.
* `OverRay Q K l`: `Q` tends to `K` at every point of `(0, ∞)`, and `Q (l z) = Q z` with `l > 1`. `RingEnd Q Y K l`: also `Q` covers the points of `Y` near `K` by points of small argument, and these are determined up to the dilation. `exists_ringEnd`: the annular cover at a hole gives a covering by the half plane with this property.
* **`mark_of_overRay`**: if `Q₁ = Q ∘ m` with a real Möbius map `m` that is finite on `[0, ∞]`, then `(m 0, m ∞)` is a mark of `Q` over the hole.
* **`exists_markedCover`**: a bounded plane domain with at least three holes that have rings around them is covered by the half plane, so that every hole but one chosen one has a mark, and the covering is a `MarkedCover` with its marks; every lift of the half line over another hole is bounded.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Foundations MLC.Foundations.Riem

noncomputable section

/-- **A covering of a connected domain is onto.** -/
theorem IsDiscCov.surjOn {P : ℂ → ℂ} {V Y : Set ℂ} (hP : IsDiscCov P V Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hV : V.Nonempty) : SurjOn P V Y := by
  -- discs in `Y` that meet the image are in the image
  have hdisc : ∀ y : ℂ, ∀ ε > 0, ball y ε ⊆ Y → (ball y ε ∩ P '' V).Nonempty → ball y ε ⊆ P '' V := by
    rintro y ε hε hb ⟨x, hx, b, hb', rfl⟩
    have hεc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
    have hin : ∀ x : ℂ, x ∈ ball y ε → (x - y) / ε ∈ ball (0 : ℂ) 1 := fun x hx => by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hε, div_lt_one hε]
      exact mem_ball_iff_norm.1 hx
    have hback : ∀ x : ℂ, y + ε * ((x - y) / ε) = x := fun x => by rw [mul_div_cancel₀ _ hεc]; ring
    have hm : MapsTo (fun z : ℂ => y + ε * z) (ball 0 1) Y := fun z hz => hb (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hε]
      nlinarith [mem_ball_zero_iff.1 hz])
    obtain ⟨F, -, hFm, hPF, -⟩ := hP.lift _ (by fun_prop) hm _ (hin _ hx) b hb' (hback _).symm
    intro w hw
    exact ⟨F ((w - y) / ε), hFm (hin w hw), by rw [hPF _ (hin w hw), hback]⟩
  have hopen : IsOpen (P '' V) := Metric.isOpen_iff.2 (by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hY _ (hP.maps hb)
    exact ⟨ε, hε, hdisc _ ε hε h ⟨_, mem_ball_self hε, b, hb, rfl⟩⟩)
  refine hYc.subset_of_closure_inter_subset hopen ?_ ?_
  · obtain ⟨b, hb⟩ := hV
    exact ⟨_, hP.maps hb, b, hb, rfl⟩
  · rintro y ⟨hy, hyY⟩
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hY y hyY
    exact hdisc y ε hε h (mem_closure_iff.1 hy _ isOpen_ball (mem_ball_self hε)) (mem_ball_self hε)

/-- **Two coverings by the disc differ by an automorphism.** -/
theorem exists_aut {P P' : ℂ → ℂ} {Y : Set ℂ} (hP : IsDiscCov P (ball 0 1) Y) (hP' : IsDiscCov P' (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) : ∃ g : ℂ → ℂ, Hyp.IsDiscAut g ∧ ∀ z ∈ ball (0 : ℂ) 1, P (g z) = P' z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨b, hb, e⟩ := hP.surjOn hY hYc ⟨0, h0⟩ (hP'.maps h0)
  obtain ⟨g, hg, hgm, hgP, hgb⟩ := hP.lift P' hP'.holo hP'.maps 0 h0 b hb e
  obtain ⟨k, hk, hkm, hkP, hkb⟩ := hP'.lift P hP.holo hP.maps b hb 0 h0 e.symm
  have h1 : EqOn (k ∘ g) _root_.id (ball 0 1) := hP'.unique (hk.comp hg hgm) differentiableOn_id (hkm.comp hgm) (fun z hz => by rw [Function.comp_apply, hkP _ (hgm hz), hgP z hz]; rfl) h0 (by rw [Function.comp_apply, hgb, hkb]; rfl)
  have h2 : EqOn (g ∘ k) _root_.id (ball 0 1) := hP.unique (hg.comp hk hkm) differentiableOn_id (hgm.comp hkm) (fun z hz => by rw [Function.comp_apply, hgP _ (hkm hz), hkP z hz]; rfl) hb (by rw [Function.comp_apply, hkb, hgb]; rfl)
  exact ⟨g, ⟨hg, hgm, k, hk, hkm, h1, h2⟩, hgP⟩

/-- `Q` tends to `K` on the positive half line and is invariant under a dilation. -/
structure OverRay (Q : ℂ → ℂ) (K : Set ℂ) (l : ℝ) : Prop where
  one_lt : 1 < l
  lim : ∀ x : ℝ, 0 < x → x ∈ limitSet Q K
  dil : ∀ z ∈ upper, Q (l * z) = Q z

/-- The covering near the hole: the points of `Y` near `K` are images of points of small argument, and such points with the same image have the same argument. -/
structure RingEnd (Q : ℂ → ℂ) (Y K : Set ℂ) (l : ℝ) : Prop extends OverRay Q K l where
  near : ∀ θ > 0, ∃ ε > 0, ∀ y ∈ Y, infDist y K < ε → ∃ z ∈ upper, arg z < θ ∧ Q z = y
  sep : ∃ θ > 0, ∀ z ∈ upper, ∀ w ∈ upper, arg z < θ → arg w < θ → Q z = Q w → arg z = arg w

/-- The coordinate of the strip on the half plane. -/
def stripCoord (h : ℝ) (z : ℂ) : ℂ := (h / Real.pi : ℝ) * log z

lemma upper_subset_slit : upper ⊆ slitPlane := fun _ hz => .inr (ne_of_gt hz)

lemma bijOn_stripCoord {h : ℝ} (hh : 0 < h) : BijOn (stripCoord h) upper (strip h) := by
  have hpi := Real.pi_pos
  have hk : 0 < h / Real.pi := div_pos hh hpi
  have hkc : ((h / Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have him : ∀ z, (stripCoord h z).im = h / Real.pi * arg z := fun z => by rw [stripCoord, im_ofReal_mul, log_im]
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun w hw => ?_⟩
  · have hz' : 0 < z.im := hz
    have h1 : 0 < arg z := lt_of_le_of_ne (arg_nonneg_iff.2 hz'.le) fun h0 => hz'.ne' (arg_eq_zero_iff.1 h0.symm).2
    have h2 : arg z < Real.pi := lt_of_le_of_ne (arg_le_pi z) fun h0 => hz'.ne' (arg_eq_pi_iff.1 h0).2
    refine ⟨by rw [him]; positivity, ?_⟩
    rw [him]
    calc h / Real.pi * arg z < h / Real.pi * Real.pi := by gcongr
      _ = h := div_mul_cancel₀ _ hpi.ne'
  · have h1 := mul_left_cancel₀ hkc e
    rw [← exp_log (slitPlane_ne_zero (upper_subset_slit hz)), h1, exp_log (slitPlane_ne_zero (upper_subset_slit hw))]
  · set v : ℂ := w / ((h / Real.pi : ℝ) : ℂ) with hv
    have hvi : v.im = w.im / (h / Real.pi) := by rw [hv, div_ofReal_im]
    have h1 : 0 < v.im := by rw [hvi]; exact div_pos hw.1 hk
    have h2 : v.im < Real.pi := by
      rw [hvi, div_lt_iff₀ hk]
      calc w.im < h := hw.2
        _ = Real.pi * (h / Real.pi) := by field_simp
    refine ⟨exp v, ?_, ?_⟩
    · change 0 < (exp v).im
      rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h1 h2)
    · rw [stripCoord, log_exp (by linarith) h2.le, hv, mul_div_cancel₀ _ hkc]

/-- **The covering by the half plane from the annular cover at a hole.** -/
theorem exists_ringEnd {h : ℝ} (hh : 0 < h) {p : ℂ → ℂ} {K Y : Set ℂ} (hp : IsDiscCov p (strip h) Y) (h1 : ∀ w ∈ strip h, p (w + 1) = p w) (hK : ∀ ε > 0, ∃ δ > 0, ∀ w ∈ strip h, w.im < δ → infDist (p w) K < ε)
    (hnear : ∀ δ > 0, ∃ ε > 0, ∀ y ∈ Y, infDist y K < ε → ∃ w ∈ strip h, w.im < δ ∧ p w = y) (hsep : ∃ δ > 0, ∀ w ∈ strip h, ∀ v ∈ strip h, w.im < δ → v.im < δ → p w = p v → w.im = v.im) :
    ∃ (P : ℂ → ℂ) (l : ℝ), IsDiscCov P (ball 0 1) Y ∧ RingEnd (P ∘ uncayley) Y K l := by
  have hpi := Real.pi_pos
  have hk : 0 < h / Real.pi := div_pos hh hpi
  have hbij := bijOn_stripCoord hh
  have hd : DifferentiableOn ℂ (stripCoord h) upper := fun z hz => ((differentiableAt_log (upper_subset_slit hz)).const_mul _).differentiableWithinAt
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have c1 : IsDiscCov (stripCoord h ∘ cayley 1) (ball 0 1) (strip h) := isDiscCov_of_bijOn isOpen_ball (hd.comp (differentiableOn_cayley norm_one) hC.mapsTo) (hbij.comp hC)
  have hval : ∀ z ∈ upper, ((p ∘ stripCoord h ∘ cayley 1) ∘ uncayley) z = p (stripCoord h z) := fun z hz => by
    simp only [Function.comp_apply]; rw [cayley_uncayley hz]
  have him : ∀ z, (stripCoord h z).im = h / Real.pi * arg z := fun z => by rw [stripCoord, im_ofReal_mul, log_im]
  refine ⟨p ∘ stripCoord h ∘ cayley 1, Real.exp (Real.pi / h), hp.comp c1, ⟨Real.one_lt_exp_iff.2 (div_pos hpi hh), fun x hx => ?_, fun z hz => ?_⟩, fun θ hθ => ?_, ?_⟩
  · -- the height tends to `0`
    rw [limitSet, mem_ofPred_eq, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδK⟩ := hK ε hε
    have h2 : ContinuousAt (fun z => (stripCoord h z).im) (x : ℂ) := by
      have h3 : ContinuousAt (stripCoord h) (x : ℂ) := ((continuousAt_clog (ofReal_mem_slitPlane.2 hx)).const_mul _)
      exact continuous_im.continuousAt.comp h3
    have h4 : (stripCoord h x).im = 0 := by rw [stripCoord, im_ofReal_mul, log_im, arg_ofReal_of_nonneg hx.le, mul_zero]
    have h5 : ∀ᶠ z in 𝓝[upper] (x : ℂ), (stripCoord h z).im < δ := (h2.eventually (gt_mem_nhds (show (stripCoord h x).im < δ by rw [h4]; exact hδ))).filter_mono nhdsWithin_le_nhds
    filter_upwards [h5, self_mem_nhdsWithin] with z hz hzu
    rw [hval z hzu, Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    exact hδK _ (hbij.mapsTo hzu) hz
  · have hlz : ((Real.exp (Real.pi / h) : ℝ) : ℂ) * z ∈ upper := by
      have hz' : 0 < z.im := hz
      change 0 < (((Real.exp (Real.pi / h) : ℝ) : ℂ) * z).im
      rw [im_ofReal_mul]; positivity
    rw [hval _ hlz, hval z hz]
    have h6 : stripCoord h (((Real.exp (Real.pi / h) : ℝ) : ℂ) * z) = stripCoord h z + 1 := by
      rw [stripCoord, stripCoord, log_ofReal_mul (Real.exp_pos _) (slitPlane_ne_zero (upper_subset_slit hz)), Real.log_exp, mul_add, ← ofReal_mul, show h / Real.pi * (Real.pi / h) = 1 by field_simp]
      push_cast; ring
    rw [h6, h1 _ (hbij.mapsTo hz)]
  · obtain ⟨ε, hε, h2⟩ := hnear (h / Real.pi * θ) (by positivity)
    refine ⟨ε, hε, fun y hy hyK => ?_⟩
    obtain ⟨w, hw, hwθ, rfl⟩ := h2 y hy hyK
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    rw [him] at hwθ
    exact ⟨z, hz, lt_of_mul_lt_mul_left hwθ hk.le, hval z hz⟩
  · obtain ⟨δ, hδ, h2⟩ := hsep
    have e : ∀ {z : ℂ}, arg z < δ / (h / Real.pi) → (stripCoord h z).im < δ := fun {z} hz => by rw [him, mul_comm]; exact (lt_div_iff₀ hk).1 hz
    refine ⟨δ / (h / Real.pi), div_pos hδ hk, fun z hz w hw hzθ hwθ e' => ?_⟩
    rw [hval z hz, hval w hw] at e'
    have h3 := h2 _ (hbij.mapsTo hz) _ (hbij.mapsTo hw) (e hzθ) (e hwθ) e'
    rw [him, him] at h3
    exact mul_left_cancel₀ hk.ne' h3

/-! ### From the half line to a mark -/

variable {Q Q₁ : ℂ → ℂ} {K : Set ℂ} {𝒦 : Set (Set ℂ)} {l : ℝ} {m : Moebius}

lemma mul_mem_upper {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ upper) : (t : ℂ) * z ∈ upper := by
  have hz' : 0 < z.im := hz
  change 0 < ((t : ℂ) * z).im
  rw [im_ofReal_mul]; positivity

lemma I_mem_upper : I ∈ upper := by simp [upper]

/-- The values along the orbit of `i` do not change. -/
lemma OverRay.orbit (h : OverRay Q₁ K l) (n : ℕ) : Q₁ (((l ^ n : ℝ) : ℂ) * I) = Q₁ I ∧ Q₁ ((((l ^ n)⁻¹ : ℝ) : ℂ) * I) = Q₁ I := by
  have hl : 0 < l := lt_trans one_pos h.one_lt
  have key : ∀ (n : ℕ), ∀ z ∈ upper, Q₁ (((l ^ n : ℝ) : ℂ) * z) = Q₁ z := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have e : ((l ^ (n + 1) : ℝ) : ℂ) * z = l * (((l ^ n : ℝ) : ℂ) * z) := by push_cast; ring
      rw [e, h.dil _ (mul_mem_upper (pow_pos hl n) hz), ih z hz]
  refine ⟨key n I I_mem_upper, ?_⟩
  have h1 := key n _ (mul_mem_upper (inv_pos.2 (pow_pos hl n)) I_mem_upper)
  rw [← h1]; congr 1
  have : ((l ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hl n).ne'
  push_cast at this ⊢; field_simp

/-- A real point that is approached by a sequence with constant values is no limit point. -/
lemma not_mem_limitSet_of_seq {x : ℝ} {u : ℕ → ℂ} (hu : ∀ n, u n ∈ upper) (hx : Tendsto u atTop (𝓝 (x : ℂ))) {c : ℂ} (hc : ∀ n, Q (u n) = c) (hK : 0 < infDist c K) : x ∉ limitSet Q K := fun h => by
  have h1 : Tendsto u atTop (𝓝[upper] (x : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hx, .of_forall hu⟩
  have h2 : Tendsto (fun n => infDist (Q (u n)) K) atTop (𝓝 0) := (show Tendsto _ _ _ from h).comp h1
  simp only [hc] at h2
  exact hK.ne' (tendsto_nhds_unique tendsto_const_nhds h2)

lemma tendsto_low (hl : 1 < l) : Tendsto (fun n : ℕ => (((l ^ n)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (l ^ n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hl)
  have h2 := (continuous_ofReal.tendsto (0 : ℝ)).comp h1
  rw [ofReal_zero] at h2
  exact h2

/-- The orbit of `i` tends to the image of `0`. -/
lemma tendsto_zero_end (hl : 1 < l) (hs : m.s ≠ 0) : Tendsto (fun n : ℕ => m.onPlane ((((l ^ n)⁻¹ : ℝ) : ℂ) * I)) atTop (𝓝 ((m.onLine 0 : ℝ) : ℂ)) := by
  have hd : m.den 0 ≠ 0 := by simpa [Moebius.den] using hs
  have h1 := (Moebius.continuousAt_onPlane hd).tendsto
  rw [Moebius.onPlane_ofReal] at h1
  refine h1.comp ?_
  have := (tendsto_low hl).mul_const I
  simpa using this

/-- In the other direction it tends to the image of infinity. -/
lemma tendsto_infty_end (hl : 1 < l) (hr : m.r ≠ 0) : Tendsto (fun n : ℕ => m.onPlane (((l ^ n : ℝ) : ℂ) * I)) atTop (𝓝 ((m.p / m.r : ℝ) : ℂ)) := by
  have hrc : (m.r : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hr) I_ne_zero
  have h1 : ContinuousAt (fun t : ℂ => (m.p * I + m.q * t) / (m.r * I + m.s * t)) 0 := by
    have h2 : Continuous fun t : ℂ => (m.p : ℂ) * I + m.q * t := by fun_prop
    have h3 : Continuous fun t : ℂ => (m.r : ℂ) * I + m.s * t := by fun_prop
    exact h2.continuousAt.div h3.continuousAt (by simpa using hrc)
  have h4 := h1.tendsto.comp (tendsto_low hl)
  have e : (m.p * I + m.q * 0) / (m.r * I + m.s * 0) = ((m.p / m.r : ℝ) : ℂ) := by
    push_cast; rw [mul_zero, mul_zero, add_zero, add_zero, mul_div_mul_right _ _ I_ne_zero]
  rw [e] at h4
  refine h4.congr fun n => ?_
  have hn : ((l ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (lt_trans one_pos hl) n).ne'
  simp only [Function.comp_apply, Moebius.onPlane]
  rw [ofReal_inv]
  rw [← mul_div_mul_right _ _ hn]
  congr 1 <;> field_simp

lemma limitSet_comp (hm : ∀ z ∈ upper, Q (m.onPlane z) = Q₁ z) {x : ℝ} (hx : m.den x ≠ 0) (h : m.onLine x ∈ limitSet Q K) : x ∈ limitSet Q₁ K := by
  have h1 : Tendsto m.onPlane (𝓝[upper] (x : ℂ)) (𝓝[upper] (m.onLine x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Moebius.continuousAt_onPlane hx).tendsto
      rw [Moebius.onPlane_ofReal] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using Moebius.onPlane_im hz
  refine ((show Tendsto _ _ _ from h).comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Function.comp_apply, hm z hz]

/-- The dilation as a Möbius map. -/
def dilation {l : ℝ} (hl : 0 < l) : Moebius := ⟨Real.sqrt l, 0, 0, (Real.sqrt l)⁻¹, by rw [mul_inv_cancel₀ (Real.sqrt_pos.2 hl).ne']; ring⟩

lemma dilation_onPlane {l : ℝ} (hl : 0 < l) (z : ℂ) : (dilation hl).onPlane z = l * z := by
  have h1 : ((Real.sqrt l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hl).ne'
  have h2 : ((Real.sqrt l : ℝ) : ℂ) * Real.sqrt l = l := by exact_mod_cast Real.mul_self_sqrt hl.le
  simp only [Moebius.onPlane, dilation]; push_cast
  field_simp
  linear_combination z * h2

/-- **A mark from the half line.** -/
theorem mark_of_overRay (h : OverRay Q₁ K l) (hK : K ∈ 𝒦) (hm : ∀ z ∈ upper, Q (m.onPlane z) = Q₁ z) (hrs : 0 < m.r * m.s) (hoff : ∀ K' ∈ 𝒦, ∀ z ∈ upper, 0 < infDist (Q z) K') :
    ∃ L ∈ marks Q 𝒦, Ioo L.a L.b ⊆ overHole Q K ∧ L.a = m.onLine 0 ∧ L.b = m.p / m.r := by
  have hl0 : 0 < l := lt_trans one_pos h.one_lt
  have hr : m.r ≠ 0 := left_ne_zero_of_mul hrs.ne'
  have hs : m.s ≠ 0 := right_ne_zero_of_mul hrs.ne'
  have hdet := m.det
  have e0 : m.onLine 0 = m.q / m.s := by simp [Moebius.onLine, Moebius.den]
  have hab : m.onLine 0 < m.p / m.r := by
    have : m.p / m.r - m.q / m.s = 1 / (m.r * m.s) := by rw [div_sub_div _ _ hr hs]; congr 1; linarith
    rw [e0]
    have h1 : 0 < 1 / (m.r * m.s) := one_div_pos.2 hrs
    linarith
  -- the inner points
  have hin : Ioo (m.onLine 0) (m.p / m.r) ⊆ limitSet Q K := by
    intro y hy
    have hd : m.inv.den y ≠ 0 ∧ 0 < m.inv.onLine y := by
      have h1 : 0 < m.s ^ 2 * (y - m.onLine 0) := mul_pos (by positivity) (sub_pos.2 hy.1)
      have h2 : 0 < m.r ^ 2 * (m.p / m.r - y) := mul_pos (by positivity) (sub_pos.2 hy.2)
      have h3 : m.s ^ 2 * (y - m.onLine 0) = m.s * (m.s * y - m.q) := by rw [e0]; field_simp
      have h4 : m.r ^ 2 * (m.p / m.r - y) = m.r * (m.p - m.r * y) := by field_simp
      rw [h3] at h1
      rw [h4] at h2
      have h5 : 0 < (m.r * m.s) * ((m.s * y - m.q) * (m.p - m.r * y)) := by have := mul_pos h1 h2; linarith
      have h6 := pos_of_mul_pos_right h5 hrs.le
      have h7 : m.inv.den y = m.p - m.r * y := by simp [Moebius.den, Moebius.inv]; ring
      have h8 : m.p - m.r * y ≠ 0 := right_ne_zero_of_mul h2.ne'
      refine ⟨by rw [h7]; exact h8, ?_⟩
      rw [Moebius.onLine, h7]
      have h9 : m.inv.p * y + m.inv.q = m.s * y - m.q := by simp [Moebius.inv]; ring
      rw [h9, show (m.s * y - m.q) / (m.p - m.r * y) = ((m.s * y - m.q) * (m.p - m.r * y)) / (m.p - m.r * y) ^ 2 by field_simp]
      positivity
    refine limitSet_comp (m := m.inv) (Q := Q₁) (fun z hz => ?_) hd.1 (h.lim _ hd.2)
    rw [← hm _ (Moebius.onPlane_im hz)]
    have := Moebius.onPlane_inv (g := m.inv) (z := z) hz
    rw [Moebius.inv_inv] at this
    rw [this]
  -- the ends
  have hQI : ∀ K' ∈ 𝒦, 0 < infDist (Q₁ I) K' := fun K' hK' => by rw [← hm I I_mem_upper]; exact hoff K' hK' _ (Moebius.onPlane_im I_mem_upper)
  have ha : ∀ K' ∈ 𝒦, m.onLine 0 ∉ limitSet Q K' := fun K' hK' => by
    have hu := fun n : ℕ => mul_mem_upper (inv_pos.2 (pow_pos hl0 n)) I_mem_upper
    exact not_mem_limitSet_of_seq (fun n => Moebius.onPlane_im (hu n)) (tendsto_zero_end h.one_lt hs) (fun n => by rw [hm _ (hu n)]; exact (h.orbit n).2) (hQI K' hK')
  have hb : ∀ K' ∈ 𝒦, m.p / m.r ∉ limitSet Q K' := fun K' hK' => by
    have hu := fun n : ℕ => mul_mem_upper (pow_pos hl0 n) I_mem_upper
    exact not_mem_limitSet_of_seq (fun n => Moebius.onPlane_im (hu n)) (tendsto_infty_end h.one_lt hr) (fun n => by rw [hm _ (hu n)]; exact (h.orbit n).1) (hQI K' hK')
  have hin' : Ioo (m.onLine 0) (m.p / m.r) ⊆ overHole Q K := interior_maximal hin isOpen_Ioo
  -- the transformation that fixes the ends
  set D := dilation hl0 with hD
  set f := m.comp (D.comp m.inv) with hf
  set t := Real.sqrt l with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hl0
  have fp : f.p = m.p * (t * m.s) + m.q * (t⁻¹ * -m.r) := by simp [hf, hD, dilation, Moebius.comp, Moebius.inv, ht]
  have fq : f.q = m.p * (t * -m.q) + m.q * (t⁻¹ * m.p) := by simp [hf, hD, dilation, Moebius.comp, Moebius.inv, ht]
  have fr : f.r = m.r * (t * m.s) + m.s * (t⁻¹ * -m.r) := by simp [hf, hD, dilation, Moebius.comp, Moebius.inv, ht]
  have fs : f.s = m.r * (t * -m.q) + m.s * (t⁻¹ * m.p) := by simp [hf, hD, dilation, Moebius.comp, Moebius.inv, ht]
  have da : f.den (m.onLine 0) = t⁻¹ := by
    rw [Moebius.den, fr, fs, e0]; field_simp; linear_combination hdet
  have db : f.den (m.p / m.r) = t := by
    rw [Moebius.den, fr, fs]; field_simp; linear_combination t ^ 2 * hdet
  have fdeck : ∀ u ∈ upper, f.onPlane (m.onPlane u) = m.onPlane (l * u) := fun u hu => by
    have h1 : 0 < (m.onPlane u).im := Moebius.onPlane_im hu
    have h2 : 0 < (m.inv.onPlane (m.onPlane u)).im := Moebius.onPlane_im h1
    have h3 : 0 < ((D.comp m.inv).onPlane (m.onPlane u)).im := Moebius.onPlane_im h1
    rw [hf, Moebius.onPlane_comp h1, Moebius.onPlane_comp h1, Moebius.onPlane_inv hu, hD, dilation_onPlane]
  refine ⟨⟨m.onLine 0, m.p / m.r, hab⟩, ⟨⟨K, hK, hin'⟩, fun K' hK' => ⟨fun h => ha K' hK' (interior_subset h), fun h => hb K' hK' (interior_subset h)⟩, f, fun v hv => ?_, ⟨m.onPlane I, Moebius.onPlane_im I_mem_upper, ?_⟩, ?_, ?_, ?_, ?_⟩, hin', rfl, rfl⟩
  · have h1 : 0 < (m.inv.onPlane v).im := Moebius.onPlane_im hv
    have h2 : m.onPlane (m.inv.onPlane v) = v := by have := Moebius.onPlane_inv (g := m.inv) (z := v) hv; rwa [Moebius.inv_inv] at this
    have h3 := fdeck _ h1
    rw [h2] at h3
    rw [h3, hm _ (mul_mem_upper hl0 h1), h.dil _ h1, ← hm _ h1, h2]
  · rw [fdeck I I_mem_upper]
    intro e
    have h1 := congrArg m.inv.onPlane e
    rw [Moebius.onPlane_inv (mul_mem_upper hl0 I_mem_upper), Moebius.onPlane_inv (show 0 < I.im from I_mem_upper)] at h1
    have h2 := congrArg im h1
    simp at h2
    linarith [h.one_lt]
  · exact da ▸ (inv_pos.2 ht0).ne'
  · exact db ▸ ht0.ne'
  · change f.onLine (m.onLine 0) = m.onLine 0
    rw [Moebius.onLine, da, fp, fq, e0]; field_simp; linear_combination m.q * hdet
  · change f.onLine (m.p / m.r) = m.p / m.r
    rw [Moebius.onLine, db, fp, fq]; field_simp; linear_combination m.p * t ^ 2 * hdet

/-- **Marks are equal or apart.** -/
lemma apart_marks (hNR : NotRing Q 𝒦) : ∀ L ∈ marks Q 𝒦, ∀ M ∈ marks Q 𝒦, Apart L M := by
  intro L hL M hM
  set e : Moebius := ⟨1, 0, 0, 1, by ring⟩ with he
  have e1 : ∀ x, e.den x = 1 := fun x => by simp [he, Moebius.den]
  have e2 : ∀ x, e.onLine x = x := fun x => by rw [Moebius.onLine, e1]; simp [he]
  have hd : IsDeck Q e := fun v _ => by simp [he, Moebius.onPlane]
  by_cases h : ∃ x ∈ Icc L.a L.b, x ∈ Icc M.a M.b
  · obtain ⟨x, hx, hx'⟩ := h
    obtain ⟨h1, h2⟩ := keeps_marks hNR hd L hL M hM x hx (by rw [e1]; exact one_ne_zero) (by rw [e2]; exact hx')
    left
    rw [← h2]
    exact Seg.ext (e2 _).symm (e2 _).symm
  · push Not at h
    exact .inr (apart_of_disjoint h)

/-! ### All holes but one -/

/-- The map `(z - 1) / (z + 1)`: infinity goes to `1`. -/
def toOne : Moebius := ⟨(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  linarith⟩

/-- No point has two limits. -/
lemma not_both {K K' : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) (hK' : IsCompact K') (hK'ne : K'.Nonempty) (hd : Disjoint K K') {x : ℝ} (h : x ∈ limitSet Q K) (h' : x ∈ limitSet Q K') : False := by
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne (continuous_infDist_pt K').continuousOn
  have hpos : 0 < infDist a K' := (hK'.isClosed.notMem_iff_infDist_pos hK'ne).1 fun h0 => disjoint_left.1 hd ha h0
  have hne : (𝓝[upper] (x : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ⟨x + ((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩)
    · change 0 < (x + ((ε / 2 : ℝ) : ℂ) * I : ℂ).im
      simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]; linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
  have h1 : Tendsto (fun z => infDist (Q z) K + infDist (Q z) K') (𝓝[upper] (x : ℂ)) (𝓝 (0 + 0)) := Tendsto.add h h'
  rw [add_zero] at h1
  obtain ⟨z, hz⟩ := (h1.eventually (gt_mem_nhds hpos)).exists
  obtain ⟨b, hb, hbd⟩ := hK.exists_infDist_eq_dist hKne (Q z)
  have h2 : infDist b K' ≤ infDist (Q z) K' + dist b (Q z) := infDist_le_infDist_add_dist
  have h3 : infDist a K' ≤ infDist b K' := hmin hb
  rw [dist_comm, ← hbd] at h2
  linarith

/-- **A covering with marks over all holes but one.** `K i` are the holes of `Y`, at least three of them, each with an annular cover that is a strip (`OverRay`, from `exists_ringEnd`). -/
theorem exists_markedCover {ι : Type*} {Y : Set ℂ} (hY : IsOpen Y) (hYc : IsPreconnected Y) (K : ι → Set ℂ) (hK : ∀ i, IsCompact (K i)) (hKne : ∀ i, (K i).Nonempty) (hKY : ∀ i, Disjoint (K i) Y) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    {P : ι → ℂ → ℂ} {l : ι → ℝ} (hPc : ∀ i, IsDiscCov (P i) (ball 0 1) Y) (hPl : ∀ i, OverRay (P i ∘ uncayley) (K i) (l i)) (i₀ : ι) (h3 : ∃ i₁ i₂, i₁ ≠ i₀ ∧ i₂ ≠ i₀ ∧ i₁ ≠ i₂) :
    ∃ Q : ℂ → ℂ, MarkedCover Q (marks Q (range K)) ∧ MapsTo Q upper Y ∧ (∀ w ∈ upper, deriv Q w ≠ 0) ∧ (∀ i ≠ i₀, ∃ L ∈ marks Q (range K), Ioo L.a L.b ⊆ overHole Q (K i)) ∧
      (∃ P₀ : ℂ → ℂ, IsDiscCov P₀ (ball 0 1) Y ∧ Q = P₀ ∘ uncayley) ∧ (∀ i ≠ i₀, ∀ m : Moebius, (∀ z ∈ upper, Q (m.onPlane z) = (P i ∘ uncayley) z) → 0 < m.r * m.s) ∧
      (∀ L ∈ marks Q (range K), ∀ M ∈ marks Q (range K), Apart L M) ∧ NotRing Q (range K) := by
  -- the cover for the chosen hole, with infinity over it
  set R := toOne with hR
  have hs0 : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have hRb : BijOn R.onPlane upper upper := by
    refine ⟨fun z hz => Moebius.onPlane_im hz, fun z hz w hw e => ?_, fun w hw => ⟨R.inv.onPlane w, Moebius.onPlane_im hw, ?_⟩⟩
    · rw [← Moebius.onPlane_inv (g := R) hz, e, Moebius.onPlane_inv hw]
    · have := Moebius.onPlane_inv (g := R.inv) (z := w) hw; rwa [Moebius.inv_inv] at this
  have hRd : DifferentiableOn ℂ R.onPlane upper := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (R.p * z + R.q) / (R.r * z + R.s)) z := by fun_prop (disch := exact Moebius.den_ne hz)
    exact h1.differentiableWithinAt
  have hud : DifferentiableOn ℂ uncayley upper := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * I * w + 1) / (2 * I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
    exact h1.differentiableWithinAt
  have hub : BijOn uncayley upper (ball 0 1) := ⟨fun z hz => uncayley_mem hz, fun z hz w hw e => by rw [← cayley_uncayley hz, e, cayley_uncayley hw], fun z hz => ⟨cayley 1 z, hC.mapsTo hz, uncayley_cayley hz⟩⟩
  have hρ : IsDiscCov (uncayley ∘ R.onPlane ∘ cayley 1) (ball 0 1) (ball 0 1) :=
    isDiscCov_of_bijOn isOpen_ball (hud.comp (hRd.comp (differentiableOn_cayley norm_one) hC.mapsTo) (hRb.mapsTo.comp hC.mapsTo)) (hub.comp (hRb.comp hC))
  have hP0 := (hPc i₀).comp hρ
  set Q := (P i₀ ∘ (uncayley ∘ R.onPlane ∘ cayley 1)) ∘ uncayley with hQ
  have hQv : ∀ z ∈ upper, Q z = (P i₀ ∘ uncayley) (R.onPlane z) := fun z hz => by
    simp only [hQ, Function.comp_apply]; rw [cayley_uncayley hz]
  obtain ⟨q1, q2, q3, q4⟩ := hP0.halfPlane
  have hoff : ∀ K' ∈ range K, ∀ z ∈ upper, 0 < infDist (Q z) K' := by
    rintro _ ⟨i, rfl⟩ z hz
    exact ((hK i).isClosed.notMem_iff_infDist_pos (hKne i)).1 fun h => disjoint_left.1 (hKY i) h (q2 hz)
  -- infinity is over the chosen hole, so the intervals over the others are bounded
  have hrs : ∀ i ≠ i₀, ∀ m : Moebius, (∀ z ∈ upper, Q (m.onPlane z) = (P i ∘ uncayley) z) → 0 < m.r * m.s := by
    intro i hi m hm
    set μ := R.comp m with hμd
    have hμQ : ∀ z ∈ upper, (P i₀ ∘ uncayley) (μ.onPlane z) = (P i ∘ uncayley) z := fun z hz => by
      rw [hμd, Moebius.onPlane_comp hz, ← hQv _ (Moebius.onPlane_im hz), hm z hz]
    have hOi := hPl i
    have hl0 : 0 < l i := lt_trans one_pos hOi.one_lt
    have h1lim := (hPl i₀).lim 1 one_pos
    have hval : 0 < infDist ((P i ∘ uncayley) I) (K i₀) := ((hK i₀).isClosed.notMem_iff_infDist_pos (hKne i₀)).1 fun h => disjoint_left.1 (hKY i₀) h ((hPc i).maps (uncayley_mem I_mem_upper))
    have hdet := μ.det
    -- the point over `1` is finite
    have hpr : μ.p - μ.r ≠ 0 := by
      intro h0
      have hr : μ.r ≠ 0 := fun h => by rw [show μ.p = μ.r by linarith, h] at hdet; norm_num at hdet
      have h1 := tendsto_infty_end (m := μ) hOi.one_lt hr
      rw [show μ.p / μ.r = 1 by rw [div_eq_one_iff_eq hr]; linarith] at h1
      have hu := fun n : ℕ => mul_mem_upper (pow_pos hl0 n) I_mem_upper
      exact not_mem_limitSet_of_seq (fun n => Moebius.onPlane_im (hu n)) h1 (fun n => by rw [hμQ _ (hu n)]; exact (hOi.orbit n).1) hval h1lim
    set u := (μ.s - μ.q) / (μ.p - μ.r) with hu
    have hu1 : u * (μ.p - μ.r) = μ.s - μ.q := div_mul_cancel₀ _ hpr
    have hdu : μ.den u * (μ.p - μ.r) = 1 := by simp only [Moebius.den]; linear_combination μ.r * hu1 + hdet
    have hdu0 : μ.den u ≠ 0 := left_ne_zero_of_mul (by rw [hdu]; exact one_ne_zero)
    have hu2 : μ.onLine u = 1 := by rw [Moebius.onLine, div_eq_one_iff_eq hdu0]; simp only [Moebius.den]; linear_combination hu1
    have hu3 : u ∈ limitSet (P i ∘ uncayley) (K i₀) := limitSet_comp hμQ hdu0 (by rw [hu2]; exact h1lim)
    -- and negative
    have hu4 : u < 0 := by
      rcases lt_trichotomy u 0 with h | h | h
      · exact h
      · exfalso
        rw [h] at hu3
        have hlow := (tendsto_low hOi.one_lt).mul_const I
        have hv := fun n : ℕ => mul_mem_upper (inv_pos.2 (pow_pos hl0 n)) I_mem_upper
        exact not_mem_limitSet_of_seq hv (by simpa using hlow) (fun n => (hOi.orbit n).2) hval hu3
      · exact (not_both (hK i₀) (hKne i₀) (hK i) (hKne i) (hKd _ _ (Ne.symm hi)) hu3 (hOi.lim u h)).elim
    set k := (Real.sqrt 2)⁻¹ with hk
    have e1 : μ.p - μ.r = -(2 * k) * m.r := by simp only [hμd, hR, Moebius.comp, toOne, ← hk]; ring
    have e2 : μ.s - μ.q = 2 * k * m.s := by simp only [hμd, hR, Moebius.comp, toOne, ← hk]; ring
    have hr : m.r ≠ 0 := fun h => hpr (by rw [e1, h, mul_zero])
    have e3 : m.s = -u * m.r := by
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0) ?_
      rw [e1, e2] at hu1; linear_combination -hu1
    rw [e3]
    have h5 : 0 < -u := by linarith
    have h6 : m.r * (-u * m.r) = -u * m.r ^ 2 := by ring
    rw [h6]; positivity
  -- the marks
  have hmark : ∀ i ≠ i₀, ∃ L ∈ marks Q (range K), Ioo L.a L.b ⊆ overHole Q (K i) := by
    intro i hi
    obtain ⟨g, hg, hgP⟩ := exists_aut (hPc i₀) (hPc i) hY hYc
    obtain ⟨μ, hμ⟩ := exists_moebius hg
    have hμQ : ∀ z ∈ upper, (P i₀ ∘ uncayley) (μ.onPlane z) = (P i ∘ uncayley) z := fun z hz => by
      have h1 := hμ _ (uncayley_mem hz)
      rw [cayley_uncayley hz] at h1
      rw [Function.comp_apply, Function.comp_apply, ← h1, uncayley_cayley (hg.mapsTo (uncayley_mem hz)), hgP _ (uncayley_mem hz)]
    have hm : ∀ z ∈ upper, Q ((R.inv.comp μ).onPlane z) = (P i ∘ uncayley) z := fun z hz => by
      have h1 : 0 < (μ.onPlane z).im := Moebius.onPlane_im hz
      have h2 : R.onPlane (R.inv.onPlane (μ.onPlane z)) = μ.onPlane z := by have := Moebius.onPlane_inv (g := R.inv) (z := μ.onPlane z) h1; rwa [Moebius.inv_inv] at this
      rw [Moebius.onPlane_comp hz, hQv _ (Moebius.onPlane_im h1), h2, hμQ z hz]
    obtain ⟨L, h1, h2, -⟩ := mark_of_overRay (hPl i) (mem_range_self i) hm (hrs i hi _ hm) hoff
    exact ⟨L, h1, h2⟩
  -- two different marks
  have hNR : NotRing Q (range K) := by
    obtain ⟨i₁, i₂, h1, h2, h12⟩ := h3
    obtain ⟨L₁, m1, o1⟩ := hmark i₁ h1
    obtain ⟨L₂, m2, o2⟩ := hmark i₂ h2
    -- marks with a common inner point are equal
    have heq : ∀ {A B : Seg}, A ∈ marks Q (range K) → B ∈ marks Q (range K) → ∀ x, x ∈ Ioo A.a A.b → x ∈ Ioo B.a B.b → A = B := by
      intro A B hA hB x hx hx'
      obtain ⟨⟨K₁, k1, a1⟩, a2, -⟩ := hA
      obtain ⟨⟨K₂, k2, b1⟩, b2, -⟩ := hB
      refine Seg.ext (le_antisymm (not_lt.1 fun h => (a2 K₂ k2).1 (b1 ⟨h, hx.1.trans hx'.2⟩)) (not_lt.1 fun h => (b2 K₁ k1).1 (a1 ⟨h, hx'.1.trans hx.2⟩)))
        (le_antisymm (not_lt.1 fun h => (b2 K₁ k1).2 (a1 ⟨hx.1.trans hx'.2, h⟩)) (not_lt.1 fun h => (a2 K₂ k2).2 (b1 ⟨hx'.1.trans hx.2, h⟩)))
    have hne : L₁ ≠ L₂ := by
      intro e
      have hx : (L₁.a + L₁.b) / 2 ∈ Ioo L₁.a L₁.b := ⟨by linarith [L₁.lt], by linarith [L₁.lt]⟩
      exact not_both (hK i₁) (hKne i₁) (hK i₂) (hKne i₂) (hKd _ _ h12) (interior_subset (o1 hx)) (interior_subset (o2 (e ▸ hx)))
    intro M hM
    obtain ⟨N, hN, hNM⟩ : ∃ N ∈ marks Q (range K), N ≠ M := by
      by_cases h : L₁ = M
      · exact ⟨L₂, m2, fun e => hne (h.trans e.symm)⟩
      · exact ⟨L₁, m1, h⟩
    -- the far end of the other mark
    by_cases h : N.b ≤ M.b
    · refine ⟨N.a, fun ht => ?_, fun K' hK' => (hN.2.1 K' hK').1⟩
      have hx : (N.a + N.b) / 2 ∈ Ioo N.a N.b := ⟨by linarith [N.lt], by linarith [N.lt]⟩
      exact hNM (heq hN hM _ hx ⟨lt_of_le_of_lt ht.1 hx.1, hx.2.trans_le h⟩)
    · exact ⟨N.b, fun ht => h ht.2, fun K' hK' => (hN.2.1 K' hK').2⟩
  exact ⟨Q, markedCover_marks q1 hNR q4, q2, q3, hmark, ⟨_, hP0, rfl⟩, hrs, apart_marks hNR, hNR⟩

end

end MLC.Waves

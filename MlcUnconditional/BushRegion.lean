import MlcUnconditional.BushDisc

/-!
# The region of short curves around a continuum

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

`ρ ≥ lam > 0` is a continuous metric. `Short ρ K s z`: the point `z` is joined with `K` by a curve of `ρ`-length less than `s`. A curve is given with a bound `v` for its speed.

* `isOpen_short`, `isPreconnected_short`: the set of these points is open and connected, and contains `K`.
* `Curve.sub_le`: a function `u` changes along a curve at most by its length for the metric `‖∇u‖ + lam`; `Curve.piece`: so short curves from `K`, where `u = 1`, do not meet `A`, where `u = 0`.
* **`exists_region`**: the region of short curves around a continuum whose loops around the sets `A j` are not small does not enclose any `A j`.
-/

open Set Filter Topology Metric Complex MeasureTheory intervalIntegral

namespace MLC.Waves

open MLC.Tiles

noncomputable section

variable {ρ u : ℂ → ℝ} {K A : Set ℂ} {s lam : ℝ} {z : ℂ}

lemma integrable_congr_uIoc {f g : ℝ → ℝ} {a b : ℝ} (h : IntervalIntegrable f volume a b) (e : EqOn f g (uIoc a b)) : IntervalIntegrable g volume a b :=
  h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun _ hx => e hx))

lemma integral_congr_uIoc {f g : ℝ → ℝ} {a b : ℝ} (e : EqOn f g (uIoc a b)) : ∫ t in a..b, f t = ∫ t in a..b, g t := integral_congr_ae (.of_forall fun _ hx => e hx)

/-- A curve from `K` to `z` on `[0, T]` with speed at most `v`, of `ρ`-length less than `s`. -/
structure Curve (ρ : ℂ → ℝ) (K : Set ℂ) (s : ℝ) (z : ℂ) (T : ℝ) (γ : ℝ → ℂ) (v : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  cont : ContinuousOn γ (Icc 0 T)
  int : IntervalIntegrable v volume 0 T
  nonneg : ∀ t, 0 ≤ v t
  speed : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (γ a) (γ b) ≤ ∫ t in a..b, v t
  first : γ 0 ∈ K
  last : γ T = z
  short : ∫ t in (0 : ℝ)..T, ρ (γ t) * v t < s

/-- The point `z` is joined with `K` by a short curve. -/
def Short (ρ : ℂ → ℝ) (K : Set ℂ) (s : ℝ) (z : ℂ) : Prop := ∃ T γ v, Curve ρ K s z T γ v

variable {T : ℝ} {γ : ℝ → ℂ} {v : ℝ → ℝ}

lemma Curve.intervalIntegrable (h : Curve ρ K s z T γ v) (hρ : Continuous ρ) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) : IntervalIntegrable (fun t => ρ (γ t) * v t) volume a b := by
  have h1 : IntervalIntegrable v volume a b := h.int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le h.time]; exact Icc_subset_Icc ha.1 hb.2)
  refine h1.continuousOn_mul ?_
  rw [uIcc_of_le hab]
  exact hρ.comp_continuousOn (h.cont.mono (Icc_subset_Icc ha.1 hb.2))

/-- An initial part of a short curve. -/
lemma Curve.initial (h : Curve ρ K s z T γ v) (hρ : Continuous ρ) (hρ0 : ∀ z, 0 ≤ ρ z) {t : ℝ} (ht : t ∈ Icc 0 T) : Curve ρ K s (γ t) t γ v := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.time⟩
  have hT : T ∈ Icc 0 T := ⟨h.time, le_rfl⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  refine ⟨ht.1, h.cont.mono hsub, h.int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le h.time]; exact hsub), h.nonneg, fun a ha b hb => h.speed a (hsub ha) b (hsub hb), h.first, rfl, lt_of_le_of_lt ?_ h.short⟩
  rw [← integral_add_adjacent_intervals (h.intervalIntegrable hρ h0 ht ht.1) (h.intervalIntegrable hρ ht hT ht.2)]
  have : 0 ≤ ∫ r in t..T, ρ (γ r) * v r := integral_nonneg ht.2 fun r _ => mul_nonneg (hρ0 _) (h.nonneg r)
  linarith

/-- The Euclidean size of a short curve. -/
lemma Curve.dist_le (h : Curve ρ K s z T γ v) (hρ : Continuous ρ) (hlam : 0 < lam) (hρl : ∀ z, lam ≤ ρ z) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) : dist (γ a) (γ b) < s / lam := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.time⟩
  have hT : T ∈ Icc 0 T := ⟨h.time, le_rfl⟩
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => hlam.le.trans (hρl z)
  rw [lt_div_iff₀' hlam]
  have hv : IntervalIntegrable v volume a b := h.int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le h.time]; exact Icc_subset_Icc ha.1 hb.2)
  have h1 : lam * ∫ t in a..b, v t ≤ ∫ t in a..b, ρ (γ t) * v t := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on hab (hv.const_mul lam) (h.intervalIntegrable hρ ha hb hab) fun t _ => mul_le_mul_of_nonneg_right (hρl _) (h.nonneg t)
  have h2 : ∫ t in a..b, ρ (γ t) * v t ≤ ∫ t in (0 : ℝ)..T, ρ (γ t) * v t := by
    rw [← integral_add_adjacent_intervals (h.intervalIntegrable hρ h0 ha ha.1) (h.intervalIntegrable hρ ha hT ha.2), ← integral_add_adjacent_intervals (h.intervalIntegrable hρ ha hb hab) (h.intervalIntegrable hρ hb hT hb.2)]
    have e1 : 0 ≤ ∫ r in (0 : ℝ)..a, ρ (γ r) * v r := integral_nonneg ha.1 fun r _ => mul_nonneg (hρ0 _) (h.nonneg r)
    have e2 : 0 ≤ ∫ r in b..T, ρ (γ r) * v r := integral_nonneg hb.2 fun r _ => mul_nonneg (hρ0 _) (h.nonneg r)
    linarith
  calc lam * dist (γ a) (γ b) ≤ lam * ∫ t in a..b, v t := mul_le_mul_of_nonneg_left (h.speed a ha b hb hab) hlam.le
    _ ≤ _ := h1.trans h2
    _ < s := h.short

/-- The points of `K` are short. -/
lemma short_of_mem (hs : 0 < s) (hz : z ∈ K) : Short ρ K s z := ⟨0, fun _ => z, fun _ => 0, le_rfl, continuousOn_const, by simp, fun _ => le_rfl, fun a _ b _ _ => by simp, hz, rfl, by simpa using hs⟩

/-- **The set of the short points is connected.** -/
theorem isPreconnected_short (hρ : Continuous ρ) (hρ0 : ∀ z, 0 ≤ ρ z) (hK : IsPreconnected K) (hKn : K.Nonempty) (hs : 0 < s) : IsPreconnected {z | Short ρ K s z} := by
  obtain ⟨x, hx⟩ := hKn
  refine isPreconnected_of_forall x fun z hz => ?_
  obtain ⟨T, γ, v, h⟩ := hz
  refine ⟨K ∪ γ '' Icc 0 T, union_subset (fun w hw => short_of_mem hs hw) ?_, .inl hx, .inr ⟨T, ⟨h.time, le_rfl⟩, h.last⟩, hK.union _ h.first ⟨0, ⟨le_rfl, h.time⟩, rfl⟩ (isPreconnected_Icc.image _ h.cont)⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, γ, v, h.initial hρ hρ0 ht⟩

/-- A curve with a segment after it. -/
def joinSeg (γ : ℝ → ℂ) (T : ℝ) (z w : ℂ) : ℝ → ℂ := fun t => γ (min t T) + ((max (t - T) 0 : ℝ) : ℂ) * (w - z)

/-- **A short curve can be extended by a short segment.** -/
theorem Curve.extend (h : Curve ρ K s z T γ v) (hρ : Continuous ρ) {w : ℂ} (hw : (∫ t in (0 : ℝ)..T, ρ (γ t) * v t) + (∫ t in (0 : ℝ)..1, ρ (z + (t : ℂ) * (w - z))) * dist z w < s) : Short ρ K s w := by
  classical
  have hT := h.time
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  set γ' := joinSeg γ T z w with hγ'
  set v' : ℝ → ℝ := fun t => if t ≤ T then v t else dist z w with hv'
  have e1 : ∀ t ≤ T, γ' t = γ t := fun t ht => by simp [hγ', joinSeg, min_eq_left ht, max_eq_right (sub_nonpos.2 ht)]
  have e2 : ∀ t, T ≤ t → γ' t = z + ((t - T : ℝ) : ℂ) * (w - z) := fun t ht => by simp [hγ', joinSeg, min_eq_right ht, max_eq_left (sub_nonneg.2 ht), h.last]
  have i1 : EqOn v v' (uIoc 0 T) := fun t ht => by rw [uIoc_of_le hT] at ht; simp only [hv']; rw [ite_eq_left ht.2]
  have i2 : EqOn (fun _ => dist z w) v' (uIoc T (T + 1)) := fun t ht => by rw [uIoc_of_le (by linarith)] at ht; simp only [hv']; rw [ite_eq_right (not_le.2 ht.1)]
  have j1 : IntervalIntegrable v' volume 0 T := integrable_congr_uIoc h.int i1
  have j2 : IntervalIntegrable v' volume T (T + 1) := integrable_congr_uIoc intervalIntegrable_const i2
  have hdist : ∀ a b, T ≤ a → a ≤ b → dist (γ' a) (γ' b) ≤ (b - a) * dist z w := fun a b ha hab => by
    rw [e2 a ha, e2 b (ha.trans hab), dist_eq_norm, dist_eq_norm, norm_sub_rev z w]
    have : z + ((a - T : ℝ) : ℂ) * (w - z) - (z + ((b - T : ℝ) : ℂ) * (w - z)) = ((a - b : ℝ) : ℂ) * (w - z) := by push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  have k1 : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → ∫ t in a..b, v' t = ∫ t in a..b, v t := fun a b ha hb hab => integral_congr_uIoc fun t ht => (i1 (by
    rw [uIoc_of_le hab] at ht; rw [uIoc_of_le hT]; exact ⟨ha.1.trans_lt ht.1, ht.2.trans hb.2⟩)).symm
  have k2 : ∀ a b, T ≤ a → a ≤ b → ∫ t in a..b, v' t = (b - a) * dist z w := fun a b ha hab => by
    have : ∫ t in a..b, v' t = ∫ t in a..b, dist z w := integral_congr_uIoc fun t ht => by
      rw [uIoc_of_le hab] at ht; simp only [hv']; rw [ite_eq_right (not_le.2 (ha.trans_lt ht.1))]
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨T + 1, γ', v', by linarith, ?_, j1.trans j2, fun t => ?_, fun a ha b hb hab => ?_, ?_, ?_, ?_⟩
  · -- continuity
    have h1 : ContinuousOn (fun t : ℝ => γ (min t T)) (Icc 0 (T + 1)) := h.cont.comp (by fun_prop) fun t ht => ⟨le_min ht.1 hT, min_le_right _ _⟩
    exact h1.add (by fun_prop)
  · simp only [hv']; split_ifs; exacts [h.nonneg t, dist_nonneg]
  · rcases le_total b T with hbT | hbT
    · rw [e1 a (hab.trans hbT), e1 b hbT, k1 a b ⟨ha.1, hab.trans hbT⟩ ⟨hb.1, hbT⟩ hab]; exact h.speed a ⟨ha.1, hab.trans hbT⟩ b ⟨hb.1, hbT⟩ hab
    rcases le_total a T with haT | haT
    · have q1 := h.speed a ⟨ha.1, haT⟩ T hTT haT
      have q2 := hdist T b le_rfl hbT
      rw [← k1 a T ⟨ha.1, haT⟩ hTT haT, ← e1 a haT, ← e1 T le_rfl] at q1
      rw [← k2 T b le_rfl hbT] at q2
      have q3 : IntervalIntegrable v' volume a T := j1.mono_set (by rw [uIcc_of_le haT, uIcc_of_le hT]; exact Icc_subset_Icc ha.1 le_rfl)
      have q4 : IntervalIntegrable v' volume T b := j2.mono_set (by rw [uIcc_of_le hbT, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hb.2)
      rw [← integral_add_adjacent_intervals q3 q4]
      exact (dist_triangle _ _ _).trans (add_le_add q1 q2)
    · rw [k2 a b haT hab]; exact hdist a b haT hab
  · rw [e1 0 hT]; exact h.first
  · rw [e2 _ (by linarith)]; simp
  · -- the length
    have q1 : IntervalIntegrable (fun t => ρ (γ' t) * v' t) volume 0 T := integrable_congr_uIoc (h.intervalIntegrable hρ ⟨le_rfl, hT⟩ hTT hT) fun t ht => by
      have ht' : t ≤ T := by rw [uIoc_of_le hT] at ht; exact ht.2
      show ρ (γ t) * v t = ρ (γ' t) * v' t
      rw [e1 t ht', i1 ht]
    have q2 : EqOn (fun t : ℝ => ρ (z + ((t - T : ℝ) : ℂ) * (w - z)) * dist z w) (fun t => ρ (γ' t) * v' t) (uIoc T (T + 1)) := fun t ht => by
      have ht' : T ≤ t := by rw [uIoc_of_le (by linarith)] at ht; exact ht.1.le
      show _ = ρ (γ' t) * v' t
      rw [e2 t ht', ← i2 ht]
    have q3 : IntervalIntegrable (fun t => ρ (γ' t) * v' t) volume T (T + 1) := integrable_congr_uIoc ((by fun_prop : Continuous fun t : ℝ => ρ (z + ((t - T : ℝ) : ℂ) * (w - z)) * dist z w).intervalIntegrable _ _) q2
    rw [← integral_add_adjacent_intervals q1 q3, ← integral_congr_uIoc q2, intervalIntegral.integral_mul_const]
    have q4 : ∫ t in (0 : ℝ)..T, ρ (γ' t) * v' t = ∫ t in (0 : ℝ)..T, ρ (γ t) * v t := integral_congr_uIoc fun t ht => by
      have ht' : t ≤ T := by rw [uIoc_of_le hT] at ht; exact ht.2
      show ρ (γ' t) * v' t = ρ (γ t) * v t
      rw [e1 t ht', i1 ht]
    have q5 : ∫ t in T..(T + 1), ρ (z + ((t - T : ℝ) : ℂ) * (w - z)) = ∫ t in (0 : ℝ)..1, ρ (z + (t : ℂ) * (w - z)) := by
      have := intervalIntegral.integral_comp_sub_right (fun t : ℝ => ρ (z + (t : ℂ) * (w - z))) T (a := T) (b := T + 1)
      rw [this, sub_self, add_sub_cancel_left]
    rw [q4, q5]; exact hw

/-- **The set of the short points is open.** -/
theorem isOpen_short (hρ : Continuous ρ) : IsOpen {z | Short ρ K s z} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨T, γ, v, h⟩
  have h1 : Continuous fun w : ℂ => (∫ t in (0 : ℝ)..T, ρ (γ t) * v t) + (∫ t in (0 : ℝ)..1, ρ (z + (t : ℂ) * (w - z))) * dist z w := by
    refine continuous_const.add (Continuous.mul ?_ (by fun_prop))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun w (t : ℝ) => ρ (z + (t : ℂ) * (w - z))) (by fun_prop) 0 1
  have h2 := h1.continuousAt (x := z)
  have h3 : (∫ t in (0 : ℝ)..T, ρ (γ t) * v t) + (∫ t in (0 : ℝ)..1, ρ (z + (t : ℂ) * (z - z))) * dist z z < s := by rw [dist_self, mul_zero, add_zero]; exact h.short
  filter_upwards [h2.eventually (gt_mem_nhds h3)] with w hw using h.extend hρ hw

/-- The metric `‖∇u‖ + lam`. -/
def gradMetric (u : ℂ → ℝ) (lam : ℝ) (z : ℂ) : ℝ := ‖fderiv ℝ u z‖ + lam

lemma continuous_gradMetric (hu : ContDiff ℝ 1 u) (lam : ℝ) : Continuous (gradMetric u lam) := (hu.continuous_fderiv one_ne_zero).norm.add continuous_const

/-- **The change of `u` along a curve** is at most its length for the metric `‖∇u‖ + lam`. -/
theorem Curve.sub_le (h : Curve (gradMetric u lam) K s z T γ v) (hu : ContDiff ℝ 1 u) (hlam : 0 < lam) {t : ℝ} (ht : t ∈ Icc 0 T) : u (γ 0) - u (γ t) ≤ ∫ r in (0 : ℝ)..t, gradMetric u lam (γ r) * v r := by
  have hρ := continuous_gradMetric hu lam
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.time⟩
  have hint : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → IntervalIntegrable (fun r => gradMetric u lam (γ r) * v r) volume a b := fun a ha b hb hab => h.intervalIntegrable hρ ha hb hab
  set A : Set ℝ := {t | u (γ 0) - u (γ t) ≤ ∫ r in (0 : ℝ)..t, gradMetric u lam (γ r) * v r} with hA
  have hcl : IsClosed (A ∩ Icc 0 T) := by
    have h1 : ContinuousOn (fun t => u (γ 0) - u (γ t)) (Icc 0 T) := continuousOn_const.sub (hu.continuous.comp_continuousOn h.cont)
    have h2 : ContinuousOn (fun t => ∫ r in (0 : ℝ)..t, gradMetric u lam (γ r) * v r) (Icc 0 T) := by
      have := continuousOn_primitive_interval' (hint 0 h0 T ⟨h.time, le_rfl⟩ h.time) (by rw [uIcc_of_le h.time]; exact h0)
      rwa [uIcc_of_le h.time] at this
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le h1 h2
  have hsub : Icc 0 T ⊆ A := by
    refine hcl.Icc_subset_of_forall_exists_gt (by rw [hA, mem_ofPred_eq, sub_self, intervalIntegral.integral_same]) fun x hx y hy => ?_
    have hxI : x ∈ Icc 0 T := ⟨hx.2.1, hx.2.2.le⟩
    -- near `γ x` the change of `u` is almost at most its derivative
    have hd := (hu.differentiable one_ne_zero (γ x)).hasFDerivAt
    have h1 : ∀ᶠ w in 𝓝 (γ x), u (γ x) - u w ≤ (‖fderiv ℝ u (γ x)‖ + lam / 2) * dist (γ x) w := by
      filter_upwards [hd.isLittleO.def (half_pos hlam)] with w hw
      have h2 : |u w - u (γ x) - fderiv ℝ u (γ x) (w - γ x)| ≤ lam / 2 * ‖w - γ x‖ := by simpa [Real.norm_eq_abs] using hw
      have h3 := (fderiv ℝ u (γ x)).le_opNorm (w - γ x)
      rw [Real.norm_eq_abs] at h3
      have h4 := (abs_le.1 h2).1
      have h5 := (abs_le.1 h3).1
      rw [dist_comm, dist_eq_norm]; linarith
    have h2 : ∀ᶠ w in 𝓝 (γ x), ‖fderiv ℝ u (γ x)‖ + lam / 2 < gradMetric u lam w := by
      refine hρ.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖fderiv ℝ u (γ x)‖ + lam; linarith
    have h3 := (h.cont x hxI).eventually (h1.and h2)
    rw [eventually_nhdsWithin_iff] at h3
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
    have hxy : x < y := hy
    set x' := min (min (x + ε / 2) y) T with hx'
    have hxx' : x < x' := lt_min (lt_min (by linarith) hxy) hx.2.2
    have hx'I : x' ∈ Icc 0 T := ⟨hxI.1.trans hxx'.le, min_le_right _ _⟩
    refine ⟨x', ?_, hxx', (min_le_left _ _).trans (min_le_right _ _)⟩
    have hnear : ∀ r ∈ Icc x x', u (γ x) - u (γ r) ≤ (‖fderiv ℝ u (γ x)‖ + lam / 2) * dist (γ x) (γ r) ∧ ‖fderiv ℝ u (γ x)‖ + lam / 2 < gradMetric u lam (γ r) := fun r hr => by
      refine h4 ?_ ⟨hxI.1.trans hr.1, hr.2.trans hx'I.2⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
      have := (min_le_left (min (x + ε / 2) y) T).trans (min_le_left _ _)
      linarith [hr.2]
    have h5 := (hnear x' ⟨hxx'.le, le_rfl⟩).1
    have hv : IntervalIntegrable v volume x x' := h.int.mono_set (by rw [uIcc_of_le hxx'.le, uIcc_of_le h.time]; exact Icc_subset_Icc hxI.1 hx'I.2)
    have hc0 : 0 ≤ ‖fderiv ℝ u (γ x)‖ + lam / 2 := by positivity
    have h6 : (‖fderiv ℝ u (γ x)‖ + lam / 2) * dist (γ x) (γ x') ≤ ∫ r in x..x', gradMetric u lam (γ r) * v r := by
      refine (mul_le_mul_of_nonneg_left (h.speed x hxI x' hx'I hxx'.le) hc0).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on hxx'.le (hv.const_mul _) (hint x hxI x' hx'I hxx'.le) fun r hr => mul_le_mul_of_nonneg_right (hnear r hr).2.le (h.nonneg r)
    have h7 : u (γ 0) - u (γ x) ≤ ∫ r in (0 : ℝ)..x, gradMetric u lam (γ r) * v r := hx.1
    show u (γ 0) - u (γ x') ≤ ∫ r in (0 : ℝ)..x', gradMetric u lam (γ r) * v r
    rw [← integral_add_adjacent_intervals (hint 0 h0 x hxI hxI.1) (hint x hxI x' hx'I hxx'.le)]
    linarith
  exact hsub ht

/-- The image of a short curve is a small piece. -/
theorem Curve.piece {d : ℝ} (h : Curve (gradMetric u lam) K s z T γ v) (hu : ContDiff ℝ 1 u) (hlam : 0 < lam) (hs1 : s ≤ 1) (hK1 : ∀ w ∈ K, u w = 1) (hA0 : ∀ w ∈ A, u w = 0) (hd : s / lam < d / 4) : Piece K A d z (γ '' Icc 0 T) := by
  have hρ := continuous_gradMetric hu lam
  have hρl : ∀ z, lam ≤ gradMetric u lam z := fun z => le_add_of_nonneg_left (norm_nonneg _)
  have hρ0 : ∀ z, 0 ≤ gradMetric u lam z := fun z => hlam.le.trans (hρl z)
  have hT : T ∈ Icc 0 T := ⟨h.time, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.time⟩
  refine ⟨isCompact_Icc.image_of_continuousOn h.cont, isPreconnected_Icc.image _ h.cont, ⟨T, hT, h.last⟩, ⟨γ 0, ⟨0, h0, rfl⟩, h.first⟩, disjoint_left.2 ?_, ?_⟩
  · rintro _ hw ⟨t, ht, rfl⟩
    have h1 := h.sub_le hu hlam ht
    rw [hK1 _ h.first, hA0 _ hw] at h1
    have h2 := (h.initial hρ hρ0 ht).short
    linarith
  · have hpos : 0 ≤ s / lam := by
      have := h.dist_le hρ hlam hρl hT hT le_rfl
      rw [dist_self] at this; exact this.le
    refine lt_of_le_of_lt (diam_le_of_forall_dist_le hpos ?_) hd
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases le_total a b with hab | hab
    · exact (h.dist_le hρ hlam hρl ha hb hab).le
    · rw [dist_comm]; exact (h.dist_le hρ hlam hρl hb ha hab).le

/-- **The region around a continuum.** `K` is a compact connected set such that no small set together with it separates one of the connected sets `A j` from infinity, and `u` is a smooth function with `u = 1` on `K` and `u = 0` on the `A j`. The set `V` of the points that are joined with `K` by curves of length less than `1 / 4` for the metric `‖∇u‖ + 4 / d` is open and connected, does not meet the `A j`, and no compact subset of it separates them from infinity. -/
theorem exists_region {ι : Type*} {A : ι → Set ℂ} {d : ℝ} (hK : IsCompact K) (hKc : IsPreconnected K) (hKn : K.Nonempty) (hAc : ∀ j, IsPreconnected (A j)) (hAK : ∀ j, Disjoint (A j) K) (hd : 0 < d)
    (hloop : ∀ (T : Set ℂ) (j : ι), IsCompact T → Disjoint (A j) (K ∪ T) → Disjoint (A j) (outer (K ∪ T)) → d ≤ diam T) (hu : ContDiff ℝ 1 u) (hK1 : ∀ w ∈ K, u w = 1) (hA0 : ∀ j, ∀ w ∈ A j, u w = 0) :
    IsOpen {z | Short (gradMetric u (4 / d)) K (1 / 4) z} ∧ IsPreconnected {z | Short (gradMetric u (4 / d)) K (1 / 4) z} ∧ K ⊆ {z | Short (gradMetric u (4 / d)) K (1 / 4) z} ∧ (∀ z, Short (gradMetric u (4 / d)) K (1 / 4) z → infDist z K ≤ d / 4) ∧
      (∀ j, Disjoint (A j) {z | Short (gradMetric u (4 / d)) K (1 / 4) z}) ∧ ∀ j, ∀ C ⊆ {z | Short (gradMetric u (4 / d)) K (1 / 4) z}, IsCompact C → A j ⊆ outer C := by
  have hlam : 0 < 4 / d := by positivity
  have hρ := continuous_gradMetric hu (4 / d)
  have hρl : ∀ z, 4 / d ≤ gradMetric u (4 / d) z := fun z => le_add_of_nonneg_left (norm_nonneg _)
  have hsz : (1 / 4 : ℝ) / (4 / d) < d / 4 := by rw [div_div_eq_mul_div]; linarith
  have hp : ∀ j z, Short (gradMetric u (4 / d)) K (1 / 4) z → ∃ T, Piece K (A j) d z T := fun j z ⟨T, γ, v, h⟩ => ⟨_, h.piece hu hlam (by norm_num) hK1 (hA0 j) hsz⟩
  have hop : IsOpen {z | Short (gradMetric u (4 / d)) K (1 / 4) z} := isOpen_short hρ
  refine ⟨hop, isPreconnected_short hρ (fun z => hlam.le.trans (hρl z)) hKc hKn (by norm_num), fun z hz => short_of_mem (by norm_num) hz, ?_, fun j => disjoint_left.2 fun z hz hzV => ?_, fun j C hCV hC => ?_⟩
  · rintro z ⟨T, γ, v, h⟩
    have h1 := h.dist_le hρ hlam hρl ⟨le_rfl, h.time⟩ ⟨h.time, le_rfl⟩ h.time
    rw [h.last, dist_comm] at h1
    exact (infDist_le_dist_of_mem h.first).trans (h1.trans hsz).le
  · obtain ⟨T, h⟩ := hp j z hzV
    exact disjoint_left.1 h.off hz h.mem
  · exact subset_outer_of_pieces hK hKc (hAc j) (hAK j) hd (fun T => hloop T j) hop (fun z hz => hp j z hz) hC hCV

end

end MLC.Waves

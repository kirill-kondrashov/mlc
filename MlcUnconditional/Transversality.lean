import Mathlib

/-!
# The multiplier of a neutral cycle moves with the parameter

Let `b_k` be a cycle of `f(z) = z² + c` of period `p`, `b_{k+1} = b_k² + c`, whose multiplier `∏ 2 b_k` has absolute value `1`. Let `r_{k+1} = r_k / (2 b_k) - 1 / (2 b_k²)`.

**`sum_ne_zero`: then `∑ r_k ≠ 0`.** This sum is the logarithmic derivative of the multiplier with respect to `c` (`Mlc`-side file `NeutralCharts.lean`). The fact is due to Douady and Hubbard; the proof with quadratic differentials is known (Levin, Epstein). Here it is written with integrals over plane sets only, and this file imports only Mathlib.

The proof. If the sum is `0`, the function `q(z) = ∑ (1 / (z - b_k)² + r_k / (z - b_k))` satisfies `4 z² q(f z) = q(z) + q(-z)`: it is its own push-forward. So `∫_S |q| ≤ ∫_{f⁻¹ S} |q|` for all `S`. Take for `S` a large disc without small discs `N` about the cycle, whose radii are in the proportion of the derivatives.
Then `∫ |q|` over the large disc without its preimage is at most the integral over `N ∖ f⁻¹ N`, which is as small as we like. So `q = 0` near `∞`, and hence everywhere, but it has poles.
-/

open Set MeasureTheory Metric Filter Topology Complex
open scoped ENNReal

namespace MLC.Neutral

variable {p : ℕ} [NeZero p]

/-- A recurrence along a cycle has a solution if it closes up. -/
lemma exists_cyclic {α : Type*} (F : ZMod p → α → α) (x₀ : α) (h : Nat.rec x₀ (fun n x => F n x) p = x₀) : ∃ x : ZMod p → α, x 0 = x₀ ∧ ∀ k, x (k + 1) = F k (x k) := by
  let y : ℕ → α := fun n => Nat.rec x₀ (fun n x => F n x) n
  have hy : ∀ n, y (n + 1) = F n (y n) := fun _ => rfl
  refine ⟨fun k => y k.val, by simp [y], fun k => ?_⟩
  have hk : ((k.val : ℕ) : ZMod p) = k := ZMod.natCast_zmod_val k
  show y (k + 1).val = F k (y k.val)
  have h1 : (k + 1).val = (k.val + 1) % p := by rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rcases (Nat.succ_le_of_lt (ZMod.val_lt k)).eq_or_lt with h2 | h2
  · have h3 : y (k.val + 1) = x₀ := by rw [show k.val + 1 = p from h2]; exact h
    rw [h1, show k.val + 1 = p from h2, Nat.mod_self]
    have h4 := hy k.val
    rw [h3, hk] at h4
    exact h4
  · rw [h1, Nat.mod_eq_of_lt h2, hy, hk]

variable (b r : ZMod p → ℂ)

/-- The quadratic differential. -/
noncomputable def q (z : ℂ) : ℂ := ∑ k, (1 / (z - b k) ^ 2 + r k / (z - b k))

variable {b r} {c : ℂ}

omit [NeZero p] in
/-- One term is continuous off its pole. -/
lemma continuousAt_term (w s : ℂ) {x : ℂ} (h : x ≠ w) : ContinuousAt (fun z : ℂ => 1 / (z - w) ^ 2 + s / (z - w)) x := by
  have h1 : x - w ≠ 0 := sub_ne_zero.2 h
  have h2 : ContinuousAt (fun z : ℂ => z - w) x := by fun_prop
  have h3 : ContinuousAt (fun z : ℂ => (z - w)⁻¹) x := h2.inv₀ h1
  have h4 : (fun z : ℂ => 1 / (z - w) ^ 2 + s / (z - w)) = fun z => (z - w)⁻¹ ^ 2 + s * (z - w)⁻¹ := by
    funext z; rw [one_div, inv_pow, div_eq_mul_inv]
  rw [h4]
  exact (h3.pow 2).add (h3.const_mul s)

/-- The terms other than the one of `k`. -/
noncomputable def rest (b r : ZMod p → ℂ) (k : ZMod p) (z : ℂ) : ℂ := ∑ j ∈ Finset.univ.erase k, (1 / (z - b j) ^ 2 + r j / (z - b j))

lemma q_eq_rest (k : ZMod p) (z : ℂ) : q b r z = 1 / (z - b k) ^ 2 + r k / (z - b k) + rest b r k z := (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm

lemma continuousAt_rest (hinj : Function.Injective b) (k : ZMod p) : ContinuousAt (rest b r k) (b k) :=
  tendsto_finsetSum _ fun j hj => continuousAt_term (b j) (r j) fun h => (Finset.ne_of_mem_erase hj) (hinj h).symm

lemma continuousAt_q {z : ℂ} (h : ∀ k, z ≠ b k) : ContinuousAt (q b r) z := tendsto_finsetSum _ fun k _ => continuousAt_term (b k) (r k) (h k)

lemma differentiableAt_q {z : ℂ} (h : ∀ k, z ≠ b k) : DifferentiableAt ℂ (q b r) z := by
  have h1 : ∀ k ∈ Finset.univ, DifferentiableAt ℂ (fun z : ℂ => 1 / (z - b k) ^ 2 + r k / (z - b k)) z := fun k _ => by
    have h2 : z - b k ≠ 0 := sub_ne_zero.2 (h k)
    have h3 : DifferentiableAt ℂ (fun z : ℂ => (z - b k)⁻¹) z := (differentiableAt_id.sub_const (b k)).inv h2
    have h4 : (fun z : ℂ => 1 / (z - b k) ^ 2 + r k / (z - b k)) = fun z => (z - b k)⁻¹ ^ 2 + r k * (z - b k)⁻¹ := by
      funext z; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [h4]
    exact (h3.fun_pow 2).fun_add (h3.const_mul (r k))
  exact DifferentiableAt.fun_sum h1

/-- One term under the push-forward. -/
lemma term_push {z w s : ℂ} (hw : w ≠ 0) (h1 : z - w ≠ 0) (h2 : z + w ≠ 0) :
    (1 / (z - w) ^ 2 + s / (z - w)) + (1 / (-z - w) ^ 2 + s / (-z - w)) =
      4 * z ^ 2 * (1 / (z ^ 2 + c - (w ^ 2 + c)) ^ 2 + (s / (2 * w) - 1 / (2 * w ^ 2)) / (z ^ 2 + c - (w ^ 2 + c))) - 4 * (s / (2 * w) - 1 / (2 * w ^ 2)) := by
  have e1 : z ^ 2 + c - (w ^ 2 + c) = (z - w) * (z + w) := by ring
  have e2 : -z - w = -(z + w) := by ring
  rw [e1, e2]
  field_simp
  ring

/-- **The function is its own push-forward if the sum is `0`.** -/
lemma push_eq (hb : ∀ k, b (k + 1) = b k ^ 2 + c) (hr : ∀ k, r (k + 1) = r k / (2 * b k) - 1 / (2 * b k ^ 2)) (h0 : ∀ k, b k ≠ 0) (hs : ∑ k, r k = 0) {z : ℂ} (h1 : ∀ k, z ≠ b k) (h2 : ∀ k, z ≠ -b k) :
    q b r z + q b r (-z) = 4 * z ^ 2 * q b r (z ^ 2 + c) := by
  have e1 : q b r (z ^ 2 + c) = ∑ k, (1 / (z ^ 2 + c - b (k + 1)) ^ 2 + r (k + 1) / (z ^ 2 + c - b (k + 1))) :=
    (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun k => 1 / (z ^ 2 + c - b k) ^ 2 + r k / (z ^ 2 + c - b k)).symm
  have e2 : ∑ k, r (k + 1) = 0 := by rw [← hs]; exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) r
  rw [e1, q, q, ← Finset.sum_add_distrib, Finset.mul_sum]
  have e3 : ∀ k, (1 / (z - b k) ^ 2 + r k / (z - b k)) + (1 / (-z - b k) ^ 2 + r k / (-z - b k)) = 4 * z ^ 2 * (1 / (z ^ 2 + c - b (k + 1)) ^ 2 + r (k + 1) / (z ^ 2 + c - b (k + 1))) - 4 * r (k + 1) := fun k => by
    rw [hb, hr]
    exact term_push (h0 k) (sub_ne_zero.2 (h1 k)) fun h => h2 k (eq_neg_of_add_eq_zero_left h)
  rw [Finset.sum_congr rfl fun k _ => e3 k, Finset.sum_sub_distrib, ← Finset.mul_sum (Finset.univ) (fun k => r (k + 1)), e2, mul_zero, sub_zero]

/-! ## The contraction -/

lemma measurable_q : Measurable (q b r) := by
  unfold q
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have h : Measurable fun z : ℂ => z - b k := measurable_id.sub_const _
  exact ((h.pow_const 2).const_div 1).add (h.const_div (r k))

/-- The map `z² + c` on the right half plane covers almost everything. -/
lemma volume_not_image : volume (((fun z : ℂ => z ^ 2 + c) '' {z | 0 < z.re})ᶜ) = 0 := by
  -- the points that are missed are on a line
  have h1 : ((fun z : ℂ => z ^ 2 + c) '' {z | 0 < z.re})ᶜ ⊆ (fun w => w - c) ⁻¹' {w : ℂ | w.im = 0} := fun w hw => by
    by_contra h
    refine hw ⟨(w - c) ^ (1 / 2 : ℂ), ?_, ?_⟩
    · have h2 : w - c ≠ 0 := fun h3 => h (by show (w - c).im = 0; rw [h3]; rfl)
      show 0 < ((w - c) ^ (1 / 2 : ℂ)).re
      rw [cpow_def_of_ne_zero h2, exp_re]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      have h3 : (log (w - c) * (1 / 2)).im = (w - c).arg / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, im_mul_ofReal, log_im]; ring
      rw [h3]
      have h4 := neg_pi_lt_arg (w - c)
      have h5 := (arg_le_pi (w - c)).lt_of_ne fun h6 => h (arg_eq_pi_iff.1 h6).2
      constructor <;> linarith
    · show ((w - c) ^ (1 / 2 : ℂ)) ^ 2 + c = w
      rw [← cpow_nat_mul]; norm_num
  refine measure_mono_null h1 ?_
  simp only [sub_eq_add_neg]
  rw [measure_preimage_add_right]
  have h2 : {w : ℂ | w.im = 0} = ((LinearMap.ker imLm : Submodule ℝ ℂ) : Set ℂ) := by ext w; simp
  rw [h2]
  refine Measure.addHaar_submodule _ _ fun h3 => ?_
  have h4 : (I : ℂ) ∈ (LinearMap.ker imLm : Submodule ℝ ℂ) := h3 ▸ Submodule.mem_top
  simp at h4

/-- **The contraction.** -/
lemma lintegral_le_preimage (hb : ∀ k, b (k + 1) = b k ^ 2 + c) (hr : ∀ k, r (k + 1) = r k / (2 * b k) - 1 / (2 * b k ^ 2)) (h0 : ∀ k, b k ≠ 0) (hs : ∑ k, r k = 0) {S : Set ℂ} (hS : MeasurableSet S) :
    ∫⁻ w in S, ‖q b r w‖ₑ ≤ ∫⁻ z in (fun z : ℂ => z ^ 2 + c) ⁻¹' S, ‖q b r z‖ₑ := by
  set f : ℂ → ℂ := fun z => z ^ 2 + c with hf
  have hfc : Continuous f := by fun_prop
  set P := f ⁻¹' S with hP
  have hPm : MeasurableSet P := hfc.measurable hS
  set H : Set ℂ := {z | 0 < z.re} with hH
  have hHm : MeasurableSet H := measurableSet_lt measurable_const measurable_re
  have hqm : Measurable fun z => ‖q b r z‖ₑ := measurable_q.eNorm
  -- `S` is almost covered by the image of the half plane
  have h1 : ∫⁻ w in S, ‖q b r w‖ₑ ≤ ∫⁻ w in f '' (P ∩ H), ‖q b r w‖ₑ := by
    have h2 : S ⊆ f '' (P ∩ H) ∪ (f '' H)ᶜ := fun w hw => by
      by_cases h : w ∈ f '' H
      · obtain ⟨z, hz, rfl⟩ := h; exact .inl ⟨z, ⟨hw, hz⟩, rfl⟩
      · exact .inr h
    calc _ ≤ ∫⁻ w in f '' (P ∩ H) ∪ (f '' H)ᶜ, ‖q b r w‖ₑ := lintegral_mono_set h2
      _ ≤ (∫⁻ w in f '' (P ∩ H), ‖q b r w‖ₑ) + ∫⁻ w in (f '' H)ᶜ, ‖q b r w‖ₑ := lintegral_union_le _ _ _
      _ = _ := by rw [setLIntegral_measure_zero _ _ volume_not_image, add_zero]
  have hinj : InjOn f (P ∩ H) := fun z hz w hw h => by
    have h2 : (z - w) * (z + w) = 0 := by simp only [hf] at h; linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · have h4 := congrArg Complex.re h3
      have h5 : 0 < z.re := hz.2
      have h6 : 0 < w.re := hw.2
      simp at h4; linarith
  have hd : ∀ z ∈ P ∩ H, HasFDerivWithinAt f ((ContinuousLinearMap.toSpanSingleton ℂ (2 * z)).restrictScalars ℝ) (P ∩ H) z := fun z _ => by
    have h2 : HasDerivAt f (2 * z) z := by
      have h3 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      exact h3.add_const c
    exact (h2.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet : ∀ z : ℂ, |((ContinuousLinearMap.toSpanSingleton ℂ (2 * z)).restrictScalars ℝ).det| = ‖4 * z ^ 2‖ := fun z => by
    have h2 : ((ContinuousLinearMap.toSpanSingleton ℂ (2 * z)).restrictScalars ℝ).det = ‖2 * z‖ ^ 2 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [LinearMap.toMatrix_apply]
    rw [h2, abs_of_nonneg (by positivity), ← norm_pow]; congr 1; ring
  -- the points of the cycle do not matter
  have hfin : volume (range b ∪ range fun k => -b k) = 0 := ((finite_range b).union (finite_range _)).measure_zero _
  have h3 : ∫⁻ w in f '' (P ∩ H), ‖q b r w‖ₑ = ∫⁻ z in P ∩ H, ‖q b r z + q b r (-z)‖ₑ := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hPm.inter hHm) hd hinj]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfin] with z hz
    rw [mem_union, not_or] at hz
    rw [push_eq hb hr h0 hs (fun k h => hz.1 ⟨k, h.symm⟩) (fun k h => hz.2 ⟨k, h.symm⟩), hdet, eNorm_mul, ofReal_norm]
  have h4 : ∫⁻ z in P ∩ H, ‖q b r (-z)‖ₑ = ∫⁻ z in P ∩ {z | z.re < 0}, ‖q b r z‖ₑ := by
    have h5 := (Measure.measurePreserving_neg (volume : Measure ℂ)).setLIntegral_comp_preimage (hPm.inter (measurableSet_lt measurable_re measurable_const : MeasurableSet {z : ℂ | z.re < 0})) hqm
    rw [← h5]
    congr 2
    ext z; simp [hP, hf, hH]
  have hdisj : Disjoint (P ∩ H) (P ∩ {z | z.re < 0}) := disjoint_left.2 fun z hz hz' => lt_asymm (show 0 < z.re from hz.2) hz'.2
  calc _ ≤ _ := h1
    _ = _ := h3
    _ ≤ ∫⁻ z in P ∩ H, (‖q b r z‖ₑ + ‖q b r (-z)‖ₑ) := lintegral_mono fun z => eNorm_add_le _ _
    _ = (∫⁻ z in P ∩ H, ‖q b r z‖ₑ) + ∫⁻ z in P ∩ {z | z.re < 0}, ‖q b r z‖ₑ := by rw [lintegral_add_left hqm, h4]
    _ = ∫⁻ z in P ∩ H ∪ P ∩ {z | z.re < 0}, ‖q b r z‖ₑ := (lintegral_union (hPm.inter (measurableSet_lt measurable_re measurable_const)) hdisj).symm
    _ ≤ _ := lintegral_mono_set (union_subset inter_subset_left inter_subset_left)

/-! ## The small discs about the cycle -/

/-- A bound for `q` near one point of the cycle. -/
lemma exists_near_bound (hinj : Function.Injective b) (k : ZMod p) : ∃ δ > 0, ∃ C > 0, ∀ z, z ≠ b k → dist z (b k) < δ → ‖q b r z‖ ≤ C / dist z (b k) ^ 2 := by
  have hg := continuousAt_rest (r := r) hinj k
  generalize hgr : rest b r k = g at hg
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 hg 1 one_pos
  refine ⟨min δ 1, lt_min hδ one_pos, 1 + ‖r k‖ + (‖g (b k)‖ + 1), by positivity, fun z hz hd => ?_⟩
  have h4 : 0 < dist z (b k) := dist_pos.2 hz
  have h5 : dist z (b k) ≤ 1 := (hd.trans_le (min_le_right _ _)).le
  have h6 : ‖g z‖ ≤ ‖g (b k)‖ + 1 := by
    have := h3 (hd.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at this
    linarith [norm_sub_norm_le (g z) (g (b k))]
  have h7 : q b r z = 1 / (z - b k) ^ 2 + r k / (z - b k) + g z := by rw [← hgr]; exact q_eq_rest k z
  have h8 : dist z (b k) ^ 2 ≤ 1 := pow_le_one₀ h4.le h5
  rw [h7, le_div_iff₀ (by positivity)]
  calc ‖1 / (z - b k) ^ 2 + r k / (z - b k) + g z‖ * dist z (b k) ^ 2
      ≤ (1 / dist z (b k) ^ 2 + ‖r k‖ / dist z (b k) + ‖g z‖) * dist z (b k) ^ 2 := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (le_of_eq ?_)) _)
        rw [norm_div, norm_div, norm_one, norm_pow, dist_eq_norm]
    _ = 1 + ‖r k‖ * dist z (b k) + ‖g z‖ * dist z (b k) ^ 2 := by field_simp
    _ ≤ _ := by
        have h9 : ‖r k‖ * dist z (b k) ≤ ‖r k‖ := mul_le_of_le_one_right (norm_nonneg _) h5
        have h10 : ‖g z‖ * dist z (b k) ^ 2 ≤ ‖g (b k)‖ + 1 := (mul_le_of_le_one_right (norm_nonneg _) h8).trans h6
        linarith

/-- The part of a small disc that is mapped out of the next disc is a thin ring. -/
lemma ring_of_escape {w z : ℂ} {ε : ℝ} (hw : w ≠ 0) (h1 : dist z w < ε) (h2 : ‖2 * w‖ * ε ≤ dist (z ^ 2 + c) (w ^ 2 + c)) : ε - ε ^ 2 / ‖2 * w‖ ≤ dist z w := by
  have h3 : 0 < ‖2 * w‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero hw)
  have h4 : z ^ 2 + c - (w ^ 2 + c) = 2 * w * (z - w) + (z - w) ^ 2 := by ring
  rw [dist_eq_norm] at h1
  rw [dist_eq_norm, h4] at h2
  have h5 := h2.trans (norm_add_le _ _)
  rw [norm_mul (2 * w), norm_pow] at h5
  have h6 : ‖z - w‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
  rw [dist_eq_norm, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h3]
  nlinarith

/-- The integral of `|q|` over a thin ring about a point of the cycle. -/
lemma lintegral_ring_le {k : ZMod p} {C δ : ℝ} (hC : 0 < C) (h : ∀ z, z ≠ b k → dist z (b k) < δ → ‖q b r z‖ ≤ C / dist z (b k) ^ 2) {ε A : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) (hA : 0 ≤ A) (hAε : A * ε ≤ 1 / 2) :
    ∫⁻ z in {z | dist z (b k) < ε ∧ ε - A * ε ^ 2 ≤ dist z (b k)}, ‖q b r z‖ₑ ≤ ENNReal.ofReal (8 * Real.pi * C * A * ε) := by
  have h1 : ε / 2 ≤ ε - A * ε ^ 2 := by nlinarith
  set s : ℝ := ε - A * ε ^ 2 with hs
  have hs0 : 0 < s := by linarith
  have hsε : s ≤ ε := by rw [hs]; nlinarith [mul_nonneg hA (sq_nonneg ε)]
  have hset : {z | dist z (b k) < ε ∧ s ≤ dist z (b k)} = ball (b k) ε \ ball (b k) s := by ext z; simp
  rw [hset]
  have h2 : ∀ z ∈ ball (b k) ε \ ball (b k) s, ‖q b r z‖ₑ ≤ ENNReal.ofReal (4 * C / ε ^ 2) := fun z hz => by
    have h3 : s ≤ dist z (b k) := not_lt.1 fun h => hz.2 (mem_ball.2 h)
    have h4 : 0 < dist z (b k) := hs0.trans_le h3
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((h z (dist_pos.1 h4) ((mem_ball.1 hz.1).trans_le hεδ)).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : ε / 2 ≤ dist z (b k) := h1.trans h3
    nlinarith [pow_le_pow_left₀ (by positivity) h5 2]
  calc _ ≤ ∫⁻ _z in ball (b k) ε \ ball (b k) s, ENNReal.ofReal (4 * C / ε ^ 2) := setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) h2
    _ = ENNReal.ofReal (4 * C / ε ^ 2) * volume (ball (b k) ε \ ball (b k) s) := setLIntegral_const _ _
    _ = ENNReal.ofReal (4 * C / ε ^ 2) * ENNReal.ofReal (Real.pi * (ε ^ 2 - s ^ 2)) := by
        rw [measure_sdiff (ball_subset_ball hsε) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, Complex.volume_ball, Complex.volume_ball]
        have h6 : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ 2 * (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal (Real.pi * x ^ 2) := fun x hx => by
          rw [mul_comm Real.pi, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hx]
          congr 1; exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
        rw [h6 _ hε.le, h6 _ hs0.le, ← ENNReal.ofReal_sub _ (by positivity)]
        congr 2; ring
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : ε ^ 2 - s ^ 2 ≤ 2 * A * ε ^ 3 := by rw [hs]; nlinarith [sq_nonneg (A * ε ^ 2)]
        calc 4 * C / ε ^ 2 * (Real.pi * (ε ^ 2 - s ^ 2)) ≤ 4 * C / ε ^ 2 * (Real.pi * (2 * A * ε ^ 3)) := by gcongr
          _ = _ := by field_simp; ring

/-- `q` is bounded away from the cycle. -/
lemma norm_q_le {e : ℝ} (he : 0 < e) {z : ℂ} (h : ∀ k, e ≤ dist z (b k)) : ‖q b r z‖ ≤ ∑ k, (1 / e ^ 2 + ‖r k‖ / e) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_add_le _ _).trans ?_)
  rw [norm_div, norm_div, norm_one, norm_pow, ← dist_eq_norm]
  have h1 := h k
  have h2 : 0 < dist z (b k) := he.trans_le h1
  gcongr

/-- `q` is not `0` on a nonempty open set without points of the cycle. -/
lemma not_eqOn_zero (hinj : Function.Injective b) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (hUb : ∀ k, b k ∉ U) : ¬ ∀ z ∈ U, q b r z = 0 := fun h0 => by
  have hO : IsOpen (range b)ᶜ := (finite_range b).isClosed.isOpen_compl
  have hd : DifferentiableOn ℂ (q b r) (range b)ᶜ := fun z hz => (differentiableAt_q fun k h => hz ⟨k, h.symm⟩).differentiableWithinAt
  have hc : IsPreconnected (range b)ᶜ := ((finite_range b).countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isConnected.isPreconnected
  obtain ⟨u, hu⟩ := hne
  have h1 : EqOn (q b r) 0 (range b)ᶜ := (hd.analyticOnNhd hO).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (z₀ := u) (fun ⟨k, hk⟩ => hUb k (hk ▸ hu)) (by filter_upwards [hU.mem_nhds hu] with z hz using h0 z hz)
  -- but near a point of the cycle `(z - b)² q(z)` is near `1`
  let k : ZMod p := 0
  have hg := continuousAt_rest (r := r) hinj k
  let F : ℂ → ℂ := fun z => 1 + r k * (z - b k) + (z - b k) ^ 2 * rest b r k z
  have hF : ContinuousAt F (b k) := by
    have h2 : ContinuousAt (fun z : ℂ => z - b k) (b k) := by fun_prop
    exact (continuousAt_const.add (h2.const_mul (r k))).add ((h2.pow 2).mul hg)
  have hF1 : F (b k) = 1 := by simp [F]
  have hF0 : ∀ᶠ z in 𝓝[≠] b k, F z = 0 := by
    have h2 : ∀ᶠ z in 𝓝[≠] b k, z ∉ range b := by
      have h3 : (range b \ {b k}).Finite := (finite_range b).subset sdiff_subset
      filter_upwards [nhdsWithin_le_nhds (h3.isClosed.isOpen_compl.mem_nhds (show b k ∈ (range b \ {b k})ᶜ from fun h => h.2 rfl)), self_mem_nhdsWithin] with z hz hz' h4
      exact hz ⟨h4, hz'⟩
    filter_upwards [h2, self_mem_nhdsWithin] with z hz hz'
    have h3 : q b r z = 0 := h1 hz
    have h4 : z - b k ≠ 0 := sub_ne_zero.2 hz'
    rw [q_eq_rest k] at h3
    have h5 : F z = (z - b k) ^ 2 * (1 / (z - b k) ^ 2 + r k / (z - b k) + rest b r k z) := by
      show 1 + r k * (z - b k) + (z - b k) ^ 2 * rest b r k z = _
      generalize rest b r k z = x
      field_simp
    rw [h5, h3, mul_zero]
  have h3 : Tendsto F (𝓝[≠] b k) (𝓝 1) := hF1 ▸ hF.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto F (𝓝[≠] b k) (𝓝 0) := tendsto_const_nhds.congr' (hF0.mono fun z hz => hz.symm)
  exact one_ne_zero (tendsto_nhds_unique h3 h4)

/-! ## The theorem -/

/-- **The multiplier of a neutral cycle moves with the parameter**, in the form of the sum `∑ r_k`. -/
theorem sum_ne_zero (hinj : Function.Injective b) (hb : ∀ k, b (k + 1) = b k ^ 2 + c) (hμ : ‖∏ k, 2 * b k‖ = 1) (hr : ∀ k, r (k + 1) = r k / (2 * b k) - 1 / (2 * b k ^ 2)) : ∑ k, r k ≠ 0 := fun hs => by
  have h2b : ∀ k, 2 * b k ≠ 0 := fun k hk => by rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, norm_zero] at hμ; exact zero_ne_one hμ
  have h0 : ∀ k, b k ≠ 0 := fun k hk => h2b k (by rw [hk, mul_zero])
  -- the radii in the proportion of the derivatives
  obtain ⟨e, he0, he⟩ : ∃ e : ZMod p → ℝ, e 0 = 1 ∧ ∀ k, e (k + 1) = ‖2 * b k‖ * e k := by
    refine exists_cyclic (fun k x => ‖2 * b k‖ * x) 1 ?_
    have h1 : ∀ n : ℕ, (Nat.rec (1 : ℝ) (fun n x => ‖2 * b (n : ZMod p)‖ * x) n : ℝ) = ∏ i ∈ Finset.range n, ‖2 * b (i : ZMod p)‖ := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.prod_range_succ, ← ih, mul_comm]
    rw [h1, ← hμ, norm_prod]
    refine Finset.prod_bij (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) (fun i hi j hj h => ?_) (fun k _ => ⟨k.val, Finset.mem_range.2 (ZMod.val_lt k), ZMod.natCast_zmod_val k⟩) fun _ _ => rfl
    have h2 := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (Finset.mem_range.1 hi), ZMod.val_cast_of_lt (Finset.mem_range.1 hj)] at h2
  have hepos : ∀ k, 0 < e k := by
    have h1 : ∀ n : ℕ, 0 < e (n : ZMod p) := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero, he0]; exact one_pos
      | succ n ih => rw [Nat.cast_succ, he]; exact mul_pos (norm_pos_iff.2 (h2b _)) ih
    intro k; have := h1 k.val; rwa [ZMod.natCast_zmod_val] at this
  choose δ hδ C hC hbd using fun k => exists_near_bound (r := r) hinj k
  -- one large disc
  obtain ⟨R, hR1, hRb, hRc⟩ : ∃ R : ℝ, 3 ≤ R ∧ (∀ k, dist (b k) 0 < R) ∧ ‖c‖ < R := by
    obtain ⟨R₀, h1⟩ := ((finite_range b).isBounded).subset_ball 0
    refine ⟨max (max R₀ (‖c‖ + 1)) 3, le_max_right _ _, fun k => (mem_ball.1 (h1 ⟨k, rfl⟩)).trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
    linarith [(le_max_right R₀ (‖c‖ + 1)).trans (le_max_left (max R₀ (‖c‖ + 1)) 3)]
  set f : ℂ → ℂ := fun z => z ^ 2 + c with hf
  have hfc : Continuous f := by fun_prop
  set S : Set ℂ := ball 0 R with hS
  set P : Set ℂ := f ⁻¹' S with hP
  have hSm : MeasurableSet S := measurableSet_ball
  have hPo : IsOpen P := isOpen_ball.preimage hfc
  have hPS : P ⊆ closedBall 0 (R - 1 / 2) := fun z hz => by
    have h1 : ‖z ^ 2 + c‖ < R := by simpa [hP, hf, hS] using hz
    have h2 : ‖z‖ ^ 2 ≤ ‖z ^ 2 + c‖ + ‖c‖ := by
      have h3 := norm_sub_le (z ^ 2 + c) c
      rwa [add_sub_cancel_right, norm_pow] at h3
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg z]
  have hbP : ∀ k, b k ∈ P := fun k => by show b k ^ 2 + c ∈ S; rw [← hb]; exact mem_ball.2 (hRb _)
  -- the part of the disc that is lost
  set A : Set ℂ := S \ closedBall 0 (R - 1 / 2) with hA
  have hAo : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hbA : ∀ k, b k ∉ A := fun k h => h.2 (hPS (hbP k))
  have hAne : A.Nonempty := ⟨((R - 1 / 4 : ℝ) : ℂ), by
    have h1 : ‖((R - 1 / 4 : ℝ) : ℂ)‖ = R - 1 / 4 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [hS, mem_ball_zero_iff, h1]; linarith, by rw [mem_closedBall_zero_iff, h1]; linarith⟩⟩
  -- the small discs
  let N : ℝ → Set ℂ := fun t => ⋃ k, ball (b k) (t * e k)
  let D : ZMod p → ℝ := fun k => 8 * Real.pi * C k * (1 / ‖2 * b k‖) * e k
  have hNm : ∀ t, MeasurableSet (N t) := fun t => MeasurableSet.iUnion fun k => measurableSet_ball
  -- the main estimate
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0, ∫⁻ z in A, ‖q b r z‖ₑ ≤ ENNReal.ofReal (t * ∑ k, D k) := by
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∀ k, t * e k ≤ δ k ∧ 1 / ‖2 * b k‖ * (t * e k) ≤ 1 / 2 ∧ ball (b k) (t * e k) ⊆ P := by
      refine (eventually_mem_nhdsWithin).and (eventually_all.2 fun k => ?_)
      have h1 : Tendsto (fun t : ℝ => t * e k) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => t * e k := by fun_prop
        have := this.tendsto 0; rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun t : ℝ => 1 / ‖2 * b k‖ * (t * e k)) (𝓝[>] 0) (𝓝 0) := by simpa using h1.const_mul (1 / ‖2 * b k‖)
      obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.1 hPo _ (hbP k)
      filter_upwards [h1.eventually (Iio_mem_nhds (hδ k)), h2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), h1.eventually (Iio_mem_nhds hρ)] with t a1 a2 a3
      exact ⟨le_of_lt a1, le_of_lt a2, (ball_subset_ball (le_of_lt a3)).trans h3⟩
    filter_upwards [ev] with t ⟨ht, hk⟩
    have hNP : N t ⊆ P := iUnion_subset fun k => (hk k).2.2
    have hcon := lintegral_le_preimage (r := r) hb hr h0 hs (hSm.diff (hNm t))
    -- `P` without the small discs has a finite integral
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image Finset.univ e ⟨0, Finset.mem_univ _⟩
    have hfin : ∫⁻ z in P \ N t, ‖q b r z‖ₑ ≠ ⊤ := by
      have h1 : ∀ z ∈ P \ N t, ‖q b r z‖ₑ ≤ ENNReal.ofReal (∑ k, (1 / (t * e k₀) ^ 2 + ‖r k‖ / (t * e k₀))) := fun z hz => by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (norm_q_le (mul_pos ht (hepos _)) fun k => ?_)
        have h2 : ¬ dist z (b k) < t * e k := fun h => hz.2 (mem_iUnion.2 ⟨k, h⟩)
        exact (mul_le_mul_of_nonneg_left (hk₀ k (Finset.mem_univ k)) ht.le).trans (not_lt.1 h2)
      refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (hPo.measurableSet.diff (hNm t)) h1)
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (((isCompact_closedBall (0 : ℂ) (R - 1 / 2)).measure_lt_top.trans_le' (measure_mono (sdiff_subset.trans hPS))).ne)
    -- the left side
    have hleft : (∫⁻ z in A, ‖q b r z‖ₑ) + ∫⁻ z in P \ N t, ‖q b r z‖ₑ ≤ ∫⁻ z in S \ N t, ‖q b r z‖ₑ := by
      have h1 : Disjoint A (P \ N t) := disjoint_left.2 fun z hz hz' => hz.2 (hPS hz'.1)
      rw [← lintegral_union (hPo.measurableSet.diff (hNm t)) h1]
      refine lintegral_mono_set (union_subset (fun z hz => ⟨hz.1, fun h => hz.2 (hPS (hNP h))⟩) fun z hz => ⟨closedBall_subset_ball (by linarith) (hPS hz.1), hz.2⟩)
    -- the right side
    have hright : ∫⁻ z in f ⁻¹' (S \ N t), ‖q b r z‖ₑ ≤ (∫⁻ z in P \ N t, ‖q b r z‖ₑ) + ∫⁻ z in N t \ f ⁻¹' N t, ‖q b r z‖ₑ := by
      refine (lintegral_mono_set (fun z hz => ?_)).trans (lintegral_union_le _ _ _)
      by_cases h : z ∈ N t
      · exact .inr ⟨h, hz.2⟩
      · exact .inl ⟨hz.1, h⟩
    have hring : ∫⁻ z in N t \ f ⁻¹' N t, ‖q b r z‖ₑ ≤ ENNReal.ofReal (t * ∑ k, D k) := by
      have h1 : N t \ f ⁻¹' N t ⊆ ⋃ k, {z | dist z (b k) < t * e k ∧ t * e k - 1 / ‖2 * b k‖ * (t * e k) ^ 2 ≤ dist z (b k)} := fun z hz => by
        obtain ⟨k, hzk⟩ := mem_iUnion.1 hz.1
        refine mem_iUnion.2 ⟨k, mem_ball.1 hzk, ?_⟩
        have h2 : ¬ dist (z ^ 2 + c) (b (k + 1)) < t * e (k + 1) := fun h => hz.2 (mem_iUnion.2 ⟨k + 1, h⟩)
        rw [he, hb, not_lt] at h2
        have h3 := ring_of_escape (c := c) (h0 k) (mem_ball.1 hzk) (by linarith [h2, mul_left_comm t ‖2 * b k‖ (e k)])
        rwa [div_eq_mul_one_div, mul_comm ((t * e k) ^ 2)] at h3
      calc _ ≤ ∫⁻ z in ⋃ k, {z | dist z (b k) < t * e k ∧ t * e k - 1 / ‖2 * b k‖ * (t * e k) ^ 2 ≤ dist z (b k)}, ‖q b r z‖ₑ := lintegral_mono_set h1
        _ ≤ ∑' k, ∫⁻ z in {z | dist z (b k) < t * e k ∧ t * e k - 1 / ‖2 * b k‖ * (t * e k) ^ 2 ≤ dist z (b k)}, ‖q b r z‖ₑ := lintegral_iUnion_le _ _
        _ ≤ ∑' k, ENNReal.ofReal (t * D k) := tsum_le_tsum fun k => (lintegral_ring_le (hC k) (hbd k) (mul_pos ht (hepos k)) (hk k).1 (by positivity) (hk k).2.1).trans (le_of_eq (by congr 1; simp only [D]; ring))
        _ = _ := by
            rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg ht.le ?_, Finset.mul_sum]
            have := hC k; have := hepos k; simp only [D]; positivity
    have hall := hleft.trans (hcon.trans (hright.trans (add_le_add le_rfl hring)))
    rw [add_comm] at hall
    exact (ENNReal.add_le_add_iff_left hfin).1 hall
  -- so the integral over the lost part is `0`
  have hzero : ∫⁻ z in A, ‖q b r z‖ₑ = 0 := by
    refine le_antisymm (ge_of_tendsto ?_ key) zero_le
    have h1 : Tendsto (fun t : ℝ => t * ∑ k, D k) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t * ∑ k, D k := by fun_prop
      have := this.tendsto 0; rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal h1
  refine not_eqOn_zero (r := r) hinj hAo hAne hbA fun z hz => ?_
  -- a continuous function that is `0` almost everywhere on an open set
  rw [lintegral_eq_zero_iff measurable_q.eNorm] at hzero
  by_contra hne
  have h1 : z ∉ range b := fun ⟨k, hk⟩ => hbA k (hk ▸ hz)
  have h2 : ContinuousAt (q b r) z := continuousAt_q fun k h => h1 ⟨k, h.symm⟩
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.mem_nhds_iff.1 (inter_mem (h2.eventually_ne hne) (hAo.mem_nhds hz))
  have h5 : volume U = 0 := by
    have h6 := (ae_restrict_iff' hAo.measurableSet).1 hzero
    refine measure_mono_null (fun w hw => ?_) h6
    exact fun h => (hU hw).1 (by simpa using h (hU hw).2)
  exact (hUo.measure_pos volume ⟨z, hzU⟩).ne' h5

end MLC.Neutral

import MlcUnconditional.Joining

/-!
# The joining without full turns

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the addition to the proposition on the joining. No code of Kurik, no result of Jaswal.

* `exists_ex_lift_id`: the lift of a map that is the identity near the unit disc, normalized to be the identity there.
* **`exists_join_lift`**: in `exists_join` the new map can be chosen such that the normalized lifts of the old and the new map agree over `{|ζ| ≥ R}`. So the two maps do not differ by full turns of the ring.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped Real

namespace MLC.Qc

noncomputable section

/-- Two lifts differ by a period on a connected set. -/
lemma lifts_differ {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G) {S : Set ℂ} (hS : IsPreconnected S) (h : ∀ v ∈ S, ex (F v) = ex (G v)) : ∃ n : ℤ, ∀ v ∈ S, F v = G v + n * (2 * π) := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  obtain ⟨n, hn⟩ := MLC.Foundations.Wind.continuous_log_unique (X := S) (L₁ := fun v : S => -Complex.I * F v) (L₂ := fun v : S => -Complex.I * G v) (by fun_prop) (by fun_prop) fun v => h v v.2
  refine ⟨-n, fun v hv => ?_⟩
  have h1 : -Complex.I * F v = -Complex.I * G v + n * (2 * π * Complex.I) := hn ⟨v, hv⟩
  refine mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) ?_
  rw [h1]; push_cast; ring

lemma add_int_two_pi {F : ℂ → ℂ} (h : ∀ v, F (v + 2 * π) = F v + 2 * π) (n : ℤ) (v : ℂ) : F (v + n * (2 * π)) = F v + n * (2 * π) := by
  induction n using Int.induction_on generalizing v with
  | zero => simp
  | succ n ih =>
    have := h (v + (n : ℤ) * (2 * π))
    rw [ih] at this
    push_cast at this ⊢
    rw [show v + (n + 1) * (2 * π) = v + n * (2 * π) + 2 * π by ring, this]; ring
  | pred n ih =>
    have h1 := h (v + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * π))
    have h2 := ih v
    push_cast at h1 h2 ⊢
    rw [show v + (-(n : ℂ) - 1) * (2 * π) + 2 * π = v + -(n : ℂ) * (2 * π) by ring, h2] at h1
    linear_combination -h1

lemma ex_add_int (v : ℂ) (n : ℤ) : ex (v + n * (2 * π)) = ex v := by
  rw [ex, ex, show -Complex.I * (v + n * (2 * π)) = -Complex.I * v + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The normalized lift.** -/
theorem exists_ex_lift_id {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) {k a : ℝ} (ha : 0 ≤ a) (hk0 : 0 ≤ k) (hk : k < 1) (hb : b.normInf ≤ k) (hid : ∀ z : ℂ, ‖z‖ ≤ Real.exp a → f z = z) :
    ∃ F : ℂ → ℂ, IsQCGeometric F ((1 + k) / (1 - k)) ∧ (∀ v, ex (F v) = f (ex v)) ∧ (∀ v, F (v + 2 * π) = F v + 2 * π) ∧ ∀ v : ℂ, v.im ≤ a → F v = v := by
  obtain ⟨F, β, h1, h2, h3, h4⟩ := exists_ex_lift hf (hid 0 (by rw [norm_zero]; positivity)) hk0 hk hb
  obtain ⟨n, hn⟩ := lifts_differ h1.1.1.continuous continuous_id (S := {v : ℂ | v.im ≤ a}) (convex_halfSpace_im_le a).isPreconnected fun v hv => by
    rw [h3, hid _ (by rw [norm_ex]; exact Real.exp_le_exp.2 hv)]; rfl
  have g := isQCGeometric_affine_affine (geometric_of_normInf hk0 hk h1 h2) one_ne_zero one_ne_zero 0 (-(n * (2 * π)))
  have e : (fun z => 1 * F (1 * z + 0) + -((n : ℂ) * (2 * π))) = fun v => F v + (-n : ℤ) * (2 * π) := funext fun z => by push_cast; rw [one_mul, one_mul, add_zero]; ring
  rw [e] at g
  refine ⟨_, g, fun v => by rw [ex_add_int, h3], fun v => by rw [h4]; ring, fun v hv => ?_⟩
  simp only [hn v hv, id]; push_cast; ring

/-- Normalized quasiconformal maps are bounded on a disc. -/
lemma exists_norm_lt (Q : ℝ) {a b : ℂ} (hab : a ≠ b) (r : ℝ) : ∃ C : ℝ, ∀ Φ : ℂ → ℂ, IsQCGeometric Φ Q → Φ a = a → Φ b = b → ∀ z, ‖z‖ ≤ r → ‖Φ z‖ < C := by
  by_contra hno
  push Not at hno
  choose Φ h1 h2 h2' z h3 h4 using fun n : ℕ => hno n
  obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric h1 hab hab h2 h2'
  obtain ⟨c, -, χ, hχ, hc⟩ := (isCompact_closedBall (0 : ℂ) r).tendsto_subseq (x := z ∘ φ) fun n => mem_closedBall_zero_iff.2 (h3 _)
  have hl2 : TendstoLocallyUniformly (fun n => Φ (φ (χ n))) g atTop := fun u hu x => by
    obtain ⟨t, ht, h5⟩ := hlim u hu x
    exact ⟨t, ht, hχ.tendsto_atTop.eventually h5⟩
  have h5 := (tendsto_of_tendstoLocallyUniformly hl2 hg.2.1.isHomeomorph.continuous hc).norm
  have h6 : Tendsto (fun n => ‖Φ (φ (χ n)) (z (φ (χ n)))‖) atTop atTop :=
    tendsto_atTop_mono (fun n => h4 _) (tendsto_natCast_atTop_atTop.comp (hφ.comp hχ).tendsto_atTop)
  exact not_tendsto_nhds_of_tendsto_atTop h6 _ h5

/-- **Turns of a ring**: at most `N` full turns between two circles, with one constant. -/
lemma exists_turn {a b : ℝ} (hab : a < b) (N : ℝ) : ∃ Q : ℝ, ∀ n : ℤ, |(n : ℝ)| ≤ N → ∃ (f F : ℂ → ℂ), IsQCGeometric f Q ∧ Continuous F ∧ (∀ v, ex (F v) = f (ex v)) ∧ (∀ v, F (v + 2 * π) = F v + 2 * π) ∧ (∀ v : ℂ, v.im ≤ a → F v = v) ∧ (∀ v : ℂ, b ≤ v.im → F v = v + n * (2 * π)) ∧ f 0 = 0 := by
  obtain ⟨k, k0, k1, hk⟩ := shear_qc a b a 1 1 1 (N * (2 * π)) hab one_pos one_pos
  refine ⟨(1 + k) / (1 - k), fun n hn => ?_⟩
  obtain ⟨β, h1, h2⟩ := hk (fun x => x) (fun x => x + n * (2 * π)) (fun _ => 1) (fun _ => 1) (fun x => ⟨hasDerivAt_id x, (hasDerivAt_id x).add_const _⟩) (fun x => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩) fun x => by
    rw [show x - (x + n * (2 * π)) = -(n * (2 * π)) by ring, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_right hn Real.two_pi_pos.le
  have hadd : ∀ v, shear (fun x => x) (fun x => x + n * (2 * π)) a b a 1 (v + 2 * π) = shear (fun x => x) (fun x => x + n * (2 * π)) a b a 1 v + 2 * π := fun v => by
    have := shear_add (τ := 2 * π) (τ' := 2 * π) (P₀ := fun x => x) (P₁ := fun x => x + n * (2 * π)) (fun x => rfl) (fun x => by ring) a b a 1 v
    push_cast at this; exact this
  obtain ⟨f, bf, f1, f2, f3, f4⟩ := exists_ex_push h1 k0 k1 h2 hadd
  refine ⟨f, _, geometric_of_normInf k0 k1 f1 f2, h1.1.1.continuous, fun v => (f4 v).symm, hadd, fun v hv => ?_, fun v hv => ?_, f3⟩
  · obtain ⟨e1, e2⟩ := shear_re_im (fun x => x) (fun x => x + n * (2 * π)) a b a 1 v
    rw [wgt_low hab hv] at e1
    refine Complex.ext (by rw [e1]; ring) (by rw [e2]; ring)
  · obtain ⟨e1, e2⟩ := shear_re_im (fun x => x) (fun x => x + n * (2 * π)) a b a 1 v
    rw [wgt_high hab hv] at e1
    have h5 : ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) := by push_cast; ring
    rw [h5]
    refine Complex.ext (by rw [e1, Complex.add_re, Complex.ofReal_re]; ring) (by rw [e2, Complex.add_im, Complex.ofReal_im]; ring)

/-- **The joining without full turns.** -/
theorem exists_join_lift {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hR : 1 < R) : ∃ δ Q : ℝ, 0 < δ ∧ δ < Real.log R ∧ ∀ (Φ : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic Φ b → b.normInf ≤ k → (∀ z : ℂ, ‖z‖ ≤ 1 → Φ z = z) →
    ∃ Φ' F F' : ℂ → ℂ, IsQCGeometric Φ' Q ∧ Continuous F ∧ Continuous F' ∧ (∀ v, ex (F v) = Φ (ex v)) ∧ (∀ v, ex (F' v) = Φ' (ex v)) ∧ (∀ v, F (v + 2 * π) = F v + 2 * π) ∧ (∀ v, F' (v + 2 * π) = F' v + 2 * π) ∧
      (∀ v : ℂ, v.im ≤ 0 → F v = v) ∧ (∀ v : ℂ, v.im ≤ δ → F' v = v) ∧ ∀ v : ℂ, Real.log R ≤ v.im → F' v = F v := by
  have hR0 : 0 < R := by linarith
  have hpi := Real.pi_pos
  obtain ⟨δ, Q, hδ, hδR, hjoin⟩ := exists_join hk0 hk1 hR
  set d : ℝ := Real.log (1 + δ) with hd
  set h : ℝ := Real.log R with hh
  have hed : Real.exp d = 1 + δ := Real.exp_log (by linarith)
  have heh : Real.exp h = R := Real.exp_log hR0
  have hd0 : 0 < d := Real.log_pos (by linarith)
  have hdh : d < h := Real.log_lt_log (by linarith) hδR
  have h0 : (0 : ℂ) ≠ 2 * π := by
    have : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast Real.two_pi_pos.ne
  obtain ⟨C₁, hC₁⟩ := exists_norm_lt ((1 + k) / (1 - k)) h0 |h|
  obtain ⟨C₂, hC₂⟩ := exists_norm_lt Q h0 |h|
  obtain ⟨Q', hturn⟩ := exists_turn hdh (C₁ + C₂)
  refine ⟨d, Q * Q', hd0, hdh, fun Φ b hΦ hΦk hid => ?_⟩
  obtain ⟨Φ₁, q1, q2, q3⟩ := hjoin Φ b hΦ hΦk hid
  obtain ⟨F, F1, F2, F3, F4⟩ := exists_ex_lift_id hΦ le_rfl hk0 hk1 hΦk (by rw [Real.exp_zero]; exact hid)
  have hQ1 : 1 ≤ Q := q1.1
  obtain ⟨b₁, hb₁, hΦ₁⟩ := isQCAnalytic_of_isQCGeometric hQ1 q1
  obtain ⟨G, G1, G2, G3, G4⟩ := exists_ex_lift_id hΦ₁ hd0.le (div_nonneg (by linarith) (by linarith)) (by rw [div_lt_one (by linarith)]; linarith) hb₁ (by rw [hed]; exact q3)
  have hQQ : (1 + (Q - 1) / (Q + 1)) / (1 - (Q - 1) / (Q + 1)) = Q := by field_simp; ring
  rw [hQQ] at G1
  have Fc := F1.2.1.isHomeomorph.continuous
  have Gc := G1.2.1.isHomeomorph.continuous
  -- the number of turns
  obtain ⟨n, hn⟩ := lifts_differ Fc Gc (S := {v : ℂ | h ≤ v.im}) (convex_halfSpace_im_ge h).isPreconnected fun v hv => by
    rw [F2, G2, q2 _ (by rw [norm_ex, ← heh]; exact Real.exp_le_exp.2 hv)]
  have hnb : |(n : ℝ)| ≤ C₁ + C₂ := by
    have hp : ∀ {T : ℂ → ℂ}, (∀ v, T (v + 2 * π) = T v + 2 * π) → (∀ v : ℂ, v.im ≤ 0 → T v = v) → T 0 = 0 ∧ T (2 * π) = 2 * π := fun {T} t1 t2 => by
      have a1 := t2 0 (by simp)
      have a2 := t1 0
      rw [zero_add, a1, zero_add] at a2
      exact ⟨a1, a2⟩
    obtain ⟨a1, a2⟩ := hp F3 F4
    obtain ⟨a3, a4⟩ := hp G3 fun v hv => G4 v (hv.trans hd0.le)
    have hz : ‖(h : ℂ) * Complex.I‖ ≤ |h| := by simp
    have b1 := hC₁ F F1 a1 a2 _ hz
    have b2 := hC₂ G G1 a3 a4 _ hz
    have b3 := hn ((h : ℂ) * Complex.I) (by simp)
    have b4 : ‖(n : ℂ) * (2 * π)‖ = |(n : ℝ)| * (2 * π) := by
      rw [show ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    have b5 : ‖(n : ℂ) * (2 * π)‖ ≤ ‖F ((h : ℂ) * Complex.I)‖ + ‖G ((h : ℂ) * Complex.I)‖ := by
      rw [show (n : ℂ) * (2 * π) = F ((h : ℂ) * Complex.I) - G ((h : ℂ) * Complex.I) by rw [b3]; ring]; exact norm_sub_le _ _
    rw [b4] at b5
    nlinarith [abs_nonneg (n : ℝ), Real.pi_gt_three]
  obtain ⟨f, T, t1, t2, t3, t4, t5, t6, t7⟩ := hturn n hnb
  refine ⟨Φ₁ ∘ f, F, G ∘ T, q1.comp t1, Fc, Gc.comp t2, F2, fun v => ?_, F3, fun v => ?_, F4, fun v hv => ?_, fun v hv => ?_⟩
  · simp only [Function.comp_apply]; rw [G2, t3]
  · simp only [Function.comp_apply]; rw [t4, G3]
  · simp only [Function.comp_apply]; rw [t5 v hv, G4 v hv]
  · simp only [Function.comp_apply]; rw [t6 v hv, add_int_two_pi G3, hn v hv]

end

end MLC.Qc

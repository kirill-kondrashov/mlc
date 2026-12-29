import MlcUnconditional.ConjExtension
import MlcUnconditional.CapLifts
import MlcUnconditional.DiscEmbedding

/-!
# The transition between two straightenings

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "Joining two conjugacies on a ring", how the joining is applied. No code of Kurik, no result of Jaswal.

* `exists_uniform_in_disc`: a quasiconformal map with a dilatation of at most `k` in a disc agrees on a smaller disc with a quasiconformal map of the plane with a constant that depends on `k` and the radii only.
* `psiU_zero`: the Böttcher map of `z²` is the identity.
* **`exists_transition`**: a quasiconformal map `Ψ` of the plane that conjugates two polynomials `z² + η`, `z² + η'` near the filled Julia sets is covered in the logarithmic coordinates by a map that commutes with the doubling; near the unit circle this is a quasiconformal map of the plane that is the identity on the unit disc, with one constant.
-/

open Set Filter Topology MeasureTheory Complex NoWanderingDomains
open scoped Real

namespace MLC.Qc

open MLC.Quadratic MLC.Research
open MLC.Waves (isBounded_sublevel)

noncomputable section

/-- A property that holds almost everywhere near the points of an open set holds almost everywhere in it. -/
lemma ae_of_local_on {P : ℂ → Prop} {Ω : Set ℂ} (h : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∀ᵐ w, w ∈ U → P w) : ∀ᵐ w, w ∈ Ω → P w := by
  refine ae_iff.2 ?_
  have e : {w | ¬ (w ∈ Ω → P w)} = Ω ∩ {w | ¬ P w} := by ext w; simp
  rw [e]
  refine measure_null_of_locally_null _ fun z hz => ?_
  obtain ⟨U, hU, hP⟩ := h z hz.1
  refine ⟨U ∩ (Ω ∩ {w | ¬ P w}), inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, measure_mono_null (fun w hw => ?_) (ae_iff.1 hP)⟩
  exact fun h' => hw.2.2 (h' hw.1)

/-- **A bound of the dilatation in a disc is enough.** -/
theorem exists_uniform_in_disc {k R' R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hR' : 0 < R') (hR : R' < R) : ∃ Q : ℝ, ∀ (g : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic g b → (∀ᵐ z, z ∈ Metric.ball (0 : ℂ) R → ‖b.μ z‖ ≤ k) →
    ∃ F : ℂ → ℂ, IsQCGeometric F Q ∧ ∀ z : ℂ, ‖z‖ ≤ R' → F z = g z := by
  obtain ⟨Q, hQ⟩ := exists_disc_extension hk0 hk1 hR' hR
  refine ⟨Q, fun g b hg hb => ?_⟩
  -- the solution for the coefficient in the disc
  obtain ⟨β, hβ, hβμ⟩ := exists_coeff (μ := (Metric.ball (0 : ℂ) R).indicator b.μ) (b.measurable.indicator Metric.isOpen_ball.measurableSet) hk0 hk1 (by
    filter_upwards [hb] with z hz
    by_cases h : z ∈ Metric.ball (0 : ℂ) R
    · rw [indicator_of_mem h]; exact hz h
    · rw [indicator_of_notMem h, norm_zero]; exact hk0)
  obtain ⟨Θ, ⟨hΘ, -, -⟩, -⟩ := mrmt_unique_normalized β
  obtain ⟨p, hp⟩ : ∃ p : ℂ → ℂ, ∀ w, Θ (p w) = w := ⟨_, fun w => (hΘ.1.1.surjective w).choose_spec⟩
  have hpΘ : ∀ z, p (Θ z) = z := fun z => hΘ.1.1.injective (hp (Θ z))
  have hd := differentiableOn_comp_inverse hΘ hg hp Metric.isOpen_ball (.of_forall fun z hz => by rw [hβμ, indicator_of_mem hz] : ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) R → β.μ z = b.μ z)
  have hi : Function.Injective (g ∘ p) := hg.1.1.injective.comp fun a b e => by rw [← hp a, e, hp]
  obtain ⟨F, F1, F2⟩ := hQ Θ (g ∘ p) β hΘ hβ hd hi.injOn
  exact ⟨F, F1, fun z hz => by rw [F2 z hz, Function.comp_apply, hpΘ]⟩

lemma green_zero {z : ℂ} (hz : 1 < ‖z‖) : green_function 0 z = Real.log ‖z‖ := by
  -- far out the Böttcher map is the identity
  have far : ∀ w : ℂ, R 0 < ‖w‖ → green_function 0 w = Real.log ‖w‖ := fun w hw => by
    have h1 := norm_bottcher_sub_le (c := 0) (z := w) hw
    rw [norm_zero, mul_zero, zero_div] at h1
    have h2 : bottcher 0 w = w := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _)))
    have h3 := log_norm_bottcher (c := 0) (z := w) hw
    rw [h2] at h3; exact h3.symm
  have key : ∀ n : ℕ, ∀ w : ℂ, 1 < ‖w‖ → R 0 < ‖w‖ ^ 2 ^ n → green_function 0 w = Real.log ‖w‖ := fun n => by
    induction n with
    | zero => exact fun w _ h => far w (by simpa using h)
    | succ n ih =>
      intro w hw h
      have h1 : ‖fc 0 w‖ = ‖w‖ ^ 2 := by rw [fc_eq, add_zero, norm_pow]
      have h2 := ih (fc 0 w) (by rw [h1]; exact one_lt_pow₀ hw two_ne_zero) (by rw [h1, ← pow_mul, ← pow_succ']; exact h)
      rw [green_function_functional_eq, h1, Real.log_pow] at h2
      push_cast at h2; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R 0) hz
  refine key n z hz (hn.trans_le (pow_le_pow_right₀ hz.le ?_))
  exact Nat.lt_two_pow_self.le

lemma K_zero : K 0 = Metric.closedBall 0 1 := by
  ext z
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    by_contra hz
    have h1 := green_zero (not_le.1 hz)
    rw [(green_function_eq_zero_iff_mem_K 0 z).2 h] at h1
    exact (Real.log_pos (not_le.1 hz)).ne h1
  · refine fun h => ⟨1, fun n => ?_⟩
    have key : ∀ n : ℕ, ‖(fc 0)^[n] z‖ ≤ 1 := fun n => by
      induction n with
      | zero => exact h
      | succ n ih => rw [Function.iterate_succ_apply', fc_eq, add_zero, norm_pow]; exact pow_le_one₀ (norm_nonneg _) ih
    exact key n

lemma zero_mem_M : (0 : ℂ) ∈ MandelbrotSet := by
  have h : (0 : ℂ) ∈ K 0 := by rw [K_zero]; simp
  exact h

/-- **The Böttcher map of `z²`** is the identity. -/
lemma phiU_zero {z : ℂ} (hz : 1 < ‖z‖) : phiU (0, z) = z := by
  have hM := zero_mem_M
  have hU : Uc 0 = {z : ℂ | 1 < ‖z‖} := by
    rw [Uc_eq_compl_K hM, K_zero]; ext z; rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; rfl
  have hc : IsPreconnected {z : ℂ | 1 < ‖z‖} := (isConnected_norm_gt zero_le_one).isPreconnected
  have ho : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have h1 : DifferentiableOn ℂ (bottcherU 0 (LogChoice 0)) {z : ℂ | 1 < ‖z‖} := by
    rw [← hU]; exact bottcherU_differentiableOn (goodLog_choice 0).1.eq_log (goodLog_choice 0).1.diff
  have hfar : ∀ w : ℂ, farRadius 0 < ‖w‖ → bottcherU 0 (LogChoice 0) w = w := fun w hw => by
    rw [bottcherU_eq_bottcher (goodLog_choice 0).1.eq_log hw]
    have h2 := norm_bottcher_sub_le (c := 0) (z := w) ((R_le_big 0).trans_lt ((le_max_left _ _).trans_lt hw))
    rw [norm_zero, mul_zero, zero_div] at h2
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h2 (norm_nonneg _)))
  set q : ℂ := ((max (farRadius 0) 1 + 1 : ℝ) : ℂ) with hq
  have nq : ‖q‖ = max (farRadius 0) 1 + 1 := by rw [hq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hq1 : q ∈ {z : ℂ | 1 < ‖z‖} := by show 1 < ‖q‖; rw [nq]; linarith [le_max_right (farRadius 0) 1]
  have hnear : bottcherU 0 (LogChoice 0) =ᶠ[𝓝 q] fun w => w := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show farRadius 0 < ‖q‖ by rw [nq]; linarith [le_max_left (farRadius 0) 1])] with w hw using hfar w hw
  exact (h1.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (differentiableOn_id.analyticOnNhd ho) hc hq1 hnear hz

lemma psiU_zero {w : ℂ} (hw : 1 < ‖w‖) : psiU 0 w = w := by
  have h1 := bconj_self zero_mem_M (z := w) (by rw [K_zero, Metric.mem_closedBall, dist_zero_right]; exact not_le.2 hw)
  rwa [bconj, phiU_zero hw] at h1

variable {η η' : ℂ}

lemma qcAt_psiU (hη : η ∈ MandelbrotSet) {w : ℂ} (hw : 1 < ‖w‖) : QcAt 0 (psiU η) w := by
  have h1 : w ∈ Omc η := by rw [Omc_eq_of_mem hη]; exact hw
  exact qcAt_of_holo ((differentiableOn_psiU η).analyticAt ((isOpen_Omc η).mem_nhds h1)) (MLC.Foundations.Riem.deriv_ne_zero_of_injOn (isOpen_Omc η) (differentiableOn_psiU η) psiU_injOn h1)

lemma qcAt_phiU (hη : η ∈ MandelbrotSet) {z : ℂ} (hz : z ∉ K η) : QcAt 0 (fun z => phiU (η, z)) z := by
  have h1 : z ∈ Uc η := by rw [Uc_eq_compl_K hη]; exact hz
  have h2 : DifferentiableOn ℂ (bottcherU η (LogChoice η)) (Uc η) := bottcherU_differentiableOn (goodLog_choice η).1.eq_log (goodLog_choice η).1.diff
  exact qcAt_of_holo (h2.analyticAt ((isOpen_Uc η).mem_nhds h1)) (MLC.Foundations.Riem.deriv_ne_zero_of_injOn (isOpen_Uc η) h2 (goodLog_choice η).2.1 h1)

/-- **The transition between two straightenings.** -/
theorem exists_transition {k s : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hs : 0 < s) : ∃ Q : ℝ, ∀ η ∈ MandelbrotSet, ∀ η' ∈ MandelbrotSet, ∀ (Ψ : ℂ → ℂ) (β : BeltramiCoeff), IsQCAnalytic Ψ β → β.normInf ≤ k → (∀ z, z ∈ K η ↔ Ψ z ∈ K η') → Ψ η = η' →
    (∀ z, green_function η z < s → Ψ (fc η z) = fc η' (Ψ z)) →
    ∃ g F : ℂ → ℂ, IsQCGeometric g Q ∧ (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → g ζ = ζ) ∧ IsHomeomorph F ∧ (∀ v, ex (F v) = g (ex v)) ∧ (∀ v, F (v + 2 * π) = F v + 2 * π) ∧ (∀ v : ℂ, v.im ≤ 0 → F v = v) ∧
      (∀ v : ℂ, 0 ≤ v.im → 4 * v.im ≤ s → F (2 * v) = 2 * F v) ∧ ∀ v : ℂ, 0 < v.im → 2 * v.im ≤ s → pt η' (F v) = Ψ (pt η v) := by
  have k2 : compBound 0 k < 1 := compBound_lt le_rfl one_pos hk0 hk1
  have k20 : 0 ≤ compBound 0 k := Real.sqrt_nonneg _
  have k3 : compBound (compBound 0 k) 0 < 1 := compBound_lt k20 k2 le_rfl one_pos
  have k30 : 0 ≤ compBound (compBound 0 k) 0 := Real.sqrt_nonneg _
  obtain ⟨Q, hQ⟩ := exists_uniform_in_disc k30 k3 (Real.exp_pos (s / 2)) (Real.exp_lt_exp.2 (show s / 2 < s by linarith))
  refine ⟨Q, fun η hη η' hη' Ψ β hΨ hΨk hK hval hconj => ?_⟩
  have Ψh := hΨ.1.1
  have hOm : ∀ {η : ℂ}, η ∈ MandelbrotSet → ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ζ ∈ Omc η := fun {η} hη {ζ} hζ => by rw [Omc_eq_of_mem hη]; exact hζ
  have h1K : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → psiU η ζ ∉ K η := fun {ζ} hζ => Uc_notMem_K (psiU_mem (hOm hη hζ)).1
  have hgr : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → green_function η (psiU η ζ) = Real.log ‖ζ‖ := fun {ζ} hζ => by
    obtain ⟨v, rfl⟩ : ∃ v, ex v = ζ := ⟨_, ex_surj (norm_pos_iff.1 (one_pos.trans hζ))⟩
    rw [norm_ex] at hζ ⊢
    rw [Real.log_exp]; exact green_pt hη (Real.one_lt_exp_iff.1 hζ)
  have hφ1 : ∀ {z : ℂ}, z ∉ K η' → 1 < ‖phiU (η', z)‖ := fun {z} hz => by
    have := phiU_mem hη' hη' hz; rwa [Omc_eq_of_mem hη'] at this
  -- the map in the exterior coordinates
  set B : ℂ → ℂ := fun ζ => phiU (η', Ψ (psiU η ζ)) with hB
  have Bm : ∀ ζ : ℂ, 1 < ‖ζ‖ → 1 < ‖B ζ‖ := fun ζ hζ => hφ1 fun h => h1K hζ ((hK _).2 h)
  have Bq : ∀ ζ : ℂ, 1 < ‖ζ‖ → QcAt (compBound (compBound 0 k) 0) B ζ := fun ζ hζ => by
    have q1 := QcAt.comp le_rfl one_pos hk0 hk1 (qcAt_of_qc hk0 hΨ hΨk (psiU η ζ)) (qcAt_psiU hη hζ)
    exact QcAt.comp k20 k2 le_rfl one_pos (qcAt_phiU hη' (z := (Ψ ∘ psiU η) ζ) fun h => h1K hζ ((hK _).2 h)) q1
  have Bc : ContinuousOn B {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp s} := fun ζ hζ => (Bq ζ hζ.1).continuousAt.continuousWithinAt
  have B2 : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ^ 2 ≤ Real.exp s → B (ζ ^ 2) = B ζ ^ 2 := fun ζ hζ hζ' => by
    have h3 : green_function η (psiU η ζ) < s := by
      rw [hgr hζ]
      have h4 := Real.log_le_log (by positivity) hζ'
      rw [Real.log_exp, Real.log_pow] at h4
      push_cast at h4
      linarith [Real.log_pos hζ]
    show phiU (η', Ψ (psiU η (ζ ^ 2))) = phiU (η', Ψ (psiU η ζ)) ^ 2
    rw [psiU_sq (hOm hη hζ), hconj _ h3]
    exact bottcherU_fc (goodLog_choice η').1 (by rw [Uc_eq_compl_K hη']; exact fun h => h1K hζ ((hK _).2 h))
  -- a map of the plane that agrees with it on a ring
  set a : ℝ := s / 4 with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨κ, κ0, κ1, hcap⟩ := exists_caps ha0
  obtain ⟨c, c1, c2, c3⟩ := hcap η hη 0 zero_mem_M
  obtain ⟨τ, hτ, hτΨ⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ z, a ≤ green_function η z → green_function η z ≤ s → τ ≤ green_function η' (Ψ z) := by
    have hC : IsCompact {z | a ≤ green_function η z ∧ green_function η z ≤ s} := Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const (continuous_green_function η)).inter (isClosed_le (continuous_green_function η) continuous_const)) ((isBounded_sublevel (c := η) (s + 1)).subset fun z hz => by
      have h2 : green_function η z ≤ s := hz.2
      show green_function η z < s + 1; linarith)
    have hi : ((a : ℂ) * I).im = a := by simp
    have hne : pt η (a * I) ∈ {z | a ≤ green_function η z ∧ green_function η z ≤ s} := by
      have h2 : green_function η (pt η (a * I)) = a := by rw [green_pt hη (by rw [hi]; exact ha0), hi]
      exact ⟨h2.ge, by rw [h2, ha]; linarith⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hC.exists_isMinOn ⟨_, hne⟩ ((continuous_green_function η').comp Ψh.continuous).continuousOn
    refine ⟨green_function η' (Ψ z₀), (green_function_pos_iff_not_mem_K η' _).2 fun h => ?_, fun z h1 h2 => hmin ⟨h1, h2⟩⟩
    have h3 := hz₀.1
    rw [(green_function_eq_zero_iff_mem_K η _).2 ((hK _).2 h)] at h3; linarith
  obtain ⟨κ', κ0', κ1', hcap'⟩ := exists_caps hτ
  obtain ⟨c', c1', c2', c3'⟩ := hcap' η' hη' 0 zero_mem_M
  have cq : ∀ {c : ℂ → ℂ} {κ : ℝ}, 0 ≤ κ → IsDiffeo c κ → IsQCGeometric c ((1 + κ) / (1 - κ)) := fun {c κ} h0 hc => by
    obtain ⟨b, h1, h2⟩ := normInf_of_diffeo hc h0
    exact geometric_of_normInf h0 hc.lt_one h1 h2
  have gc := cq κ0 c1
  set ci : ℂ → ℂ := ⇑(c1.homeo.homeomorph c).symm with hci
  have e1 : ∀ z, ci (c z) = z := fun z => (c1.homeo.homeomorph c).symm_apply_apply z
  have gci : IsQCGeometric ci ((1 + κ) / (1 - κ)) := isQCGeometric_inv_of_isQCGeometric gc
  have gh := ((cq κ0' c1').comp (geometric hΨ)).comp gci
  set h₀ : ℂ → ℂ := (c' ∘ Ψ) ∘ ci with hh₀
  have h00 : h₀ 0 = 0 := by
    show c' (Ψ (ci 0)) = 0
    have h1 : ci 0 = η := (congrArg ci c3.symm).trans (e1 η)
    rw [h1, hval, c3']
  have heq : ∀ ζ : ℂ, Real.exp a ≤ ‖ζ‖ → ‖ζ‖ ≤ Real.exp s → h₀ ζ = B ζ := fun ζ h1 h2 => by
    have hζ : 1 < ‖ζ‖ := (Real.one_lt_exp_iff.2 ha0).trans_le h1
    have g1 : a ≤ green_function η (psiU η ζ) := by rw [hgr hζ]; exact (Real.le_log_iff_exp_le (by linarith)).2 h1
    have g2 : green_function η (psiU η ζ) ≤ s := by rw [hgr hζ]; exact (Real.log_le_iff_le_exp (by linarith)).2 h2
    have e2 : c (psiU η ζ) = ζ := by
      rw [c2 _ g1, bconj, show phiU (η, psiU η ζ) = ζ from (psiU_mem (hOm hη hζ)).2, psiU_zero hζ]
    show c' (Ψ (ci ζ)) = B ζ
    conv_lhs => rw [← e2]
    rw [e1, c2' _ (hτΨ _ g1 g2), bconj]
    exact psiU_zero (Bm ζ hζ)
  obtain ⟨g₁, G1, G2, -, G4⟩ := exists_conj_extension (B := B) ha0 (show 2 * a ≤ s by rw [ha]; linarith) Bc (fun ζ h _ => Bm ζ h) B2 gh h00 heq
  -- the dilatation in the disc
  obtain ⟨b₁, -, Gb⟩ := isQCAnalytic_of_isQCGeometric G1.1 G1
  have hdil : ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) (Real.exp s) → ‖b₁.μ z‖ ≤ compBound (compBound 0 k) 0 := by
    have h1 : ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) (Real.exp s) \ Metric.sphere 0 1 → ‖dzbar g₁ z‖ ≤ compBound (compBound 0 k) 0 * ‖dz g₁ z‖ := by
      refine ae_of_local_on fun z hz => ?_
      have hz1 : ‖z‖ < Real.exp s := mem_ball_zero_iff.1 hz.1
      have hz2 : ‖z‖ ≠ 1 := fun h => hz.2 (mem_sphere_zero_iff_norm.2 h)
      have hq : QcAt (compBound (compBound 0 k) 0) g₁ z := by
        rcases lt_or_gt_of_ne hz2 with h | h
        · refine ((qcAt_of_holo (T := fun z => z) analyticAt_id (by rw [deriv_id'']; exact one_ne_zero)).mono k30).congr ?_
          have o1 : {w : ℂ | ‖w‖ < 1} ∈ 𝓝 z := (isOpen_lt continuous_norm continuous_const).mem_nhds h
          filter_upwards [o1] with w hw using G4 w (le_of_lt hw)
        · refine (Bq z h).congr ?_
          have o1 : {w : ℂ | 1 < ‖w‖} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_norm).mem_nhds h
          have o2 : {w : ℂ | ‖w‖ < Real.exp s} ∈ 𝓝 z := (isOpen_lt continuous_norm continuous_const).mem_nhds hz1
          filter_upwards [o1, o2] with w hw hw' using G2 w hw (le_of_lt hw')
      obtain ⟨u, bu, u1, u2, U, hU, u3⟩ := hq
      obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 u2
      refine ⟨U ∩ V, inter_mem hU (hVo.mem_nhds hzV), u3.mono fun w hw hwU => ?_⟩
      have e : g₁ =ᶠ[𝓝 w] u := by filter_upwards [hVo.mem_nhds hwU.2] with x hx using hV hx
      have e1 : fderiv ℝ g₁ w = fderiv ℝ u w := e.fderiv_eq
      have e2 : dzbar g₁ w = dzbar u w ∧ dz g₁ w = dz u w := by constructor <;> simp [dz, dzbar, e1]
      rw [e2.1, e2.2]; exact hw hwU.1
    have h2 : ∀ᵐ z : ℂ, z ∉ Metric.sphere (0 : ℂ) 1 := measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 1)
    filter_upwards [h1, h2, Gb.1.2, Gb.2.2] with z a1 a2 a3 a4 hz
    have a5 := a1 ⟨hz, a2⟩
    rw [a4, norm_mul] at a5
    exact le_of_mul_le_mul_right a5 (norm_pos_iff.2 (dz_ne_of_det a3))
  obtain ⟨g, g1, g2⟩ := hQ g₁ b₁ Gb hdil
  have one_le : (1 : ℝ) ≤ Real.exp (s / 2) := Real.one_le_exp (by positivity)
  have gid : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → g ζ = ζ := fun ζ hζ => by rw [g2 ζ (hζ.trans one_le), G4 ζ hζ]
  have gB : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ≤ Real.exp (s / 2) → g ζ = B ζ := fun ζ h1 h2 => by rw [g2 ζ h2, G2 ζ h1 (h2.trans (Real.exp_le_exp.2 (by linarith)))]
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := exists_square_lift (b := s / 2) (by positivity) g1 (gid 0 (by simp)) fun ζ h1 h2 => by
    rw [gB ζ h1 (by nlinarith), gB _ (by rw [norm_pow]; exact one_lt_pow₀ h1 two_ne_zero) (by rw [norm_pow]; exact h2), B2 ζ h1 (h2.trans (Real.exp_le_exp.2 (by linarith)))]
  have Fc := F1.2.1.isHomeomorph.continuous
  refine ⟨g, F, g1, gid, F1.2.1.isHomeomorph, F2, F3, fun v hv => ?_, fun v h1 h2 => F4 v h1 (by linarith), fun v h1 h2 => ?_⟩
  · obtain ⟨n, hn⟩ := lifts_differ Fc continuous_id (S := {v : ℂ | v.im ≤ 0}) (convex_halfSpace_im_le 0).isPreconnected fun v hv => by
      rw [F2, gid _ (by rw [norm_ex]; exact Real.exp_le_one_iff.2 hv)]; rfl
    have h3 := hn 0 (by simp)
    rw [F5 0 (by simp)] at h3
    have h4 : (n : ℂ) * (2 * π) = 0 := by simpa using h3.symm
    have h5 := hn v hv
    rw [h4, add_zero] at h5; exact h5
  · have h3 : 1 < ‖ex v‖ := by rw [norm_ex]; exact Real.one_lt_exp_iff.2 h1
    show psiU η' (ex (F v)) = _
    rw [F2, gB _ h3 (by rw [norm_ex]; exact Real.exp_le_exp.2 (by linarith))]
    exact bconj_self hη' fun h => h1K h3 ((hK _).2 h)

end

end MLC.Qc

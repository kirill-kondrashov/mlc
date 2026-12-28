import MlcUnconditional.LevelGrowth
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Chains of bounded type

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* `Thick.exists_subset`: the pull-backs of a thickening shrink to the small Julia set.
* `IsConj.push`: a deeper thickening of `c` goes to a thickening of the straightening `c'` (the converse of `exists_step`).
* `Chain b c p V`: nested thickenings for periods `p 0 ∣ p 1 ∣ ⋯` with quotients between `2` and `b`, without crossed renormalizations.
* **`Chain.straighten`**: the straightening of the first level of a chain has a chain of the same type.
* `UniformFirstLevels b`: the first levels of all chains of the type `b` have one bound. **`exists_growth_of_chains`**: then the energies at the level `n` are at most `Δⁿ E₀`, with constants that depend on `b` only.

`UniformFirstLevels` is not proved here, and neither is that a parameter of bounded type in the sense of rays (`RayBoundedType`) has a chain.
-/

open Set Filter Topology Metric NoWanderingDomains MeasureTheory
open MLC.Quadratic MLC.Research.WDY MLC.Foundations.Riem
open scoped ENNReal

namespace MLC.Qc

variable {c c' : ℂ} {p q m : ℕ} {V V₁ D : Set ℂ} {τ : ℝ} {E : ℝ≥0∞} {h : ℂ → ℂ} {t₀ : ℝ}

/-- A compact set in an open set has a cut-off function of finite energy. -/
theorem exists_capLt {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) : ∃ E, CapLt K O E := by
  obtain ⟨δ, hδ, h1⟩ := hK.exists_cthickening_subset_open hO hKO
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1) (s := (thickening δ K)ᶜ) (t := cthickening (δ / 2) K) isOpen_thickening.isClosed_compl isClosed_cthickening
    (disjoint_compl_left_iff_subset.mpr (cthickening_subset_thickening' hδ (by linarith) K))
  have hsupp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun z hz => ?_) isClosed_cthickening
    by_contra h2
    exact hz ((hf3 z).mp fun h3 => h2 (thickening_subset_cthickening _ _ h3))
  have hc : HasCompactSupport f := hK.cthickening.of_isClosed_subset (isClosed_tsupport f) hsupp
  have hE : Covering.energy f ≠ ⊤ := (Covering.integrable_energy hf1 hc).lintegral_lt_top.ne
  refine ⟨Covering.energy f + 1, f, hf1, hc, fun z => hf2 (mem_range_self z), ?_, hsupp.trans h1, ENNReal.lt_add_right hE one_ne_zero⟩
  exact eventually_nhdsSet_iff_exists.mpr ⟨thickening (δ / 2) K, isOpen_thickening, self_subset_thickening (half_pos hδ) K, fun z hz => (hf4 z).mp (thickening_subset_cthickening _ _ hz)⟩

theorem Thick.isCompact_stay (h : Thick c p V τ E) (hp : 1 ≤ p) : IsCompact (stay c p V) := by
  obtain ⟨g, -, -, -, h4, -⟩ := h.exists_quadraticLike hp
  exact h4 ▸ g.isCompact_filled

theorem Thick.stay_subset (h : Thick c p V τ E) : stay c p V ⊆ V := fun _ hz => h.closure_subset (subset_closure (hz 0))

theorem Thick.isPreconnected_stay (h : Thick c p V τ E) (hp : 1 ≤ p) : IsPreconnected (stay c p V) := by
  obtain ⟨g, -, h2, -, h4, h5⟩ := h.exists_quadraticLike hp
  exact h4 ▸ isPreconnected_filled g (h4 ▸ h.zero_mem) h5 (by rw [h2]; exact fun e => NormedSpace.unbounded_univ ℂ ℂ (e ▸ h.bounded))

/-- The small Julia set does not change under a pull-back. -/
theorem Thick.stay_pull (h : Thick c p V τ E) (hp : 1 ≤ p) : stay c p (comp c p V) = stay c p V ∧ comp c p (comp c p V) ⊆ comp c p V := by
  have h0 := h.zero_mem 0
  have hV : comp c p V ⊆ V := subset_closure.trans h.closure_subset
  have hstep : ∀ z ∈ stay c p V, (fc c)^[p] z ∈ stay c p V := fun z hz k => by
    rw [← Function.iterate_add_apply, show p * k + p = p * (k + 1) by ring]; exact hz (k + 1)
  have h1 : comp c p (comp c p V) ⊆ comp c p V := isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn ((hstep 0 h.zero_mem) 0)) ((comp_subset c p _).trans (preimage_mono hV))
  have h2 : stay c p V ⊆ comp c p (comp c p V) := (h.isPreconnected_stay hp).subset_connectedComponentIn h.zero_mem fun z hz => hstep z hz 0
  refine ⟨Subset.antisymm (fun z hz k => h1 (hz k)) fun z hz k => h2 fun i => ?_, h1⟩
  rw [← Function.iterate_add_apply, ← mul_add]; exact hz _

/-- The pulled back thickenings. -/
noncomputable def pulls (c : ℂ) (p : ℕ) (V : Set ℂ) : ℕ → Set ℂ
  | 0 => V
  | j + 1 => comp c p (pulls c p V j)

theorem Thick.pulls (h : Thick c p V τ E) (hp : 1 ≤ p) (j : ℕ) : (∃ τ E, Thick c p (pulls c p V j) τ E) ∧ stay c p (Qc.pulls c p V j) = stay c p V := by
  induction j with
  | zero => exact ⟨⟨τ, E, h⟩, rfl⟩
  | succ j ih =>
    obtain ⟨⟨τ', E', h'⟩, h2⟩ := ih
    exact ⟨⟨_, _, h'.pull hp⟩, (h'.stay_pull hp).1.trans h2⟩

/-- **The pulled back thickenings shrink to the small Julia set.** -/
theorem Thick.exists_subset (h : Thick c p V τ E) (hp : 1 ≤ p) {O : Set ℂ} (hO : IsOpen O) (hsO : stay c p V ⊆ O) : ∃ V' ⊆ V, (∃ τ E, Thick c p V' τ E) ∧ stay c p V' = stay c p V ∧ V' ⊆ O := by
  have hdec : ∀ j, closure (Qc.pulls c p V (j + 1)) ⊆ Qc.pulls c p V j := fun j => by
    obtain ⟨⟨_, _, h'⟩, -⟩ := h.pulls hp j
    exact h'.closure_subset
  have hanti : Antitone (Qc.pulls c p V) := antitone_nat_of_succ_le fun j => subset_closure.trans (hdec j)
  have hinter : ⋂ j, closure (Qc.pulls c p V (j + 1)) ⊆ O := by
    intro z hz
    refine hsO ?_
    have hz' : ∀ j, z ∈ Qc.pulls c p V j := fun j => hdec j (mem_iInter.mp hz j)
    have key : ∀ k j, (fc c)^[p * k] z ∈ Qc.pulls c p V j := by
      intro k
      induction k with
      | zero => exact hz'
      | succ k ih =>
        intro j
        rw [show p * (k + 1) = p + p * k by ring, Function.iterate_add_apply]
        exact comp_subset c p _ (ih (j + 1))
    exact fun k => key k 1
  have hcpt : ∀ j, IsCompact (closure (Qc.pulls c p V (j + 1))) := fun j => (h.bounded.subset (hanti (Nat.zero_le (j + 1)))).isCompact_closure
  obtain ⟨j, hj⟩ := exists_subset_nhds_of_isCompact' (V := fun j => closure (Qc.pulls c p V (j + 1))) (directed_of_isDirected_le fun i j hij => closure_mono (hanti (by omega))) hcpt (fun _ => isClosed_closure) (U := O) (hO.mem_nhdsSet.mpr hinter)
  obtain ⟨h1, h2⟩ := h.pulls hp (j + 1)
  exact ⟨_, hanti (Nat.zero_le _), h1, h2, subset_closure.trans hj⟩

/-- **A deeper thickening goes to the straightening.** -/
theorem IsConj.push (H : IsConj c c' q V₁ D h t₀) (hh : ContinuousOn h V₁) (hK : ∀ z ∈ V₁, z ∈ stay c q V₁ ↔ h z ∈ K c') (himg : ∀ O ⊆ V₁, IsOpen O → IsOpen (h '' O) ∧ (IsSimplyConnected O → IsSimplyConnected (h '' O)))
    (hq : 1 ≤ q) (hT₁ : IsOpen V₁) (hcV : comp c q V₁ ⊆ V₁) (hm : 1 ≤ m) (hT : Thick c (q * m) V τ E) (hsub : stay c (q * m) V ⊆ stay c q V₁) :
    ∃ V' : Set ℂ, (∃ τ E, Thick c' m V' τ E) ∧ stay c' m V' = h '' stay c (q * m) V := by
  -- the points of `V₁` whose orbits are below the level for `m` steps
  have hLo : IsOpen {w | 2 ^ m * green_function c' w < t₀} := isOpen_lt (continuous_const.mul (continuous_green_function c')) continuous_const
  have hOo : IsOpen (V₁ ∩ h ⁻¹' {w | 2 ^ m * green_function c' w < t₀}) := hh.isOpen_inter_preimage hT₁ hLo
  have hstV : stay c q V₁ ⊆ V₁ := fun z hz => hcV (hz 0)
  have hG0 : ∀ z ∈ stay c (q * m) V, z ∈ V₁ ∧ green_function c' (h z) = 0 := fun z hz => by
    have h1 := hstV (hsub hz)
    exact ⟨h1, (green_function_eq_zero_iff_mem_K c' _).mpr ((hK z h1).mp (hsub hz))⟩
  obtain ⟨X, hXV, ⟨τ', E', hX⟩, hXs, hXO⟩ := hT.exists_subset (Nat.mul_pos hq hm) hOo fun z hz => ⟨(hG0 z hz).1, by
    show 2 ^ m * green_function c' (h z) < t₀
    rw [(hG0 z hz).2, mul_zero]; exact H.pos⟩
  rw [← hXs] at hG0
  have hXV₁ : X ⊆ V₁ := hXO.trans inter_subset_left
  have hXG : ∀ z ∈ X, 2 ^ m * green_function c' (h z) < t₀ := fun z hz => (hXO hz).2
  have hit : ∀ z ∈ X, (fc c)^[q * m] z ∈ V₁ ∧ h ((fc c)^[q * m] z) = (fc c')^[m] (h z) := fun z hz => H.iterate (hXV₁ hz) fun i hi => by
    refine lt_of_le_of_lt ?_ (hXG z hz)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi.le) (green_function_nonneg c' _)
  set U := comp c (q * m) X with hU
  have h0U : (0 : ℂ) ∈ U := hX.zero_mem 0
  have hUX : U ⊆ X := subset_closure.trans hX.closure_subset
  have hUo : IsOpen U := (hX.open'.preimage (((MLC.Quadratic.differentiable_fc c).iterate (q * m)).continuous)).connectedComponentIn
  have hUc : IsCompact (closure U) := (hX.bounded.subset hUX).isCompact_closure
  have hcl : closure (h '' U) ⊆ h '' closure U := closure_minimal (image_mono subset_closure) (hUc.image_of_continuousOn (hh.mono (hX.closure_subset.trans hXV₁))).isClosed
  have hYsub : h '' U ⊆ (fc c')^[m] ⁻¹' (h '' X) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, comp_subset c (q * m) X hz, (hit z (hUX hz)).2⟩
  have hY0 : (0 : ℂ) ∈ h '' U := ⟨0, h0U, H.zero⟩
  have e : comp c' m (h '' X) = h '' U := by
    refine Subset.antisymm ?_ ((isPreconnected_connectedComponentIn.image _ (hh.mono (hUX.trans hXV₁))).subset_connectedComponentIn hY0 hYsub)
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (himg U (hUX.trans hXV₁) hUo).1 ⟨0, mem_connectedComponentIn (hYsub hY0), hY0⟩ ?_
    rintro w ⟨hw1, hw2⟩
    obtain ⟨z, hz, rfl⟩ := hcl hw1
    have hzX := hX.closure_subset hz
    obtain ⟨y, hy, hy'⟩ := comp_subset c' m _ hw2
    refine ⟨z, mem_comp_of_closure h0U hz ?_, rfl⟩
    rw [← (hit z hzX).2] at hy'
    rwa [← H.inj (hXV₁ hy) (hit z hzX).1 hy']
  have est : stay c' m (h '' X) = h '' stay c (q * m) X := by
    ext w
    constructor
    · intro hw
      have hw' : ∀ k, (fc c')^[m * k] w ∈ h '' U := fun k => e ▸ hw k
      obtain ⟨z, hz, hzw⟩ := hw' 0
      refine ⟨z, fun k => ?_, hzw⟩
      have key : ∀ k, (fc c)^[q * m * k] z ∈ U ∧ h ((fc c)^[q * m * k] z) = (fc c')^[m * k] w := by
        intro k
        induction k with
        | zero => exact ⟨hz, hzw⟩
        | succ k ih =>
          have h1 := hit _ (hUX ih.1)
          rw [ih.2, ← Function.iterate_add_apply, ← Function.iterate_add_apply, show q * m + q * m * k = q * m * (k + 1) by ring, show m + m * k = m * (k + 1) by ring] at h1
          obtain ⟨y, hy, hy'⟩ := hw' (k + 1)
          rw [← h1.2] at hy'
          exact ⟨H.inj (hXV₁ (hUX hy)) h1.1 hy' ▸ hy, h1.2⟩
      exact (key k).1
    · rintro ⟨z, hz, rfl⟩ k
      rw [e]
      obtain ⟨h1, h2⟩ := hG0 z hz
      refine ⟨_, hz k, ?_⟩
      rw [mul_assoc]
      exact (H.iterate_of_zero h1 h2 (m * k)).2
  have hopen := himg X hXV₁ hX.open'
  have hG' : ∀ w ∈ h '' X, green_function c' w < t₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact lt_of_le_of_lt (le_mul_of_one_le_left (green_function_nonneg c' _) (one_le_pow₀ one_le_two)) (hXG z hz)
  have hstc : IsCompact (stay c' m (h '' X)) := by
    rw [est]; exact (hX.isCompact_stay (Nat.mul_pos hq hm)).image_of_continuousOn (hh.mono (hX.stay_subset.trans hXV₁))
  have hstX : stay c' m (h '' X) ⊆ h '' X := by rw [est]; exact image_mono hX.stay_subset
  obtain ⟨E'', hE''⟩ := exists_capLt hstc hopen.1 hstX
  refine ⟨h '' X, ⟨t₀, E'', hopen.1, hopen.2 hX.simply, ?_, fun j hj0 hjm hj => ?_, ?_, ?_, hG', hE''⟩, by rw [est, hXs]⟩
  · refine (isBounded_iff_forall_norm_le.mpr ⟨_, fun w hw => norm_le_of_green_le c' (hG' w hw).le⟩)
  · obtain ⟨z, hz, hz'⟩ := hj
    have h2 : green_function c' (h 0) = 0 := (hG0 0 hX.zero_mem).2
    have h3 := H.iterate_of_zero H.zero_mem h2 j
    rw [H.zero, ← hz'] at h3
    have h4 := H.inj (hXV₁ hz) h3.1 h3.2.symm
    exact hX.crit (q * j) (Nat.mul_pos hq hj0) (Nat.mul_lt_mul_of_pos_left hjm hq) (h4 ▸ hz)
  · rw [e]; exact hcl.trans (image_mono hX.closure_subset)
  · rw [est]; exact ⟨0, hX.zero_mem, H.zero⟩

/-- **A chain of thickenings of bounded type.** The periods `p 0 ∣ p 1 ∣ ⋯`, `p 0 ≥ 2`, have quotients between `2` and `b`, the small Julia sets are nested, the critical orbit is in the one of the level `n` only at the multiples of `p n`, and the images of a small Julia set do not cut it (`simple`).
The last condition excludes the crossed renormalizations of McMullen, whose small Julia sets cross at a fixed point. Without it there are chains of the type `2` in limbs of `M` that seem to accumulate at `1/4`, and `UniformFirstLevels` would then be false. -/
structure Chain (b : ℕ) (c : ℂ) (p : ℕ → ℕ) (V : ℕ → Set ℂ) : Prop where
  two_le : 2 ≤ p 0
  le : p 0 ≤ b
  dvd : ∀ n, p n ∣ p (n + 1)
  lower : ∀ n, 2 * p n ≤ p (n + 1)
  upper : ∀ n, p (n + 1) ≤ b * p n
  thick : ∀ n, ∃ τ E, Thick c (p n) (V n) τ E
  nest : ∀ n, stay c (p (n + 1)) (V (n + 1)) ⊆ stay c (p n) (V n)
  sep : ∀ n j, ¬ p n ∣ j → (fc c)^[j] 0 ∉ stay c (p n) (V n)
  simple : ∀ n j, ¬ p n ∣ j → IsPreconnected (stay c (p n) (V n) \ (fc c)^[j] '' stay c (p n) (V n))

/-- **The straightening of the first level of a chain has a chain of the same type.** -/
theorem Chain.straighten {b : ℕ} {p : ℕ → ℕ} {V : ℕ → Set ℂ} (hc : Chain b c p V) {τ₁ : ℝ} {E₁ : ℝ≥0∞} (hT₁ : Thick c (p 0) V₁ τ₁ E₁) (hsub : stay c (p 1) (V 1) ⊆ stay c (p 0) V₁) (hs : IsStraightening c c' (p 0) V₁) :
    ∃ V', Chain b c' (fun n => p (n + 1) / p 0) V' := by
  obtain ⟨-, D, h, t₀, H, -, hh, -, hK, himg⟩ := hs
  have hq : 1 ≤ p 0 := by linarith [hc.two_le]
  have hdv : ∀ n, p 0 ∣ p n := fun n => by
    induction n with
    | zero => exact dvd_rfl
    | succ n ih => exact ih.trans (hc.dvd n)
  have hpm : ∀ n, p 0 * (p n / p 0) = p n := fun n => Nat.mul_div_cancel' (hdv n)
  have hpos : ∀ n, 1 ≤ p n := fun n => by
    induction n with
    | zero => exact hq
    | succ n ih => linarith [hc.lower n]
  have hm : ∀ n, 1 ≤ p n / p 0 := fun n => Nat.div_pos (Nat.le_of_dvd (hpos n) (hdv n)) hq
  have hnest : ∀ n, stay c (p (n + 1)) (V (n + 1)) ⊆ stay c (p 0) V₁ := fun n => by
    induction n with
    | zero => exact hsub
    | succ n ih => exact (hc.nest (n + 1)).trans ih
  have hpush : ∀ n, ∃ V' : Set ℂ, (∃ τ E, Thick c' (p (n + 1) / p 0) V' τ E) ∧ stay c' (p (n + 1) / p 0) V' = h '' stay c (p (n + 1)) (V (n + 1)) := fun n => by
    obtain ⟨τ, E, hT⟩ := hc.thick (n + 1)
    have h1 := H.push (m := p (n + 1) / p 0) (V := V (n + 1)) (τ := τ) (E := E) hh hK himg hq hT₁.open' (subset_closure.trans hT₁.closure_subset) (hm _) (by rw [hpm]; exact hT) (by rw [hpm]; exact hnest n)
    rwa [hpm] at h1
  choose V' hV' hst using hpush
  have hdj : ∀ n j, ¬ p (n + 1) / p 0 ∣ j → ¬ p (n + 1) ∣ p 0 * j := fun n j hj h5 => hj (by
    rw [← hpm (n + 1)] at h5
    exact Nat.dvd_of_mul_dvd_mul_left hq h5)
  have hV₁ : ∀ n, stay c (p (n + 1)) (V (n + 1)) ⊆ V₁ := fun n => (hnest n).trans hT₁.stay_subset
  refine ⟨V', ?_, ?_, fun n => Nat.div_dvd_div (hdv _) (hc.dvd _), fun n => ?_, fun n => ?_, hV', fun n => ?_, fun n j hj hmem => ?_, fun n j hj => ?_⟩
  · exact (Nat.le_div_iff_mul_le hq).mpr (hc.lower 0)
  · exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hc.upper 0)
  · refine (Nat.le_div_iff_mul_le hq).mpr ?_
    calc 2 * (p (n + 1) / p 0) * p 0 = 2 * (p 0 * (p (n + 1) / p 0)) := by ring
      _ = 2 * p (n + 1) := by rw [hpm]
      _ ≤ _ := hc.lower (n + 1)
  · refine Nat.div_le_of_le_mul ?_
    calc p (n + 1 + 1) ≤ b * p (n + 1) := hc.upper (n + 1)
      _ = b * (p 0 * (p (n + 1) / p 0)) := by rw [hpm]
      _ = _ := by ring
  · rw [hst, hst]; exact image_mono (hc.nest (n + 1))
  · -- the critical orbit
    rw [hst] at hmem
    obtain ⟨z, hz, hz'⟩ := hmem
    obtain ⟨τ, E, hT⟩ := hc.thick (n + 1)
    have h2 : green_function c' (h 0) = 0 := (green_function_eq_zero_iff_mem_K c' _).mpr ((hK 0 (hV₁ n hT.zero_mem)).mp (hnest n hT.zero_mem))
    have h3 := H.iterate_of_zero H.zero_mem h2 j
    rw [H.zero, ← hz'] at h3
    have h4 := H.inj (hV₁ n hz) h3.1 h3.2.symm
    exact hc.sep (n + 1) (p 0 * j) (hdj n j hj) (h4 ▸ hz)
  · -- the images do not cut
    rw [hst]
    set S := stay c (p (n + 1)) (V (n + 1)) with hS
    have h2 : ∀ z ∈ S, (fc c)^[p 0 * j] z ∈ V₁ ∧ h ((fc c)^[p 0 * j] z) = (fc c')^[j] (h z) := fun z hz =>
      H.iterate_of_zero (hV₁ n hz) ((green_function_eq_zero_iff_mem_K c' _).mpr ((hK z (hV₁ n hz)).mp (hnest n hz))) j
    have h3 : (fc c)^[p 0 * j] '' S ⊆ V₁ := by rintro _ ⟨z, hz, rfl⟩; exact (h2 z hz).1
    have h4 : (fc c')^[j] '' (h '' S) = h '' ((fc c)^[p 0 * j] '' S) := by
      rw [image_image, image_image]
      exact image_congr fun z hz => (h2 z hz).2.symm
    have h5 : h '' S \ h '' ((fc c)^[p 0 * j] '' S) = h '' (S \ (fc c)^[p 0 * j] '' S) := by
      ext w
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hn⟩
        exact ⟨z, ⟨hz, fun h6 => hn (mem_image_of_mem h h6)⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
        refine ⟨mem_image_of_mem h hz, fun ⟨y, hy, e⟩ => hn ?_⟩
        rwa [← H.inj (h3 hy) (hV₁ n hz) e]
    rw [h4, h5]
    exact (hc.simple (n + 1) (p 0 * j) (hdj n j hj)).image _ (hh.mono (sdiff_subset.trans (hV₁ n)))

/-- **What is left for the growth**: the first levels of all chains of the type `b` have one bound `ρ`. -/
def UniformFirstLevels (b : ℕ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (c : ℂ) (p : ℕ → ℕ) (V : ℕ → Set ℂ), Chain b c p V → ∃ V₁ u, FirstLevel ρ c (p 0) V₁ u ∧ stay c (p 1) (V 1) ⊆ stay c (p 0) V₁

/-- **Exponential growth for the bounded types**, if the first levels are uniform. -/
theorem exists_growth_of_chains {b : ℕ} (hb : UniformFirstLevels b) : ∃ Δ E₀ : ℝ≥0∞, Δ ≠ ⊤ ∧ E₀ ≠ ⊤ ∧ ∀ (c : ℂ) (p : ℕ → ℕ) (V : ℕ → Set ℂ), Chain b c p V → ∀ n : ℕ, ∃ (P : ℕ) (U : Set ℂ), 2 ^ (n + 1) ≤ P ∧ Thick c P U 1 (Δ ^ n * E₀) := by
  obtain ⟨ρ, h0, h1, hρ⟩ := hb
  obtain ⟨Δ, E₀, hΔ, hE, H⟩ := exists_growth h0 h1
  refine ⟨Δ, E₀, hΔ, hE, fun c p V hc n => H {c | ∃ p V, Chain b c p V} ?_ n c ⟨p, V, hc⟩⟩
  rintro c ⟨p, V, hc⟩
  obtain ⟨V₁, u, hF, hsub⟩ := hρ c p V hc
  obtain ⟨E, hT⟩ := hF.thick
  exact ⟨p 0, V₁, u, hF, fun c' hs => ⟨_, hc.straighten hT hsub hs⟩⟩

end MLC.Qc

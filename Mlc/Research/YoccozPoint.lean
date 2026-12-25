import Mlc.Research.YoccozCut
import Mlc.Research.PlaneRegions

/-!
# The parameter pieces shrink to the parameter

`W` is the open set of an `InnerFamily`, and finitely many points `Y` bound it in `M`.

**`InnerFamily.iInter_closure_eq`**: if the sum of `2^{-critCount}` over the `k` with an inner piece of depth `m` is infinite, `⋂ closure 𝒫_n = {c₀}`.

Proof. Otherwise the component `E'` of `c₀` in the part of the intersection in a small closed disc is not a point. The weighted means of the functions
`V_k` (`meanFn`), times a logarithmic cut-off about the points of `Y`, are `1` on `E'`, `0` off a fixed disc, and have arbitrarily small energy; so
`E'` is a point (`subsingleton_of_small_energy`).

The gradient of `V_k` lives in `𝒫_{N+k} ∖ 𝒫_{N+k+m}`. For `m > 1` these sets are not disjoint, so only the `k` of one residue class modulo `m` are used
(`exists_class_tsum_eq_top`).

This is section 6 of `docs/plans/yoccoz_theorem_proof.md`, step Y6 of `docs/plans/yoccoz_theorem.md`, and
section 3.8 of `docs/plans/preperiodic_rays.md`.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

/-- A tail of a divergent sum of positive terms has arbitrarily large finite sums. -/
lemma exists_finset_sum_gt {Q : ℕ → Prop} [DecidablePred Q] {D : ℕ → ℕ} (hD : ∀ k, 1 ≤ D k)
    (h : ∑' k : ℕ, (if Q k then ((D k : ℕ) : ℝ≥0∞)⁻¹ else 0) = ⊤) (k₁ : ℕ) (X : ℝ) :
    ∃ J : Finset ℕ, (∀ k ∈ J, k₁ ≤ k ∧ Q k) ∧ X < ∑ k ∈ J, ((D k : ℕ) : ℝ)⁻¹ := by
  set f : ℕ → ℝ≥0∞ := fun k => if Q k then ((D k : ℕ) : ℝ≥0∞)⁻¹ else 0 with hf
  have hfin : ∀ k, f k ≠ ⊤ := fun k => by
    simp only [hf]; split_ifs
    · exact ENNReal.inv_ne_top.2 (by have := hD k; exact_mod_cast (by omega : D k ≠ 0))
    · exact ENNReal.zero_ne_top
  have hg : ∑' k, (if k₁ ≤ k then f k else 0) = ⊤ := by
    by_contra hne
    have h1 : ∑' k, f k ≤ ∑' k, (if k₁ ≤ k then f k else 0) + ∑' k, (if k < k₁ then f k else 0) := by
      rw [← tsum_add]
      refine tsum_le_tsum fun k => ?_
      by_cases hk : k₁ ≤ k
      · rw [ite_eq_left hk]; exact le_self_add
      · rw [ite_eq_right hk, ite_eq_left (not_le.1 hk)]; exact le_add_self
    have h2 : ∑' k, (if k < k₁ then f k else 0) ≠ ⊤ := by
      rw [tsum_eq_sum (s := Finset.range k₁) (fun k hk => ite_eq_right (by simpa using hk))]
      exact (ENNReal.sum_lt_top.2 fun k _ => by split_ifs; exacts [(hfin k).lt_top, ENNReal.zero_lt_top]).ne
    have h3 : ∑' k, f k = ⊤ := h
    rw [h3] at h1
    exact ENNReal.add_ne_top.2 ⟨hne, h2⟩ (top_unique h1)
  rw [tsum_eq_iSup_sum] at hg
  obtain ⟨J, hJ⟩ := lt_iSup_iff.1 (hg ▸ ENNReal.ofReal_lt_top (r := X))
  refine ⟨J.filter fun k => k₁ ≤ k ∧ Q k, fun k hk => (Finset.mem_filter.1 hk).2, ?_⟩
  have e : ∑ k ∈ J, (if k₁ ≤ k then f k else 0) = ENNReal.ofReal (∑ k ∈ J.filter fun k => k₁ ≤ k ∧ Q k, ((D k : ℕ) : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : (0 : ℝ) < D k := by exact_mod_cast hD k
    by_cases h1 : k₁ ≤ k <;> by_cases h2 : Q k <;> simp [hf, h1, h2, ENNReal.ofReal_inv_of_pos h0]
  rw [e] at hJ
  exact (ENNReal.ofReal_lt_ofReal_iff').1 hJ |>.1

/-- A divergent sum of positive terms diverges over one residue class modulo `m`. -/
lemma exists_class_tsum_eq_top {m : ℕ} (hm : 1 ≤ m) {Q : ℕ → Prop} [DecidablePred Q] {f : ℕ → ℝ≥0∞} (h : ∑' k, (if Q k then f k else 0) = ⊤) :
    ∃ i, ∑' k, (if Q k ∧ k % m = i then f k else 0) = ⊤ := by
  by_contra hno
  push Not at hno
  have h1 : ∑' k, (if Q k then f k else 0) = ∑ i ∈ Finset.range m, ∑' k, (if Q k ∧ k % m = i then f k else 0) := by
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun k => ?_
    by_cases hk : Q k
    · simp [hk, Nat.mod_lt k hm]
    · simp [hk]
  rw [h] at h1
  exact (ENNReal.sum_lt_top.2 fun i _ => (hno i).lt_top).ne h1.symm

variable {c c₀ : ℂ} {ρ : ℝ}

namespace InnerFamily

variable {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (H : InnerFamily W Γ Θ)
include H

lemma isCompact_closure_famParaPiece (hρ : 0 < ρ) (n : ℕ) :
    IsCompact (closure (famParaPiece Γ ρ W n c₀)) := by
  refine (isCompact_sublevel_greenM ρ).of_isClosed_subset isClosed_closure (closure_minimal (fun x hx => ?_) (isClosed_le continuous_greenM continuous_const))
  have h1 := greenM_lt_of_mem (H.famParaPiece_anti hρ (Nat.zero_le n) hx)
  rw [pow_zero, div_one] at h1
  exact h1.le

omit H in
lemma iInter_subset_mandelbrot : ⋂ n, closure (famParaPiece Γ ρ W n c₀) ⊆ MandelbrotSet := by
  intro x hx
  rw [← greenM_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (green_function_nonneg x x)
  rw [zero_add]
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (ρ / ε) (one_lt_two (α := ℝ))
  have h1 : greenM x ≤ ρ / 2 ^ m := closure_minimal (t := {x | greenM x ≤ ρ / 2 ^ m}) (fun z hz => (greenM_lt_of_mem hz).le)
    (isClosed_le continuous_greenM continuous_const) (mem_iInter.1 hx m)
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hm
  linarith

/-- **The functions `V_k`** over a closed set `F` that contains no point of `Y`: they are `1` near the points of `𝒫_{N+k+m} ∩ F`, for the large
`k` with an inner piece, `0` off `𝒫_{N+k}`, and their energy is at most `C D_k`. -/
theorem exists_cut_functions {Y : Set ℂ} (hcl : closure W ∩ MandelbrotSet ⊆ W ∪ Y) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet)
    {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {D : ℕ → ℕ} (hD1 : ∀ k, 1 ≤ D k)
    (hD : ∀ k w, {c ∈ famParaPiece Γ ρ W (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤ D k)
    {F : Set ℂ} (hF : IsClosed F) (hyF : ∀ y ∈ Y, y ∉ F) : ∃ (V : ℕ → ℂ → ℝ) (C : ℝ) (k₁ : ℕ), 0 ≤ C ∧ (∀ k, ContDiff ℝ 1 (V k)) ∧
      (∀ k z, 0 ≤ V k z ∧ V k z ≤ 1) ∧ (∀ k z, z ∉ famParaPiece Γ ρ W (N + k) c₀ → V k z = 0 ∧ fderiv ℝ (V k) z = 0) ∧
      (∀ k ≥ k₁, ¬ FamTouch Γ ρ m c₀ (critF (N + k) c₀) → ∀ x ∈ famParaPiece Γ ρ W (N + k + m) c₀, x ∈ F → V k =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ k, Integrable fun x => ‖fderiv ℝ (V k) x‖ ^ 2) ∧ ∀ k, ∫ x, ‖fderiv ℝ (V k) x‖ ^ 2 ≤ C * D k := by
  set P : ℕ → Set ℂ := fun n => famParaPiece Γ ρ W n c₀ with hP
  have hPo : ∀ n, IsOpen (P n) := fun n => H.isOpen_famParaPiece n
  have hPa : ∀ {m n}, m ≤ n → P n ⊆ P m := fun hmn => H.famParaPiece_anti hρ hmn
  have hPc : ∀ n, IsCompact (closure (P n)) := H.isCompact_closure_famParaPiece hρ
  have hWo := H.isOpen
  -- the part of a piece off the root is in the wake
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, closure (P n₀) ∩ F ⊆ W := by
    refine exists_subset_nhds_of_isCompact (V := fun n => closure (P n) ∩ F)
      (Antitone.directed_ge fun m n hmn => inter_subset_inter_left _ (closure_mono (hPa hmn))) (fun n => (hPc n).inter_right (hF))
      (hWo.mem_nhdsSet.2 fun x hx => ?_)
    rw [mem_iInter] at hx
    have hxM : x ∈ MandelbrotSet := iInter_subset_mandelbrot (W := W) (Γ := Γ) (ρ := ρ) (c₀ := c₀) (mem_iInter.2 fun n => (hx n).1)
    have hxW : x ∈ closure (W) := closure_mono (fun z (hz : z ∈ P 0) => (connectedComponentIn_subset (famParaDom Γ ρ W 0) _ hz).1) (hx 0).1
    exact (hcl ⟨hxW, hxM⟩).resolve_right fun h => hyF x h (hx 0).2
  set Y' := closure (P n₀) ∩ F with hY'
  have hYc : IsCompact Y' := (hPc n₀).inter_right (hF)
  obtain ⟨A, hA, hAD, hAlim⟩ := H.exists_limit_compact hρ hc₀ hm N hYc hn₀
  obtain ⟨O, hO, hAO, C, hC, hCb⟩ := H.energy_bound_compact hρ hD1 hD hA hAD
  -- the cut-off in `𝒯_N`
  set Ω : Set (ℂ × ℂ) := {q | q.1 ∈ W ∧ q ∈ famDom Γ ρ N} with hΩ
  have hΩo : IsOpen Ω := isOpen_iff_mem_nhds.2 fun q hq => by
    exact ((continuous_fst.tendsto q).eventually (hWo.mem_nhds hq.1)).and (H.mem_famDom_eventually hq.1 (z₀ := q.2) hq.2)
  obtain ⟨K₁, hK₁, hAK₁, hK₁O⟩ := exists_compact_between hA (hO.inter hΩo) fun q hq => ⟨hAO hq, (hAD q hq).2⟩
  obtain ⟨K₂, hK₂, hK₁₂, hK₂O⟩ := exists_compact_between hK₁ (hO.inter hΩo) hK₁O
  obtain ⟨φ, hφ, hφr, hφs, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hK₁.isClosed hK₁₂
  have hφ01 : ∀ q, φ q ∈ Icc (0 : ℝ) 1 := fun q => hφr ⟨q, rfl⟩
  have hφt : tsupport φ ⊆ K₂ := closure_minimal (by rw [hφs]; exact interior_subset) hK₂.isClosed
  have hφc : HasCompactSupport φ := hK₂.of_isClosed_subset (isClosed_tsupport φ) hφt
  obtain ⟨K, hK⟩ := (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hφc.fderiv ℝ)
  obtain ⟨k₀, hk₀⟩ := hAlim (interior K₁) isOpen_interior hAK₁
  -- the functions
  set V : ℕ → ℂ → ℝ := fun k => cutV φ (P (N + k)) k with hV
  have hbd : ∀ k, ∀ x ∈ closure (P (N + k)), (x, critF k x) ∈ tsupport φ → x ∈ P (N + k) := fun k x hx h => by
    have h1 := (hK₂O (hφt h)).2
    exact H.mem_famParaPiece_of_closure hx ⟨h1.1, critF_mem_famDom.1 h1.2⟩
  have hVc : ∀ k, ContDiff ℝ 1 (V k) := fun k => contDiff_cutV (hPo _) hφ (hbd k)
  set T := volume (closure (P 0)) with hT
  have hTt : T ≠ ⊤ := (hPc 0).measure_lt_top.ne
  set C' : ℝ≥0∞ := ENNReal.ofReal (2 * K ^ 2) * (T + C) with hC'
  have hC't : C' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hTt, hC⟩)
  have hVe : ∀ k, ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (V k) x‖ ^ 2) ≤ C' * D k := fun k =>
    lintegral_cutV_le (hPo _) hφ hK (hbd k) hO (fun q hq => (hK₂O (hφt hq)).1) ((hPa (Nat.zero_le _)).trans subset_closure) (hD1 k) (hCb k)
  have hVm : ∀ k, AEStronglyMeasurable fun x => ‖fderiv ℝ (V k) x‖ ^ 2 := fun k =>
    (((hVc k).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
  have hVi : ∀ k, Integrable fun x => ‖fderiv ℝ (V k) x‖ ^ 2 := fun k => by
    refine ⟨hVm k, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
    exact (hVe k).trans_lt (ENNReal.mul_lt_top hC't.lt_top (ENNReal.natCast_lt_top _))
  have hVC : ∀ k, ∫ x, ‖fderiv ℝ (V k) x‖ ^ 2 ≤ C'.toReal * D k := fun k => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity) (hVm k)]
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hC't (ENNReal.natCast_ne_top _)) (hVe k)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  refine ⟨V, C'.toReal, max k₀ n₀, ENNReal.toReal_nonneg, hVc, fun k z => cutV_mem_Icc hφ01 z,
    fun k z hz => ⟨cutV_of_not_mem hz, fderiv_cutV_eq_zero (hbd k) (Or.inl hz)⟩, fun k h1 h2 x hx hxF => ?_, hVi, hVC⟩
  have hxP : x ∈ P (N + k) := hPa (Nat.le_add_right _ _) hx
  have hxY : x ∈ Y' := ⟨subset_closure (hPa (by have := le_max_right k₀ n₀; omega) hx), hxF⟩
  have h3 := hk₀ k ((le_max_left _ _).trans h1) h2 x hx hxY
  filter_upwards [(hPo _).mem_nhds hxP, (continuous_graph k).continuousAt.eventually (isOpen_interior.mem_nhds h3)] with z hz1 hz2
  show cutV φ (P (N + k)) k z = 1
  rw [cutV_of_mem hz1]; exact (hφ1 _).1 (interior_subset hz2)

/-- **Functions of small energy.** They are `1` on the points of `⋂ closure 𝒫_n` at a distance `> δ` from `Y`. -/
theorem exists_small_energy {Y : Set ℂ} (hcl : closure W ∩ MandelbrotSet ⊆ W ∪ Y) (hY : Y.Finite) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet)
    {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {D : ℕ → ℕ} (hD1 : ∀ k, 1 ≤ D k)
    (hD : ∀ k w, {c ∈ famParaPiece Γ ρ W (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤ D k)
    (hdiv : ∑' k : ℕ, (open scoped Classical in if ¬ FamTouch Γ ρ m c₀ (critF (N + k) c₀) then ((D k : ℕ) : ℝ≥0∞)⁻¹ else 0) = ⊤)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) : ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ z, z ∉ famParaPiece Γ ρ W 0 c₀ → u z = 0) ∧
      (∀ z ∈ ⋂ n, closure (famParaPiece Γ ρ W n c₀), (∀ y ∈ Y, δ < ‖z - y‖) → u z = 1) ∧ ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ ε := by
  set P : ℕ → Set ℂ := fun n => famParaPiece Γ ρ W n c₀ with hP
  have hPa : ∀ {m n}, m ≤ n → P n ⊆ P m := fun hmn => H.famParaPiece_anti hρ hmn
  obtain ⟨η, hη, hη01, hη0, hη1, hηi, hηε⟩ := exists_log_cutoff_finite hY hδ (show 0 < ε / 4 by linarith)
  obtain ⟨V, C, k₁, hC0, hVc, hV01, hV0, hV1, hVi, hVC⟩ := H.exists_cut_functions hcl hρ hc₀ hm N hD1 hD (isClosed_tsupport η)
    fun y hy => notMem_tsupport_iff_eventuallyEq.2 (hη0 y hy)
  -- a finite set of large weight
  classical
  obtain ⟨i, hi⟩ := exists_class_tsum_eq_top hm hdiv
  obtain ⟨J, hJ, hJS⟩ := exists_finset_sum_gt hD1 hi k₁ (4 * C / ε)
  have hS0 : 0 < ∑ k ∈ J, ((D k : ℕ) : ℝ)⁻¹ := (div_nonneg (by linarith) hε.le : 0 ≤ 4 * C / ε).trans_lt hJS
  have hsep' : ∀ z, η z ≠ 0 → ∀ k ∈ J, ∀ l ∈ J, k < l → fderiv ℝ (V k) z = 0 ∨ fderiv ℝ (V l) z = 0 := fun z hz k hk l hl hkl => by
    have hkl' : k + m ≤ l := by
      have h1 := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hkl.le).1 ((hJ k hk).2.2.trans (hJ l hl).2.2.symm))
      omega
    by_cases hzP : z ∈ P (N + l)
    · refine Or.inl ?_
      rw [(hV1 k (hJ k hk).1 (hJ k hk).2.1 z (hPa (by omega) hzP) (subset_tsupport _ hz)).fderiv_eq, fderiv_const_apply]
    · exact Or.inr (hV0 l z hzP).2
  refine ⟨meanFn J (fun k => ((D k : ℕ) : ℝ)) η V, contDiff_meanFn hη fun k _ => hVc k, fun z hz => ?_, fun z hz hzy => ?_, ?_⟩
  · have h1 : ∀ k ∈ J, ((D k : ℕ) : ℝ)⁻¹ * V k z = 0 := fun k _ => by
      rw [(hV0 k z fun h => hz (hPa (Nat.zero_le _) h)).1, mul_zero]
    unfold meanFn; rw [Finset.sum_eq_zero h1, mul_zero, mul_zero]
  · have h1 : ∀ k ∈ J, V k z = 1 := fun k hk => by
      have hcl : IsClosed {x | V k x = 1} := isClosed_eq (hVc k).continuous continuous_const
      have hU : IsOpen (⋂ y ∈ Y, {x : ℂ | δ < ‖x - y‖}) := hY.isOpen_biInter fun y _ => isOpen_lt continuous_const (by fun_prop)
      have h2 : z ∈ closure ((⋂ y ∈ Y, {x : ℂ | δ < ‖x - y‖}) ∩ P (N + k + m)) := hU.inter_closure ⟨mem_iInter₂.2 hzy, mem_iInter.1 hz _⟩
      refine closure_minimal (fun x hx => ?_) hcl h2
      refine (hV1 k (hJ k hk).1 (hJ k hk).2.1 x hx.2 (subset_tsupport _ ?_)).self_of_nhds
      show η x ≠ 0
      rw [hη1 x fun y hy => le_of_lt (mem_iInter₂.1 hx.1 y hy)]; exact one_ne_zero
    have h2 : ∑ k ∈ J, ((D k : ℕ) : ℝ)⁻¹ * V k z = ∑ k ∈ J, ((D k : ℕ) : ℝ)⁻¹ := Finset.sum_congr rfl fun k hk => by rw [h1 k hk, mul_one]
    unfold meanFn; rw [h2, hη1 z fun y hy => (hzy y hy).le, inv_mul_cancel₀ hS0.ne', one_mul]
  · refine (energy_mean (C := C) (fun k _ => by exact_mod_cast hD1 k) hη hη01 hηi hηε (fun k _ => hVc k)
      (fun k _ z => hV01 k z) (fun k _ => hVi k) (fun k _ => hVC k) (fun z hz k hk l hl hkl => ?_) hS0).trans ?_
    · rcases lt_or_gt_of_ne hkl with h | h
      · exact hsep' z hz k hk l hl h
      · exact (hsep' z hz l hl k hk h).symm
    · have h1 : 2 * C / ∑ k ∈ J, ((D k : ℕ) : ℝ)⁻¹ ≤ ε / 2 := by
        rw [div_le_iff₀ hS0]
        rw [div_lt_iff₀ hε] at hJS
        nlinarith
      linarith

/-- **The parameter pieces shrink to `c₀`.** -/
theorem iInter_closure_eq {Y : Set ℂ} (hclY : closure W ∩ MandelbrotSet ⊆ W ∪ Y) (hY : Y.Finite) (hcY : c₀ ∉ Y) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) (hcW : c₀ ∈ W)
    (hcn : ∀ n, (c₀, c₀) ∈ famDom Γ ρ n) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) {D : ℕ → ℕ} (hD1 : ∀ k, 1 ≤ D k)
    (hD : ∀ k w, {c ∈ famParaPiece Γ ρ W (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤ D k)
    (hdiv : ∑' k : ℕ, (open scoped Classical in if ¬ FamTouch Γ ρ m c₀ (critF (N + k) c₀) then ((D k : ℕ) : ℝ≥0∞)⁻¹ else 0) = ⊤) :
    ⋂ n, closure (famParaPiece Γ ρ W n c₀) = {c₀} := by
  set E := ⋂ n, closure (famParaPiece Γ ρ W n c₀) with hE
  have hanti : Antitone fun n => closure (famParaPiece Γ ρ W n c₀) := fun m n hmn => closure_mono (H.famParaPiece_anti hρ hmn)
  have hPc := H.isCompact_closure_famParaPiece (c₀ := c₀) hρ
  have hEp : IsPreconnected E := isPreconnected_iInter_antitone hanti hPc fun n => isPreconnected_connectedComponentIn.closure
  have hEc : IsCompact E := (hPc 0).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) (iInter_subset _ 0)
  have hcE : c₀ ∈ E := mem_iInter.2 fun n => subset_closure (mem_connectedComponentIn ⟨hcW, hcn n⟩)
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 hcE)
  by_contra hxc
  have hxc : x ≠ c₀ := hxc
  obtain ⟨d, hd0, hdb⟩ := Metric.isOpen_iff.1 hY.isClosed.isOpen_compl c₀ hcY
  set s := min (d / 4) (dist x c₀) with hs
  have hs0 : 0 < s := lt_min (by linarith) (dist_pos.2 hxc)
  have hcl : closure (ball c₀ s) = closedBall c₀ s := closure_ball c₀ hs0.ne'
  set E' := connectedComponentIn (E ∩ closure (ball c₀ s)) c₀ with hE'
  have hcE' : c₀ ∈ E ∩ closure (ball c₀ s) := ⟨hcE, subset_closure (mem_ball_self hs0)⟩
  obtain ⟨R, hR⟩ := (hPc 0).isBounded.exists_norm_le
  have hsub : E'.Subsingleton := by
    refine subsingleton_of_small_energy (r := max R 1) (lt_max_of_lt_right one_pos) isPreconnected_connectedComponentIn fun ε hε => ?_
    obtain ⟨u, hu, hu0, hu1, huε⟩ := H.exists_small_energy hclY hY hρ hc₀ hm N hD1 hD hdiv (show 0 < d / 2 by linarith) hε
    refine ⟨u, hu, fun z hz => hu0 z fun h => ?_, fun z hz => ?_, huε⟩
    · exact absurd ((hR z (subset_closure h)).trans (le_max_left R 1)) (not_le.2 hz)
    · have h1 := connectedComponentIn_subset _ _ hz
      refine hu1 z h1.1 fun y hy => ?_
      have h2 : ‖z - c₀‖ ≤ s := by rw [← dist_eq_norm]; exact mem_closedBall.1 (hcl ▸ h1.2)
      have h3 : d ≤ ‖z - c₀‖ + ‖z - y‖ := by
        refine (show d ≤ ‖c₀ - y‖ by
          by_contra hlt
          exact hdb (by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact not_le.1 hlt) hy).trans ?_
        rw [show c₀ - y = -(z - c₀) + (z - y) by ring]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      have h4 : s ≤ d / 4 := min_le_left _ _
      linarith
  have hball := subset_of_component_disjoint_frontier hEc hEp isOpen_ball hcE' (disjoint_left.2 fun z hz hzf => by
    rw [hsub hz (mem_connectedComponentIn hcE'), isOpen_ball.frontier_eq] at hzf
    exact hzf.2 (mem_ball_self hs0))
  exact absurd (mem_ball.1 (hball hx)) (not_lt.2 (min_le_right _ _))

end InnerFamily

end

end MLC.Quadratic

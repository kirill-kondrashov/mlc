import Mlc.Research.YoccozInner
import Mlc.Research.YoccozTools
import Mlc.Research.YoccozMean
import Mlc.Foundations.FDynEnergyPoint

/-!
# The functions `V_k` over the parameter pieces

* `AlphaPair.exists_limit_compact`: over a compact set `Y` of the wake the points `(x, f_x^k(x))`, `x ∈ 𝒫_{N+k+1}`, for the `k` with an inner piece, approach
  a compact subset of `𝒯_N` over `M`.
* `contDiff_cutV`: for a cut-off `φ` with a compact support in `𝒯_N` the function `V_k(x) = φ(x, f_x^k(x))` on `𝒫_{N+k}`, `0` off it, is `C¹` on the plane.
* `lintegral_cutV_le`: its energy is at most `C D_k`, with `C` independent of `k`.

This is the second half of section 5 of `docs/plans/yoccoz_theorem_proof.md`, step Y4 of `docs/plans/yoccoz_theorem.md`.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

variable {c c₀ y : ℂ} {a b ρ : ℝ} {p : ℕ}

namespace AlphaPair

variable (H : AlphaPair a b p y)
include H

lemma paraDom_anti (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) (hρ : 0 < ρ) {m n : ℕ} (hmn : m ≤ n) :
    paraDom a p ρ (wake a b y) n ⊆ paraDom a p ρ (wake a b y) m := by
  induction n, hmn using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih =>
    rintro x ⟨hxW, hx⟩
    obtain ⟨E, α, h⟩ := hstar x hxW
    exact ih ⟨hxW, h.mem_of_succ H.pair.hp hρ hx⟩

lemma paraPiece_anti (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) (hρ : 0 < ρ) {m n : ℕ} (hmn : m ≤ n) :
    paraPiece a p ρ (wake a b y) n c₀ ⊆ paraPiece a p ρ (wake a b y) m c₀ := connectedComponentIn_mono _ (H.paraDom_anti hstar hρ hmn)

omit H in
lemma greenM_lt_of_mem (hx : c ∈ paraPiece a p ρ (wake a b y) n c₀) : greenM c < ρ / 2 ^ n := by
  have h1 : green_function c ((fc c)^[n] c) < ρ := (connectedComponentIn_subset _ _ hx).2.1
  rw [PuzzleBase.green_iterate] at h1
  rw [lt_div_iff₀ (by positivity), mul_comm]; exact h1

/-- **The limits of the critical values of the inner pieces are in `𝒯_N`.** -/
theorem exists_limit_compact (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) (N : ℕ) {Y : Set ℂ}
    (hY : IsCompact Y) (hYW : Y ⊆ wake a b y) : ∃ A : Set (ℂ × ℂ), IsCompact A ∧
      (∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q.1 ∈ wake a b y ∧ q ∈ jointDom a p ρ N) ∧
      ∀ O, IsOpen O → A ⊆ O → ∃ k₀, ∀ k ≥ k₀, ¬ Touch a p ρ c₀ (critF (N + k) c₀) → ∀ x ∈ paraPiece a p ρ (wake a b y) (N + k + 1) c₀, x ∈ Y →
        (x, critF k x) ∈ O := by
  have hp := H.pair.hp
  set S : ℕ → Set (ℂ × ℂ) := fun m => {q | ∃ k ≥ m, ¬ Touch a p ρ c₀ (critF (N + k) c₀) ∧ ∃ x ∈ paraPiece a p ρ (wake a b y) (N + k + 1) c₀, x ∈ Y ∧
    q = (x, critF k x)} with hS
  obtain ⟨B, hB⟩ := hY.isBounded.exists_norm_le
  have hbd : ∀ m, S m ⊆ Y ×ˢ closedBall (0 : ℂ) (max (48 * (1 + B)) (Real.exp ρ + 1)) := by
    rintro m _ ⟨k, -, -, x, hx, hxY, rfl⟩
    refine ⟨hxY, ?_⟩
    have h1 : (x, critF k x) ∈ jointDom a p ρ N :=
      critF_mem_jointDom.2 (connectedComponentIn_subset _ _ (H.paraPiece_anti hstar hρ (Nat.le_succ _) hx)).2
    have h2 : green_function x ((fc x)^[N] (critF k x)) < ρ := h1.1
    rw [PuzzleBase.green_iterate] at h2
    have h3 : green_function x (critF k x) ≤ ρ :=
      (le_mul_of_one_le_left (green_function_nonneg _ _) (one_le_pow₀ (by norm_num))).trans h2.le
    rw [mem_closedBall, dist_zero_right]
    refine (norm_le_of_green_le x h3).trans (max_le_max ?_ le_rfl)
    linarith [hB x hxY]
  have hbc : IsCompact (Y ×ˢ closedBall (0 : ℂ) (max (48 * (1 + B)) (Real.exp ρ + 1))) := hY.prod (isCompact_closedBall _ _)
  have hSc : ∀ m, IsCompact (closure (S m)) := fun m => hbc.of_isClosed_subset isClosed_closure (closure_minimal (hbd m) hbc.isClosed)
  have hanti : Antitone fun m => closure (S m) := fun m n hmn => closure_mono fun q ⟨k, hk, hq⟩ => ⟨k, hmn.trans hk, hq⟩
  refine ⟨⋂ m, closure (S m), (hSc 0).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) (iInter_subset _ 0), ?_, fun O hO hAO => ?_⟩
  · rintro ⟨x, z⟩ hq
    have hq' : ∀ m, ∀ U ∈ 𝓝 (x, z), ∃ k ≥ m, ¬ Touch a p ρ c₀ (critF (N + k) c₀) ∧ ∃ x' ∈ paraPiece a p ρ (wake a b y) (N + k + 1) c₀, (x', critF k x') ∈ U := by
      intro m U hU
      obtain ⟨_, h1, k, hk, hT, x', hx', -, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hq m) U hU
      exact ⟨k, hk, hT, x', hx', h1⟩
    have hxY : x ∈ Y := (closure_minimal (hbd 0) hbc.isClosed (mem_iInter.1 hq 0)).1
    have hxM : x ∈ MandelbrotSet := by
      rw [← greenM_eq_zero_iff]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (green_function_nonneg x x)
      rw [zero_add]
      by_contra hcon
      push Not at hcon
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (ρ / ε) (one_lt_two (α := ℝ))
      obtain ⟨k, hk, -, x', hx', h1⟩ := hq' m _ (((continuous_greenM.comp continuous_fst).tendsto (x, z)).eventually (lt_mem_nhds hcon))
      have h1 : ε < greenM x' := h1
      have h2 := greenM_lt_of_mem hx'
      have h3 : ρ / 2 ^ (N + k + 1) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hm
        have : (2 : ℝ) ^ m ≤ 2 ^ (N + k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      linarith
    have hxW := hYW hxY
    refine ⟨hxM, hxW, ?_⟩
    obtain ⟨E, α, h⟩ := hstar x hxW
    set u := (fc x)^[N] z with hu
    have hc := continuous_iterate_joint N
    have hmap : Tendsto (fun q : ℂ × ℂ => (q.1, (fc q.1)^[N] q.2)) (𝓝 (x, z)) (𝓝 (x, u)) := (continuous_fst.prodMk hc).tendsto (x, z)
    -- the image points are in `𝒯_1`
    have hD1 : ∀ k x', x' ∈ paraPiece a p ρ (wake a b y) (N + k + 1) c₀ → (x', (fc x')^[N] (critF k x')) ∈ jointDom a p ρ 1 ∧
        (fc x')^[N] (critF k x') = critF (N + k) x' := fun k x' hx' => by
      have e : (fc x')^[N] (critF k x') = critF (N + k) x' := by unfold critF; rw [← Function.iterate_add_apply]
      refine ⟨?_, e⟩
      rw [e]; exact critF_mem_jointDom.2 (by rw [add_comm]; exact (connectedComponentIn_subset _ _ hx').2)
    have hGu : green_function x u ≤ ρ / 2 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨k, -, -, x', hx', h1⟩ := hq' 0 _ (hmap.eventually ((continuous_green_joint.tendsto (x, u)).eventually (lt_mem_nhds hcon)))
      have h1 : ρ / 2 < green_function x' ((fc x')^[N] (critF k x')) := h1
      obtain ⟨E', α', h'⟩ := hstar x' (connectedComponentIn_subset _ _ hx').1
      linarith [((h'.mem_domain_one_iff hp).1 (hD1 k x' hx').1).1]
    refine ⟨by show green_function x u < ρ; linarith, fun hΓ => ?_⟩
    obtain ⟨k, -, hT, x', hx', h1⟩ := hq' 0 _ (hmap.eventually (h.eventually_touch hp hρ hxM hΓ hGu))
    have h2 : Touch a p ρ x' ((fc x')^[N] (critF k x')) := h1 (hD1 k x' hx').1
    rw [(hD1 k x' hx').2] at h2
    exact H.not_touch_of_inner hstar hρ hc₀ hT hx' h2
  · obtain ⟨m, hm⟩ := exists_subset_nhds_of_isCompact hanti.directed_ge hSc (U := O) (hO.mem_nhdsSet.2 hAO)
    exact ⟨m, fun k hk hT x hx hxY => hm (subset_closure ⟨k, hk, hT, x, hx, hxY, rfl⟩)⟩

end AlphaPair

/-! ## The functions -/

/-- `V_k(x) = φ(x, f_x^k(x))` on the open set `P`, and `0` off it. -/
def cutV (φ : ℂ × ℂ → ℝ) (P : Set ℂ) (k : ℕ) (x : ℂ) : ℝ := open scoped Classical in if x ∈ P then φ (x, critF k x) else 0

section cut

variable {φ : ℂ × ℂ → ℝ} {P : Set ℂ} {k : ℕ}

lemma cutV_of_mem {x : ℂ} (hx : x ∈ P) : cutV φ P k x = φ (x, critF k x) := by unfold cutV; rw [ite_eq_left hx]

lemma cutV_of_not_mem {x : ℂ} (hx : x ∉ P) : cutV φ P k x = 0 := by unfold cutV; rw [ite_eq_right hx]

lemma cutV_mem_Icc (hφ : ∀ q, φ q ∈ Icc (0 : ℝ) 1) (x : ℂ) : 0 ≤ cutV φ P k x ∧ cutV φ P k x ≤ 1 := by
  by_cases hx : x ∈ P
  · rw [cutV_of_mem hx]; exact hφ _
  · rw [cutV_of_not_mem hx]; exact ⟨le_rfl, zero_le_one⟩

lemma continuous_graph (k : ℕ) : Continuous fun x : ℂ => (x, critF k x) := continuous_id.prodMk (differentiable_critF k).continuous

lemma contDiff_graph (k : ℕ) : ContDiff ℝ 1 fun x : ℂ => (x, critF k x) :=
  contDiff_id.prodMk ((differentiable_critF k).contDiff.restrict_scalars ℝ)

lemma cutV_eventually_of_mem (hP : IsOpen P) {x : ℂ} (hx : x ∈ P) : cutV φ P k =ᶠ[𝓝 x] fun x => φ (x, critF k x) := by
  filter_upwards [hP.mem_nhds hx] with z hz using cutV_of_mem hz

/-- Off `P` the function is `0` near every point, if the support of `φ` does not reach the frontier. -/
lemma cutV_eventually_zero (hbd : ∀ x ∈ closure P, (x, critF k x) ∈ tsupport φ → x ∈ P) {x : ℂ} (hx : x ∉ P ∨ (x, critF k x) ∉ tsupport φ) :
    cutV φ P k =ᶠ[𝓝 x] fun _ => 0 := by
  have h1 : x ∉ closure P ∨ (x, critF k x) ∉ tsupport φ := by
    by_contra h
    push Not at h
    exact hx.elim (fun h' => h' (hbd x h.1 h.2)) fun h' => h' h.2
  rcases h1 with h1 | h1
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with z hz using cutV_of_not_mem fun h => hz (subset_closure h)
  · filter_upwards [(continuous_graph k).continuousAt.eventually ((isClosed_tsupport φ).isOpen_compl.mem_nhds h1)] with z hz
    by_cases hzP : z ∈ P
    · rw [cutV_of_mem hzP]; exact image_eq_zero_of_notMem_tsupport hz
    · exact cutV_of_not_mem hzP

lemma contDiff_cutV (hP : IsOpen P) (hφ : ContDiff ℝ 1 φ) (hbd : ∀ x ∈ closure P, (x, critF k x) ∈ tsupport φ → x ∈ P) : ContDiff ℝ 1 (cutV φ P k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ P
  · exact ((hφ.comp (contDiff_graph k)).contDiffAt).congr_of_eventuallyEq (cutV_eventually_of_mem hP hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (cutV_eventually_zero hbd (Or.inl hx))

/-- The gradient is `0` where the graph is off the support. -/
lemma fderiv_cutV_eq_zero (hbd : ∀ x ∈ closure P, (x, critF k x) ∈ tsupport φ → x ∈ P) {x : ℂ} (hx : x ∉ P ∨ (x, critF k x) ∉ tsupport φ) :
    fderiv ℝ (cutV φ P k) x = 0 := by rw [(cutV_eventually_zero hbd hx).fderiv_eq, fderiv_const_apply]

lemma norm_fderiv_cutV_le (hP : IsOpen P) (hφ : ContDiff ℝ 1 φ) {K : ℝ} (hK : ∀ q, ‖fderiv ℝ φ q‖ ≤ K)
    (hbd : ∀ x ∈ closure P, (x, critF k x) ∈ tsupport φ → x ∈ P) (x : ℂ) : ‖fderiv ℝ (cutV φ P k) x‖ ≤ K * (1 + ‖deriv (critF k) x‖) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  by_cases hx : x ∈ P
  · have h1 : HasFDerivAt (critF k) ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (critF k) x)).restrictScalars ℝ) x :=
      ((differentiable_critF k x).hasDerivAt.hasFDerivAt).restrictScalars ℝ
    have h2 := ((hφ.differentiable one_ne_zero (x, critF k x)).hasFDerivAt).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk h1)
    rw [(cutV_eventually_of_mem hP hx).fderiv_eq, show fderiv ℝ (fun x => φ (x, critF k x)) x = _ from h2.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hK _) ?_ (norm_nonneg _) hK0)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    show ‖((v : ℂ), v • deriv (critF k) x)‖ ≤ _
    rw [Prod.norm_def, norm_smul]
    refine max_le ?_ ?_
    · show ‖v‖ ≤ _; nlinarith [norm_nonneg v, norm_nonneg (deriv (critF k) x)]
    · show ‖v‖ * ‖deriv (critF k) x‖ ≤ _; nlinarith [norm_nonneg v, norm_nonneg (deriv (critF k) x)]
  · rw [fderiv_cutV_eq_zero hbd (Or.inl hx), norm_zero]; positivity

/-- **The energy of `V_k`.** -/
theorem lintegral_cutV_le (hP : IsOpen P) (hφ : ContDiff ℝ 1 φ) {K : ℝ} (hK : ∀ q, ‖fderiv ℝ φ q‖ ≤ K)
    (hbd : ∀ x ∈ closure P, (x, critF k x) ∈ tsupport φ → x ∈ P) {O : Set (ℂ × ℂ)} (hO : IsOpen O) (hφO : tsupport φ ⊆ O) {T : Set ℂ} (hPT : P ⊆ T)
    {C : ℝ≥0∞} {D : ℕ} (hD : 1 ≤ D) (hC : ∫⁻ x in {x | x ∈ P ∧ (x, critF k x) ∈ O}, ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2) ≤ C * D) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (cutV φ P k) x‖ ^ 2) ≤ ENNReal.ofReal (2 * K ^ 2) * (volume T + C) * D := by
  set U : Set ℂ := {x | x ∈ P ∧ (x, critF k x) ∈ O} with hU
  have hUo : IsOpen U := hP.inter (hO.preimage (continuous_graph k))
  have hD' : (1 : ℝ≥0∞) ≤ D := by exact_mod_cast hD
  have hUT : U ⊆ T := fun x hx => hPT hx.1
  have h1 : ∀ x, ENNReal.ofReal (‖fderiv ℝ (cutV φ P k) x‖ ^ 2) ≤
      U.indicator (fun x => ENNReal.ofReal (2 * K ^ 2) * (1 + ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2))) x := fun x => by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_cutV_le hP hφ hK hbd x) 2
      nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (1 - ‖deriv (critF k) x‖))]
    · rw [indicator_of_notMem hx, fderiv_cutV_eq_zero hbd (by
        by_cases hxP : x ∈ P
        · exact Or.inr fun h => hx ⟨hxP, hφO h⟩
        · exact Or.inl hxP)]
      simp
  calc ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (cutV φ P k) x‖ ^ 2) ≤ ∫⁻ x in U, ENNReal.ofReal (2 * K ^ 2) * (1 + ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2)) := by
        rw [← lintegral_indicator hUo.measurableSet]; exact lintegral_mono h1
    _ = ENNReal.ofReal (2 * K ^ 2) * (volume U + ∫⁻ x in U, ENNReal.ofReal (‖deriv (critF k) x‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, setLIntegral_one]
    _ ≤ ENNReal.ofReal (2 * K ^ 2) * (volume T * D + C * D) := by
        gcongr
        exact (measure_mono hUT).trans (le_mul_of_one_le_right' hD')
    _ = _ := by ring

end cut

end

end MLC.Quadratic

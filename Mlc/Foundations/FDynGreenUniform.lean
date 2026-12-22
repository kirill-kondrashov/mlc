import Mlc.Foundations.FDynGreenJoint
import Mlc.Foundations.FDynGreenLevel
import Mlc.Foundations.FDynLogLiftOutside
import Mlc.Foundations.FDynPhiMOutside

/-!
# A uniform bound for the potentials, and joint continuity of `G` everywhere

`potential_seq c z n = 2⁻ⁿ log max 1 ‖f_cⁿ z‖` converges to `G_c(z)` at the rate
`|potential_seq c z n - G_c(z)| ≤ C(c) / 2ⁿ`, with `C(c)` depending only on `‖c‖` and *not* on `z`
(one step changes the potential by at most `C(c)/2^{k+1}`: for `‖w‖ ≤ R` both logarithms are
bounded by `log (R² + ‖c‖)`; for `‖w‖ > R`, `‖f w‖ / ‖w‖²` lies in `[1/2, 2]`).

Consequently `(c, z) ↦ G_c(z)` is jointly continuous on all of `ℂ × ℂ`, in particular at points
of the filled Julia set, and `c ↦ G_c(c)` is continuous, vanishing exactly on `M`.
-/

open Complex Filter Topology Set

namespace MLC.Quadratic

noncomputable section

/-- The step constant. -/
def potC (c : ℂ) : ℝ := 2 * Real.log (R c) + Real.log (R c ^ 2 + ‖c‖) + 1

lemma potC_nonneg (c : ℂ) : 0 ≤ potC c := by
  have h2 := R_ge_two c
  have h1 : 0 ≤ Real.log (R c) := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ Real.log (R c ^ 2 + ‖c‖) :=
    Real.log_nonneg (by nlinarith [norm_nonneg c])
  unfold potC; linarith

/-- One step of the potential changes by at most `potC c`. -/
lemma potential_step_le (c w : ℂ) :
    |Real.log (max 1 ‖fc c w‖) - 2 * Real.log (max 1 ‖w‖)| ≤ potC c := by
  have h2 := R_ge_two c
  have hRc : 1 + ‖c‖ ≤ R c := le_max_right _ _
  have hnc := norm_nonneg c
  have hfw : ‖fc c w‖ ≤ ‖w‖ ^ 2 + ‖c‖ := norm_fc_le_norm_sq_add_norm_c c w
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  by_cases ha : ‖w‖ ≤ R c
  · -- both logarithms are bounded
    have hv0 : 0 ≤ Real.log (max 1 ‖w‖) := Real.log_nonneg (le_max_left _ _)
    have hv1 : Real.log (max 1 ‖w‖) ≤ Real.log (R c) :=
      Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (by linarith) ha)
    have hu0 : 0 ≤ Real.log (max 1 ‖fc c w‖) := Real.log_nonneg (le_max_left _ _)
    have hu1 : Real.log (max 1 ‖fc c w‖) ≤ Real.log (R c ^ 2 + ‖c‖) := by
      refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (by nlinarith) ?_)
      have : ‖w‖ ^ 2 ≤ R c ^ 2 := by gcongr
      linarith
    have hl0 : 0 ≤ Real.log (R c) := Real.log_nonneg (by linarith)
    have hl1 : 0 ≤ Real.log (R c ^ 2 + ‖c‖) := Real.log_nonneg (by nlinarith)
    unfold potC
    rw [abs_le]
    constructor <;> linarith
  · push Not at ha
    have hw1 : 1 ≤ ‖w‖ := by linarith
    have hw2 : 2 * ‖c‖ ≤ ‖w‖ ^ 2 := by nlinarith
    have hlow : ‖w‖ ^ 2 / 2 ≤ ‖fc c w‖ := by
      have h1 : ‖w‖ ^ 2 - ‖c‖ ≤ ‖fc c w‖ := by
        have h := norm_sub_norm_le (w ^ 2) (-c)
        rw [sub_neg_eq_add, norm_neg, norm_pow] at h
        simpa [fc] using h
      linarith
    have hhigh : ‖fc c w‖ ≤ 2 * ‖w‖ ^ 2 := by linarith
    have hfw1 : 1 ≤ ‖fc c w‖ := by nlinarith
    rw [max_eq_right hw1, max_eq_right hfw1]
    have hw0 : 0 < ‖w‖ := by linarith
    have hl1 : Real.log (‖w‖ ^ 2 / 2) ≤ Real.log ‖fc c w‖ :=
      Real.log_le_log (by positivity) hlow
    have hl2 : Real.log ‖fc c w‖ ≤ Real.log (2 * ‖w‖ ^ 2) :=
      Real.log_le_log (by linarith) hhigh
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hl1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl2
    have hp := potC_nonneg c
    have hl3 : 0 ≤ Real.log (R c) := Real.log_nonneg (by linarith)
    have hl4 : 0 ≤ Real.log (R c ^ 2 + ‖c‖) := Real.log_nonneg (by nlinarith)
    unfold potC at hp ⊢
    push_cast at hl1 hl2
    rw [abs_le]
    constructor <;> linarith

/-- **Uniform rate of convergence of the potentials.** -/
theorem dist_potential_seq_green_le (c z : ℂ) (n : ℕ) :
    dist (potential_seq c z n) (green_function c z) ≤ potC c * (1 / 2) ^ n := by
  have h_diff : ∀ j, dist (potential_seq c z (n + j)) (potential_seq c z (n + j + 1)) ≤
      potC c * (1 / 2) ^ (n + j + 1) := by
    intro j
    set k := n + j with hk
    have h := potential_step_le c (orbit c z k)
    have e : potential_seq c z (k + 1) - potential_seq c z k =
        (1 / 2) ^ (k + 1) * (Real.log (max 1 ‖fc c (orbit c z k)‖) -
          2 * Real.log (max 1 ‖orbit c z k‖)) := by
      unfold potential_seq
      rw [orbit_succ]
      have : (1 : ℝ) / 2 ^ (k + 1) = (1 / 2) ^ (k + 1) := by rw [one_div_pow]
      have h2 : (1 : ℝ) / 2 ^ k = 2 * (1 / 2) ^ (k + 1) := by
        rw [one_div_pow, pow_succ]; field_simp
      rw [this, h2]; ring
    rw [Real.dist_eq, abs_sub_comm, e, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (1 / 2 : ℝ) ^ (k + 1) * potC c := by gcongr
      _ = _ := by ring
  have h_conv : Tendsto (fun m => potential_seq c z (n + m)) atTop (𝓝 (green_function c z)) := by
    have h := green_function_eq_lim c z
    have h_shift : (fun m => potential_seq c z (n + m)) = (potential_seq c z) ∘ (fun m => m + n) := by
      ext m; congr 1; rw [add_comm]
    rw [h_shift]
    exact h.comp (tendsto_add_atTop_nat n)
  set d : ℕ → ℝ := fun j => potC c * (1 / 2) ^ (n + j + 1) with hd
  have hsum : Summable d := by
    have : ∀ j, d j = (potC c * (1 / 2) ^ (n + 1)) * (1 / 2) ^ j := by
      intro j; simp only [hd]; rw [add_assoc, add_comm n, pow_add, pow_add]; ring
    refine Summable.congr ?_ (fun j => (this j).symm)
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hval : ∑' j, d j = potC c * (1 / 2) ^ n := by
    have : ∀ j, d j = (potC c * (1 / 2) ^ (n + 1)) * (1 / 2) ^ j := by
      intro j; simp only [hd]; rw [add_assoc, add_comm n, pow_add, pow_add]; ring
    rw [tsum_congr this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    rw [pow_succ]; ring
  have := dist_le_tsum_of_dist_le_of_tendsto₀ d h_diff hsum h_conv
  rw [hval] at this
  simpa using this

lemma potC_le {c : ℂ} {ρ : ℝ} (hc : ‖c‖ < ρ) :
    potC c ≤ 2 * Real.log (max 2 (1 + ρ)) + Real.log (max 2 (1 + ρ) ^ 2 + ρ) + 1 := by
  have h2 := R_ge_two c
  have hR : R c ≤ max 2 (1 + ρ) := max_le_max le_rfl (by linarith)
  have hRpos : 0 < R c := by linarith
  unfold potC
  have h1 : Real.log (R c) ≤ Real.log (max 2 (1 + ρ)) := Real.log_le_log hRpos hR
  have h3 : Real.log (R c ^ 2 + ‖c‖) ≤ Real.log (max 2 (1 + ρ) ^ 2 + ρ) := by
    refine Real.log_le_log (by positivity) ?_
    have : R c ^ 2 ≤ max 2 (1 + ρ) ^ 2 := by gcongr
    linarith
  linarith

/-- **`(c, z) ↦ G_c(z)` is jointly continuous on all of `ℂ × ℂ`.** -/
theorem continuous_green_joint : Continuous (fun p : ℂ × ℂ => green_function p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  set ρ : ℝ := ‖p₀.1‖ + 1 with hρ
  set N : Set (ℂ × ℂ) := {p | ‖p.1‖ < ρ} with hN
  have hNo : IsOpen N := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have hmem : p₀ ∈ N := by simp [hN, hρ]
  set C₁ : ℝ := 2 * Real.log (max 2 (1 + ρ)) + Real.log (max 2 (1 + ρ) ^ 2 + ρ) + 1 with hC₁
  have hunif : TendstoUniformlyOn (fun k (p : ℂ × ℂ) => potential_seq p.1 p.2 k)
      (fun p => green_function p.1 p.2) atTop N := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hC1pos : 0 < C₁ + 1 := by
      have := potC_nonneg p₀.1
      have := potC_le (c := p₀.1) (ρ := ρ) (by simp [hρ])
      linarith
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hC1pos) (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [eventually_ge_atTop m] with k hk p hp
    have hd := dist_potential_seq_green_le p.1 p.2 k
    rw [dist_comm]
    refine lt_of_le_of_lt hd ?_
    have hpC : potC p.1 ≤ C₁ := potC_le hp
    have hpk : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    calc potC p.1 * (1 / 2) ^ k ≤ C₁ * (1 / 2) ^ m := by
          gcongr
          · exact potC_nonneg _ |>.trans hpC
      _ < (C₁ + 1) * (ε / (C₁ + 1)) := by
          have h0 : 0 ≤ C₁ := (potC_nonneg p.1).trans hpC
          calc C₁ * (1 / 2) ^ m ≤ (C₁ + 1) * (1 / 2) ^ m := by gcongr; linarith
            _ < (C₁ + 1) * (ε / (C₁ + 1)) := mul_lt_mul_of_pos_left hm hC1pos
      _ = ε := by field_simp
  have hcont : ContinuousOn (fun p : ℂ × ℂ => green_function p.1 p.2) N :=
    hunif.continuousOn (Eventually.of_forall fun k =>
      (continuous_potential_seq_joint k).continuousOn).frequently
  exact hcont.continuousAt (hNo.mem_nhds hmem)

/-- The Green function of the critical value, `g(c) = G_c(c)`. -/
def greenM (c : ℂ) : ℝ := green_function c c

lemma continuous_greenM : Continuous greenM := by
  have h : Continuous (fun c : ℂ => (c, c)) := continuous_id.prodMk continuous_id
  have h2 : Continuous (fun c : ℂ => green_function c c) :=
    Continuous.comp (g := fun p : ℂ × ℂ => green_function p.1 p.2) (f := fun c : ℂ => (c, c))
      continuous_green_joint h
  unfold greenM
  exact h2

lemma greenM_eq_two_mul (c : ℂ) : greenM c = 2 * green_function c 0 := by
  have h := green_function_functional_eq c 0
  have h0 : fc c 0 = c := by simp [fc]
  rw [h0] at h
  exact h

lemma greenM_eq_zero_iff {c : ℂ} : greenM c = 0 ↔ c ∈ MandelbrotSet := by
  rw [greenM_eq_two_mul]
  constructor
  · intro h
    have : green_function c 0 = 0 := by linarith
    exact (green_function_eq_zero_iff_mem_K c 0).mp this
  · intro h
    have : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).mpr h
    rw [this]; ring

lemma greenM_pos {c : ℂ} (hc : c ∉ MandelbrotSet) : 0 < greenM c := by
  have h0 := green_function_nonneg c 0
  rw [greenM_eq_two_mul]
  have := green_zero_pos hc
  linarith

/-- `G_c(w) ≥ log (‖w‖ − 3‖c‖/‖w‖)` for `‖w‖ > R c`. -/
lemma green_ge_log_of_norm {c w : ℂ} (hw : R c < ‖w‖) :
    Real.log (‖w‖ - 3 * ‖c‖ / ‖w‖) ≤ green_function c w := by
  have hwd : w ∈ bottcherDom c := hw
  have hR2 := R_ge_two c
  have hRc : 1 + ‖c‖ ≤ R c := le_max_right _ _
  have hwpos : 0 < ‖w‖ := by linarith
  have h2 := norm_bottcher_sub_le hwd
  have hlow : ‖w‖ - 3 * ‖c‖ / ‖w‖ ≤ ‖bottcher c w‖ := by
    have h4 : ‖w‖ ≤ ‖bottcher c w‖ + ‖bottcher c w - w‖ := by
      calc ‖w‖ = ‖bottcher c w - (bottcher c w - w)‖ := by ring_nf
        _ ≤ ‖bottcher c w‖ + ‖bottcher c w - w‖ := norm_sub_le _ _
    linarith
  have hpos : 0 < ‖w‖ - 3 * ‖c‖ / ‖w‖ := by
    rw [sub_pos, div_lt_iff₀ hwpos]
    nlinarith [norm_nonneg c]
  rw [← log_norm_bottcher hwd]
  exact Real.log_le_log hpos hlow

/-- `‖c‖² / 2 ≤ exp (2 G_c(c))` for `‖c‖ > 50`. -/
lemma sq_norm_div_two_le_exp_greenM {c : ℂ} (hc : 50 < ‖c‖) :
    ‖c‖ ^ 2 / 2 ≤ Real.exp (2 * greenM c) := by
  have hcR : R c ≤ 1 + ‖c‖ := max_le (by linarith) le_rfl
  have hnorm : ‖c‖ ^ 2 - ‖c‖ ≤ ‖fc c c‖ := by
    have h := norm_sub_norm_le (c ^ 2) (-c)
    rw [sub_neg_eq_add, norm_neg, norm_pow] at h
    simpa [fc] using h
  have hRfc : R c < ‖fc c c‖ := by nlinarith
  have hG4 : green_function c (fc c c) = 2 * greenM c := by
    have h2 : fc c c = orbit c 0 2 := by simp [orbit_succ, fc]
    rw [h2, green_function_iterate, greenM_eq_two_mul]; norm_num; ring
  have hlow := green_ge_log_of_norm hRfc
  rw [hG4] at hlow
  have hR2 := R_ge_two c
  have hwpos : 0 < ‖fc c c‖ := by linarith
  have h3 : 3 * ‖c‖ / ‖fc c c‖ ≤ 1 := by
    rw [div_le_one hwpos]; nlinarith
  have hpos : 0 < ‖c‖ ^ 2 / 2 := by positivity
  calc ‖c‖ ^ 2 / 2 ≤ ‖fc c c‖ - 3 * ‖c‖ / ‖fc c c‖ := by nlinarith
    _ = Real.exp (Real.log (‖fc c c‖ - 3 * ‖c‖ / ‖fc c c‖)) := by
        rw [Real.exp_log]; nlinarith
    _ ≤ Real.exp (2 * greenM c) := Real.exp_le_exp.mpr hlow

lemma norm_le_of_greenM_le {c : ℂ} {B : ℝ} (h : greenM c ≤ B) : ‖c‖ ≤ max 50 (2 * Real.exp B) := by
  by_cases hc : ‖c‖ ≤ 50
  · exact le_trans hc (le_max_left _ _)
  · push Not at hc
    refine le_trans ?_ (le_max_right _ _)
    have h1 := sq_norm_div_two_le_exp_greenM hc
    have h2 : Real.exp (2 * greenM c) ≤ Real.exp (2 * B) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (2 * B) = Real.exp B ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hpos : 0 < Real.exp B := Real.exp_pos B
    have : ‖c‖ ^ 2 ≤ (2 * Real.exp B) ^ 2 := by nlinarith
    exact le_of_sq_le_sq this (by positivity) |> fun x => x
  
/-- **The sets `{a ≤ g ≤ b}` are compact** (`g = G_c(c)`): the properness of `Φ_M`. -/
theorem isCompact_greenM_band (a b : ℝ) : IsCompact {c : ℂ | a ≤ greenM c ∧ greenM c ≤ b} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_greenM).inter
      (isClosed_le continuous_greenM continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := max 50 (2 * Real.exp b))).subset
      fun c hc => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_greenM_le hc.2

end

end MLC.Quadratic

import MlcUnconditional.MarkChange

/-!
# Frames for near parameters

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on markings near a parameter. No code of Kurik, no result of Jaswal.

* `branch F j y z`: the inverse branch of the `j`-th iterate of `z² + y` that is near the branch `F.g j` of the parameter `y₀`.
* `tendsto_branch`: the branches converge uniformly for `y → y₀`.
* **`exists_near_frames`**: for near parameters the same disc `V` is the disc `D 0` of a frame with these branches.
-/

open Set Filter Topology Metric Complex

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

/-- The principal square root. -/
def rt (w : ℂ) : ℂ := w ^ (1 / 2 : ℂ)

lemma rt_sq (w : ℂ) : rt w ^ 2 = w := by
  rw [rt, ← Complex.cpow_nat_mul]; norm_num

lemma rt_one : rt 1 = 1 := by rw [rt, Complex.one_cpow]

lemma rt_cont {w : ℂ} (hw : w ∈ slitPlane) : ContinuousAt rt w := continuousAt_id.cpow continuousAt_const hw

variable {y₀ : ℂ} {p : ℕ}

/-- **The inverse branches for a near parameter.** -/
def branch (F : LevelFrame y₀ p) : ℕ → ℂ → ℂ → ℂ
  | 0, _, z => z
  | j + 1, y, z => F.g (j + 1) z * rt ((branch F j y z - y) / F.g (j + 1) z ^ 2)

variable (F : LevelFrame y₀ p) {V : Set ℂ}

lemma g_ne_zero {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : z ∈ F.D 0) : F.g (j + 1) z ≠ 0 := fun h => F.notMem_E hj (F.g_map _ hj hz) (h ▸ F.zero_mem_E)

lemma g_sq {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : z ∈ F.D 0) : F.g (j + 1) z ^ 2 = F.g j z - y₀ := by
  have h := F.fc_g hj hz
  rw [fc_eq] at h; rw [← h]; ring

lemma fc_branch {j : ℕ} (hj : j + 1 < p) {y z : ℂ} (hz : z ∈ F.D 0) : fc y (branch F (j + 1) y z) = branch F j y z := by
  show (F.g (j + 1) z * rt ((branch F j y z - y) / F.g (j + 1) z ^ 2)) ^ 2 + y = _
  rw [mul_pow, rt_sq, mul_div_cancel₀ _ (pow_ne_zero 2 (g_ne_zero F hj hz))]; ring

lemma iter_branch {j : ℕ} (hj : j < p) {y z : ℂ} (hz : z ∈ F.D 0) : (fc y)^[j] (branch F j y z) = z := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, fc_branch F hj hz, ih (by omega)]

/-- **The branches converge uniformly.** -/
theorem tendsto_branch (hVc : IsCompact (closure V)) (hVF : closure V ⊆ F.D 0) {j : ℕ} (hj : j < p) : TendstoUniformlyOn (fun y z => branch F j y z) (F.g j) (𝓝 y₀) (closure V) := by
  induction j with
  | zero =>
    refine Metric.tendstoUniformlyOn_iff.2 fun e he => .of_forall fun y z hz => ?_
    show dist (F.g 0 z) z < e
    rw [F.g_zero (hVF hz), dist_self]; exact he
  | succ j ih =>
    have ih' := ih (by omega)
    have gc : ContinuousOn (F.g (j + 1)) (closure V) := (F.g_cont _ hj).mono hVF
    obtain ⟨M, hM⟩ := hVc.exists_bound_of_continuousOn gc
    obtain ⟨m, hm, hmV⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ closure V, m ≤ ‖F.g (j + 1) z‖ := by
      rcases (closure V).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun z hz => absurd hz (by rw [h]; exact notMem_empty z)⟩
      · obtain ⟨z₀, hz₀, hmin⟩ := hVc.exists_isMinOn h gc.norm
        exact ⟨_, norm_pos_iff.2 (g_ne_zero F hj (hVF hz₀)), fun z hz => hmin hz⟩
    refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    have hM1 : 0 < |M| + 1 := by positivity
    obtain ⟨d, hd, hdr⟩ := Metric.continuousAt_iff.1 (rt_cont (w := 1) one_mem_slitPlane) (e / (|M| + 1)) (by positivity)
    have hd2 : 0 < d * m ^ 2 / 2 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 ih' _ hd2, Metric.ball_mem_nhds y₀ hd2] with y h1 h2 z hz
    have hz' := hVF hz
    have g0 := g_ne_zero F hj hz'
    have h3 : dist ((branch F j y z - y) / F.g (j + 1) z ^ 2) 1 < d := by
      rw [dist_eq_norm, div_sub_one (pow_ne_zero 2 g0), norm_div, norm_pow, div_lt_iff₀ (by positivity)]
      have h4 := h1 z hz
      rw [dist_comm, dist_eq_norm] at h4
      rw [mem_ball, dist_eq_norm] at h2
      calc ‖branch F j y z - y - F.g (j + 1) z ^ 2‖ = ‖(branch F j y z - F.g j z) - (y - y₀)‖ := by rw [g_sq F hj hz']; congr 1; ring
        _ ≤ ‖branch F j y z - F.g j z‖ + ‖y - y₀‖ := norm_sub_le _ _
        _ < d * m ^ 2 / 2 + d * m ^ 2 / 2 := add_lt_add h4 h2
        _ = d * m ^ 2 := by ring
        _ ≤ d * ‖F.g (j + 1) z‖ ^ 2 := by gcongr; exact hmV z hz
    have h4 := hdr h3
    rw [rt_one, dist_eq_norm] at h4
    have h5 : branch F (j + 1) y z = F.g (j + 1) z * rt ((branch F j y z - y) / F.g (j + 1) z ^ 2) := rfl
    rw [dist_comm, dist_eq_norm, h5, show F.g (j + 1) z * rt ((branch F j y z - y) / F.g (j + 1) z ^ 2) - F.g (j + 1) z = F.g (j + 1) z * (rt ((branch F j y z - y) / F.g (j + 1) z ^ 2) - 1) by ring, norm_mul]
    calc ‖F.g (j + 1) z‖ * ‖rt ((branch F j y z - y) / F.g (j + 1) z ^ 2) - 1‖ ≤ (|M| + 1) * ‖rt ((branch F j y z - y) / F.g (j + 1) z ^ 2) - 1‖ := by
          gcongr; exact (hM z hz).trans ((le_abs_self M).trans (by linarith))
      _ < (|M| + 1) * (e / (|M| + 1)) := by gcongr
      _ = e := by field_simp

/-- For a near parameter the branches are continuous. -/
lemma continuousOn_branch (hVc : IsCompact (closure V)) (hVF : closure V ⊆ F.D 0) {j : ℕ} (hj : j < p) : ∀ᶠ y in 𝓝 y₀, ContinuousOn (branch F j y) (closure V) := by
  induction j with
  | zero => exact .of_forall fun y => continuousOn_id
  | succ j ih =>
    -- the quotient is near `1`
    have h1 := tendsto_branch F hVc hVF hj
    have h2 : ∀ᶠ y in 𝓝 y₀, ∀ z ∈ closure V, (branch F j y z - y) / F.g (j + 1) z ^ 2 ∈ slitPlane := by
      have gc : ContinuousOn (F.g (j + 1)) (closure V) := (F.g_cont _ hj).mono hVF
      obtain ⟨m, hm, hmV⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ closure V, m ≤ ‖F.g (j + 1) z‖ := by
        rcases (closure V).eq_empty_or_nonempty with h | h
        · exact ⟨1, one_pos, fun z hz => absurd hz (by rw [h]; exact notMem_empty z)⟩
        · obtain ⟨z₀, hz₀, hmin⟩ := hVc.exists_isMinOn h gc.norm
          exact ⟨_, norm_pos_iff.2 (g_ne_zero F hj (hVF hz₀)), fun z hz => hmin hz⟩
      have hd : 0 < m ^ 2 / 2 := by positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendsto_branch F hVc hVF (show j < p by omega)) _ hd, Metric.ball_mem_nhds y₀ hd] with y h3 h4 z hz
      have hz' := hVF hz
      have g0 := g_ne_zero F hj hz'
      have h5 : ‖(branch F j y z - y) / F.g (j + 1) z ^ 2 - 1‖ < 1 := by
        rw [div_sub_one (pow_ne_zero 2 g0), norm_div, norm_pow, div_lt_one (by positivity)]
        have h4' := h3 z hz
        rw [dist_comm, dist_eq_norm] at h4'
        rw [mem_ball, dist_eq_norm] at h4
        calc ‖branch F j y z - y - F.g (j + 1) z ^ 2‖ = ‖(branch F j y z - F.g j z) - (y - y₀)‖ := by rw [g_sq F hj hz']; congr 1; ring
          _ ≤ ‖branch F j y z - F.g j z‖ + ‖y - y₀‖ := norm_sub_le _ _
          _ < m ^ 2 / 2 + m ^ 2 / 2 := add_lt_add h4' h4
          _ = m ^ 2 := by ring
          _ ≤ ‖F.g (j + 1) z‖ ^ 2 := by gcongr; exact hmV z hz
      have h6 := mem_slitPlane_of_norm_lt_one h5
      rwa [add_sub_cancel] at h6
    filter_upwards [ih (by omega), h2] with y h3 h4
    have gc : ContinuousOn (F.g (j + 1)) (closure V) := (F.g_cont _ hj).mono hVF
    refine gc.mul fun z hz => ContinuousAt.comp_continuousWithinAt (g := rt) (rt_cont (h4 z hz)) (((h3 z hz).sub continuousWithinAt_const).div ((gc z hz).pow 2) (pow_ne_zero 2 (g_ne_zero F hj (hVF hz))))

lemma branch_inj {j : ℕ} (hj : j < p) {y : ℂ} : InjOn (branch F j y) (F.D 0) := fun a ha b hb e => by rw [← iter_branch F hj (y := y) ha, e, iter_branch F hj hb]

/-- **The pull back for a near parameter** is near that for `y₀`. -/
lemma near_pull (hVc : IsCompact (closure V)) (hVF : closure V ⊆ F.D 0) {O : Set ℂ} (hO : IsOpen O) (hE : ∀ z, fc y₀ z ∈ F.g (p - 1) '' closure V → z ∈ O) : ∀ᶠ y in 𝓝 y₀, ∀ z, fc y z ∈ branch F (p - 1) y '' V → z ∈ O := by
  have hp := F.two_le
  have hK1 : IsCompact (F.g (p - 1) '' closure V) := hVc.image_of_continuousOn ((F.g_cont _ (by omega)).mono hVF)
  obtain ⟨M, hM⟩ := hK1.isBounded.exists_norm_le
  set r : ℝ := |M| + ‖y₀‖ + 3 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [abs_nonneg M, norm_nonneg y₀]
  have hC : IsCompact (closedBall (0 : ℂ) r \ O) := (isCompact_closedBall _ _).diff hO
  have h1 : Disjoint (fc y₀ '' (closedBall (0 : ℂ) r \ O)) (F.g (p - 1) '' closure V) := disjoint_left.2 fun w => by
    rintro ⟨z, hz, rfl⟩ h; exact hz.2 (hE z h)
  obtain ⟨d, hd, hdis⟩ := h1.exists_thickenings (hC.image (continuous_fc' y₀)) hK1.isClosed
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (tendsto_branch F hVc hVF (show p - 1 < p by omega)) _ (lt_min hd one_pos)), ball_mem_nhds y₀ (lt_min hd one_pos)] with y h2 h3 z hz
  obtain ⟨w, hw, e⟩ := hz
  have h4 := h2 w (subset_closure hw)
  rw [dist_comm] at h4
  have h5 : dist (fc y z) (fc y₀ z) < min d 1 := by
    rw [dist_eq_norm, fc_eq, fc_eq, show z ^ 2 + y - (z ^ 2 + y₀) = y - y₀ by ring, ← dist_eq_norm]; exact h3
  by_contra hzO
  have hzr : ‖z‖ ≤ r := by
    by_contra hno
    have h6 : ‖branch F (p - 1) y w‖ ≤ |M| + 1 := by
      have h7 : ‖F.g (p - 1) w‖ ≤ M := hM _ (mem_image_of_mem _ (subset_closure hw))
      have h8 := norm_le_norm_add_norm_sub' (branch F (p - 1) y w) (F.g (p - 1) w)
      rw [← dist_eq_norm] at h8
      linarith [le_abs_self M, min_le_right d 1]
    have h7 : ‖y‖ ≤ ‖y₀‖ + 1 := by
      have h8 := norm_le_norm_add_norm_sub' y y₀
      rw [← dist_eq_norm] at h8
      have h9 : dist y y₀ < min d 1 := h3
      linarith [min_le_right d 1]
    rw [e, fc_eq] at h6
    have h8 : ‖z‖ ^ 2 ≤ ‖z ^ 2 + y‖ + ‖y‖ := by
      rw [← norm_pow]; have := norm_sub_le (z ^ 2 + y) y; rwa [add_sub_cancel_right] at this
    have h9 := not_le.1 hno
    nlinarith
  refine disjoint_left.1 hdis (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hzr, hzO⟩, h5.trans_le (min_le_left _ _)⟩) ?_
  rw [← e]; exact mem_thickening_iff.2 ⟨_, mem_image_of_mem _ (subset_closure hw), h4.trans_le (min_le_left _ _)⟩

/-- **Frames for near parameters.** -/
theorem exists_near_frames (hVo : IsOpen V) (hVc : IsCompact (closure V)) (hVF : closure V ⊆ F.D 0) (hy : (fc y₀)^[p - 1] y₀ ∈ V) (hE : ∀ z, fc y₀ z ∈ F.g (p - 1) '' closure V → z ∈ V) :
    ∀ᶠ y in 𝓝 y₀, ContinuousOn (branch F (p - 1) y) (closure V) ∧ ∃ G : LevelFrame y p, G.D 0 = V ∧ ∀ j, G.g j = branch F j y := by
  have hp := F.two_le
  have VF : V ⊆ F.D 0 := subset_closure.trans hVF
  have hK : ∀ j < p, IsCompact (F.g j '' closure V) := fun j hj => hVc.image_of_continuousOn ((F.g_cont j hj).mono hVF)
  have hcont : ∀ᶠ y in 𝓝 y₀, ∀ j ∈ Iio p, ContinuousOn (branch F j y) (closure V) := (finite_Iio p).eventually_all.2 fun j hj => continuousOn_branch F hVc hVF hj
  have hnear : ∀ e > 0, ∀ᶠ y in 𝓝 y₀, ∀ j ∈ Iio p, ∀ z ∈ closure V, dist (branch F j y z) (F.g j z) < e := fun e he => (finite_Iio p).eventually_all.2 fun j hj => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendsto_branch F hVc hVF hj) e he] with y h z hz
    rw [dist_comm]; exact h z hz
  -- the discs are disjoint
  have hdisj : ∀ᶠ y in 𝓝 y₀, ∀ i ∈ Iio p, ∀ j ∈ Iio p, i ≠ j → Disjoint (branch F i y '' V) (branch F j y '' V) := by
    refine (finite_Iio p).eventually_all.2 fun i hi => (finite_Iio p).eventually_all.2 fun j hj => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => absurd hij h
    have h1 : Disjoint (F.g i '' closure V) (F.g j '' closure V) := (F.disj i hi j hj hij).mono (image_subset_iff.2 fun z hz => F.g_map i hi (hVF hz)) (image_subset_iff.2 fun z hz => F.g_map j hj (hVF hz))
    obtain ⟨d, hd, hdis⟩ := h1.exists_thickenings (hK i hi) (hK j hj).isClosed
    filter_upwards [hnear d hd] with y hy _
    refine hdis.mono ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact mem_thickening_iff.2 ⟨_, mem_image_of_mem _ (subset_closure hz), hy i hi z (subset_closure hz)⟩
    · rintro _ ⟨z, hz, rfl⟩; exact mem_thickening_iff.2 ⟨_, mem_image_of_mem _ (subset_closure hz), hy j hj z (subset_closure hz)⟩
  -- the critical value
  have citer : ∀ i : ℕ, Continuous fun y : ℂ => (fc y)^[i] y := fun i => by
    induction i with
    | zero => exact continuous_id
    | succ i ih =>
      have e : (fun y : ℂ => (fc y)^[i + 1] y) = fun y => ((fc y)^[i] y) ^ 2 + y := funext fun y => by rw [Function.iterate_succ_apply', fc_eq]
      rw [e]; exact (ih.pow 2).add continuous_id
  have hval0 : ∀ᶠ y in 𝓝 y₀, (fc y)^[p - 1] y ∈ V := (citer (p - 1)).continuousAt.eventually (hVo.mem_nhds hy)
  set w₀ := (fc y₀)^[p - 1] y₀ with hw₀
  have hb0 : ∀ j ≤ p - 1, F.g j w₀ = (fc y₀)^[p - 1 - j] y₀ := fun j hj => by
    have h1 : (fc y₀)^[p - 1 - j] y₀ ∈ F.D j := by
      have key : ∀ i ≤ p - 1, (fc y₀)^[i] y₀ ∈ F.D (p - 1 - i) := fun i => by
        induction i with
        | zero => exact fun _ => F.val_mem
        | succ i ih =>
          intro hi
          have h2 := ih (by omega)
          rw [show p - 1 - i = (p - 1 - (i + 1)) + 1 by omega] at h2
          rw [Function.iterate_succ_apply']; exact F.map _ (by omega) h2
      have := key (p - 1 - j) (by omega)
      rwa [show p - 1 - (p - 1 - j) = j by omega] at this
    have h2 : w₀ = (fc y₀)^[j] ((fc y₀)^[p - 1 - j] y₀) := by rw [← Function.iterate_add_apply, show j + (p - 1 - j) = p - 1 by omega]
    rw [h2, F.g_iter j (by omega) _ h1]
  have hval : ∀ᶠ y in 𝓝 y₀, ∀ j ∈ Iio p, branch F j y ((fc y)^[p - 1] y) = (fc y)^[p - 1 - j] y := by
    -- both sides are near the value for `y₀`
    have hclose : ∀ᶠ y in 𝓝 y₀, ∀ j ∈ Iio (p - 1), branch F (j + 1) y ((fc y)^[p - 1] y) + (fc y)^[p - 1 - (j + 1)] y ≠ 0 := by
      refine (finite_Iio (p - 1)).eventually_all.2 fun j hj => ?_
      have hj' : j < p - 1 := hj
      have hj1 : j + 1 < p := by omega
      have g0 := g_ne_zero F hj1 (hVF (subset_closure hy))
      have t1 : Tendsto (fun y => branch F (j + 1) y ((fc y)^[p - 1] y)) (𝓝 y₀) (𝓝 (F.g (j + 1) w₀)) := by
        refine (tendsto_branch F hVc hVF hj1).tendsto_comp (((F.g_cont _ hj1).mono hVF) w₀ (subset_closure hy)) ?_
        exact tendsto_nhdsWithin_iff.2 ⟨(citer (p - 1)).continuousAt, hval0.mono fun y h => subset_closure h⟩
      have t2 : Tendsto (fun y : ℂ => (fc y)^[p - 1 - (j + 1)] y) (𝓝 y₀) (𝓝 (F.g (j + 1) w₀)) := by
        rw [hb0 (j + 1) (by omega)]; exact (citer _).continuousAt
      have t3 := t1.add t2
      refine t3.eventually_ne ?_
      rw [← two_mul]; exact mul_ne_zero two_ne_zero g0
    filter_upwards [hclose, hval0] with y h1 h2 j hj
    have hj' : j < p := hj
    clear hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have h3 := ih (by omega)
      have h4 := fc_branch F hj' (y := y) (VF h2)
      rw [h3, show p - 1 - j = (p - 1 - (j + 1)) + 1 by omega, Function.iterate_succ_apply'] at h4
      rcases fc_eq_iff.1 h4 with h | h
      · exact h
      · exact absurd (by rw [h]; ring) (h1 j (show j < p - 1 by omega))
  have hsub := near_pull F hVc hVF hVo hE
  filter_upwards [hcont, hdisj, hval0, hval, hsub] with y k1 k2 k3 k4 k5
  have im0 : branch F 0 y '' V = V := by ext z; simp [branch]
  refine ⟨k1 (p - 1) (show p - 1 < p by omega), ⟨fun j => branch F j y '' V, fun j => branch F j y, hp, fun j hj => ?_, fun i hi j hj hij => k2 i hi j hj hij, fun j hj => ?_, fun j hj z hz => ?_, fun j hj => ?_, fun j hj z hz => ?_, fun j hj z hz => ?_, ?_, fun z hz => ?_⟩, im0, fun j => rfl⟩
  · exact IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (M := ℂ) (N := ℂ) hVo ((k1 j hj).mono subset_closure) ((branch_inj F hj).mono VF) rfl
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (fc_branch F hj (VF hz)).symm⟩
  · rw [im0] at hz; exact mem_image_of_mem _ hz
  · rw [im0]; exact (k1 j hj).mono subset_closure
  · rw [im0] at hz; exact iter_branch F hj (VF hz)
  · obtain ⟨w, hw, rfl⟩ := hz
    rw [iter_branch F hj (VF hw)]
  · have h1 := k4 (p - 1) (show p - 1 < p by omega)
    rw [Nat.sub_self] at h1
    exact ⟨_, k3, h1⟩
  · rw [im0]; exact k5 z hz

end

end MLC.Qc

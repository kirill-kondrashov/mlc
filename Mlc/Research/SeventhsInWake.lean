import Mlc.Foundations.FDynExteriorLimit
import Mlc.Foundations.FDynSectorPullback
import Mlc.Research.HalfRootRays

/-!
# The rays `1/7`, `2/7`, `4/7` land at one fixed point throughout the wake of the rays `1/7`, `2/7`

The parameter rays `1/7`, `2/7` land together at a root `r` of `16c² + 4c + 7` (`sevenths_land_together`); let `W` be their
wake. **For every `c ∈ M ∩ W` the dynamical rays `1/7`, `2/7`, `4/7` of `f_c` land at one repelling fixed point**
(`sevenths_land_at_fixed_point`). This is the base of the pull-backs of rays for the parameter `i`.

Proof. No `c ∈ W` has a fixed point of `f_c^3` of multiplier `1` (`not_parabolic_three_of_mem_wake`), so the three rays
land at repelling points. Let `N` be the set of `c ∈ M ∩ W` for which the landing point of the ray `1/7` is not fixed. By
the continuity of the landing, `N` is closed in `W` and open in `M ∩ W`. The parameters of `W` outside `M` are on the
parameter rays `ξ ∈ (1/7, 2/7)`, and there are none of them near `N` (`eventually_not_exterior`), because `1/7`, `2/7`, `4/7`
are in `(ξ/2, ξ/2 + 1/2)`. So `N` is open and closed in the connected set `W`, which is not inside `M`: `N` is empty.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {r c : ℂ}

/-- The wake of the rays `1/7`, `2/7` has no parabolic parameter of period dividing `3`. -/
theorem not_parabolic_three_of_mem_wake (hr : 16 * r ^ 2 + 4 * r + 7 = 0)
    (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r)) (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r))
    (hcW : c ∈ wake (1 / 7) (2 / 7) r) :
    c ∉ {c : ℂ | ∃ z, (fc c)^[3] z = z ∧ deriv ((fc c)^[3]) z = 1} := by
  have hopp : ∀ {φ : ℝ} {x : ℂ}, 2 / 7 < φ ∧ φ < 1 / 7 + 1 → Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 x) →
      x ∉ wake (1 / 7) (2 / 7) r := fun hφ hx =>
    not_mem_wake_of_tendsto_opposite h₁ h₂ (by norm_num) (by norm_num) hφ hx
  rintro ⟨z, hfix, hd⟩
  rcases mul_eq_zero.1 (parabolic_three_cases hfix hd) with h | h
  · rcases mul_eq_zero.1 h with h | h
    · have e : c = 1 / 4 := by linear_combination h / 4
      exact hopp ⟨by norm_num, by norm_num⟩ paraRay_one_lands (e ▸ hcW)
    · -- `-7/4` is joined to `-2` by a real segment
      have e : c = -7 / 4 := by linear_combination h / 4
      set S := (fun t : ℝ => (t : ℂ)) '' Icc (-2) (-7 / 4) with hS
      have hSM : S ⊆ MandelbrotSet := realSeg_subset_mandelbrot le_rfl (by norm_num)
      have hSΓ : S ⊆ (paraRayGraph (1 / 7) (2 / 7) r)ᶜ := by
        intro x hx hxΓ
        rcases hxΓ with h' | ⟨t, ht, h' | h'⟩
        · obtain ⟨t, -, ht⟩ := hx
          have ht' : (t : ℂ) = r := ht.trans h'
          exact im_ne_zero_of_root_seven hr (by rw [← ht']; exact Complex.ofReal_im t)
        · exact paraRay_mem ht (h' ▸ hSM hx)
        · exact paraRay_mem ht (h' ▸ hSM hx)
      have h2 : (-2 : ℂ) ∈ S := ⟨-2, ⟨le_rfl, by norm_num⟩, by push_cast; rfl⟩
      have h7 : (-7 / 4 : ℂ) ∈ S := ⟨-7 / 4, ⟨by norm_num, le_rfl⟩, by push_cast; rfl⟩
      exact not_mem_wake_of_isPreconnected (isPreconnected_realSeg _ _) hSΓ h2 h7
        (hopp ⟨by norm_num, by norm_num⟩ paraRay_half_lands) (e ▸ hcW)
  · rcases eq_or_eq_conj_of_roots hr ((pow_eq_zero_iff (n := 2) two_ne_zero).1 h) with e | e
    · exact wake_subset_compl hcW (e ▸ Or.inl rfl)
    · exact hopp (φ := 6 / 7) ⟨by norm_num, by norm_num⟩ (tendsto_paraRay_one_sub (by norm_num) h₁) (e ▸ hcW)

/-- The image of the landing point of a dynamical ray is the landing point of the image ray. -/
lemma tendsto_dynRay_double (hc : c ∈ MandelbrotSet) {φ : ℝ} {z : ℂ}
    (hz : Tendsto (fun s : ℝ => dynRay c φ s) (𝓝[>] 1) (𝓝 z)) :
    Tendsto (fun s : ℝ => dynRay c (2 * φ) s) (𝓝[>] 1) (𝓝 (fc c z)) :=
  tendsto_dynRay_of_extRay ((isInvBottcher_psiU hc).tendsto_extRay_double (tendsto_extRay_of_dynRay hz))

/-- **The rays `1/7`, `2/7`, `4/7` of `f_c` land at one repelling fixed point, for every `c ∈ M` in the wake of the parameter
rays `1/7`, `2/7`.** -/
theorem sevenths_land_at_fixed_point (hr : 16 * r ^ 2 + 4 * r + 7 = 0)
    (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r)) (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r))
    (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake (1 / 7) (2 / 7) r) :
    ∃ α : ℂ, Tendsto (fun s : ℝ => dynRay c (1 / 7) s) (𝓝[>] 1) (𝓝 α) ∧
      Tendsto (fun s : ℝ => dynRay c (2 / 7) s) (𝓝[>] 1) (𝓝 α) ∧
      Tendsto (fun s : ℝ => dynRay c (4 / 7) s) (𝓝[>] 1) (𝓝 α) ∧ fc c α = α ∧ 1 < ‖2 * α‖ ∧
      1 < ‖deriv ((fc c)^[3]) α‖ := by
  set W := wake (1 / 7) (2 / 7) r with hW
  have hWo : IsOpen W := isOpen_wake h₁ h₂
  have m1 : (2 : ℝ) ^ 3 * (1 / 7) = 1 / 7 + (1 : ℤ) := by norm_num
  have m2 : (2 : ℝ) ^ 3 * (2 / 7) = 2 / 7 + (2 : ℤ) := by norm_num
  have m4 : (2 : ℝ) ^ 3 * (4 / 7) = 4 / 7 + (4 : ℤ) := by norm_num
  have hland : ∀ a ∈ MandelbrotSet, a ∈ W → ∃ z, Tendsto (fun s : ℝ => dynRay a (1 / 7) s) (𝓝[>] 1) (𝓝 z) ∧
      Tendsto (fun s : ℝ => dynRay a (2 / 7) s) (𝓝[>] 1) (𝓝 (fc a z)) ∧
      Tendsto (fun s : ℝ => dynRay a (4 / 7) s) (𝓝[>] 1) (𝓝 (fc a (fc a z))) ∧ (fc a)^[3] z = z ∧
      1 < ‖deriv ((fc a)^[3]) z‖ ∧ 1 < ‖deriv ((fc a)^[3]) (fc a z)‖ ∧
      1 < ‖deriv ((fc a)^[3]) (fc a (fc a z))‖ := by
    intro a ha haW
    have hpar := not_parabolic_three_of_mem_wake hr h₁ h₂ haW
    obtain ⟨z, hz, hfix, r1⟩ := landing_repelling_of_not_parabolic ha (by norm_num) m1 hpar
    obtain ⟨z₂, hz₂, -, r2⟩ := landing_repelling_of_not_parabolic ha (by norm_num) m2 hpar
    obtain ⟨z₄, hz₄, -, r4⟩ := landing_repelling_of_not_parabolic ha (by norm_num) m4 hpar
    have t2 := tendsto_dynRay_double ha hz
    have t4 := tendsto_dynRay_double ha t2
    norm_num at t2 t4
    rw [tendsto_nhds_unique hz₂ t2] at r2
    rw [tendsto_nhds_unique hz₄ t4] at r4
    exact ⟨z, hz, t2, t4, hfix, r1, r2, r4⟩
  -- the parameters at which the landing point is not fixed
  set N : ℂ → Prop := fun a => a ∈ MandelbrotSet ∧
    ∀ z, Tendsto (fun s : ℝ => dynRay a (1 / 7) s) (𝓝[>] 1) (𝓝 z) → fc a z ≠ z with hN
  have hloc : ∀ a ∈ MandelbrotSet, a ∈ W → ∃ δ > 0, ∀ b ∈ MandelbrotSet, b ∈ W → ‖b - a‖ < δ → (N b ↔ N a) := by
    intro a ha haW
    obtain ⟨z, l1, l2, -, -, r1, r2, -⟩ := hland a ha haW
    obtain ⟨δ, hδ, H⟩ := landing_together_locally_constant ha (by norm_num) m1 m2 l1 l2 r1 r2
    refine ⟨δ, hδ, fun b hb hbW hba => ?_⟩
    obtain ⟨w, k1, k2, -⟩ := hland b hb hbW
    have hiff := H b hb hba w (fc b w) k1 k2
    have eb : N b ↔ fc b w ≠ w :=
      ⟨fun h => h.2 w k1, fun h => ⟨hb, fun w' hw' => by rwa [tendsto_nhds_unique hw' k1]⟩⟩
    have ea : N a ↔ fc a z ≠ z :=
      ⟨fun h => h.2 z l1, fun h => ⟨ha, fun w' hw' => by rwa [tendsto_nhds_unique hw' l1]⟩⟩
    rw [eb, ea]
    exact not_congr ⟨fun h => (hiff.1 h.symm).symm, fun h => (hiff.2 h.symm).symm⟩
  have key := preconnected_dichotomy (T := W) isPreconnected_wake N (fun a => ¬ N a) (fun a _ h => h.2 h.1)
    (fun a _ => em _) ?_ ?_
  · have hnN : ∀ a ∈ W, ¬ N a := by
      refine key.resolve_left fun h => ?_
      have hmid := midpoint_mem_wake (θ₁ := 1 / 7) (θ₂ := 2 / 7) (by norm_num) (by norm_num)
        (mem_mandelbrot_of_tendsto h₁)
      exact paraRay_mem (by norm_num) (h _ hmid).1
    obtain ⟨z, l1, l2, l4, -, r1, -⟩ := hland c hc hcW
    have hz : fc c z = z := by
      by_contra hne
      exact hnN c hcW ⟨hc, fun w hw => by rwa [tendsto_nhds_unique hw l1]⟩
    rw [hz] at l2 l4
    rw [hz] at l4
    refine ⟨z, l1, l2, l4, hz, ?_, r1⟩
    rw [MLC.Foundations.Form.deriv_iterate_fc] at r1
    simp only [Function.iterate_fixed hz, Finset.prod_const, Finset.card_range, norm_pow] at r1
    by_contra hle
    exact absurd (pow_le_one₀ (norm_nonneg _) (not_lt.1 hle)) (not_le.2 r1)
  · -- `N` is open: near `N` there is no parameter outside `M`
    intro a haW haN
    obtain ⟨z, l1, l2, l4, hfix, r1, r2, r4⟩ := hland a haN.1 haW
    have hne := haN.2 z l1
    have hev := eventually_not_exterior haN.1 (p := 3) (by norm_num) (ϑ := fun i => 2 ^ i / 7)
      (Z := fun i => (fc a)^[i] z)
      (fun i hi => by
        interval_cases i
        · exact ⟨1, by norm_num⟩
        · exact ⟨2, by norm_num⟩
        · exact ⟨4, by norm_num⟩)
      (fun i hi => by
        interval_cases i
        · simpa using l1
        · simpa using l2
        · norm_num; exact l4)
      (fun i hi => by
        interval_cases i
        · exact r1
        · exact r2
        · exact r4)
      (fun i hi => by
        interval_cases i
        · rfl
        · rfl
        · exact hfix) hne
    obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.eventually_nhds_iff_ball.1 hev
    obtain ⟨δ₂, hδ₂, H₂⟩ := hloc a haN.1 haW
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hbW hba => ?_⟩
    have hbM : b ∈ MandelbrotSet := by
      by_contra hbM
      have hmem : b ∈ W \ MandelbrotSet := ⟨hbW, hbM⟩
      rw [hW, wake_diff_M h₁ h₂ (by norm_num) (by norm_num)] at hmem
      obtain ⟨⟨ξ, t⟩, ⟨⟨hξ1, hξ2⟩, ht⟩, hb⟩ := hmem
      simp only at hξ1 hξ2
      refine H₁ b (by rw [mem_ball, dist_eq_norm]; exact hba.trans_le (min_le_left _ _)) ξ t ht hb fun i hi => ?_
      interval_cases i <;> constructor <;> norm_num <;> linarith
    exact (H₂ b hbM hbW (hba.trans_le (min_le_right _ _))).2 haN
  · -- the complement of `N` is open in `W`
    intro a haW haN
    by_cases ha : a ∈ MandelbrotSet
    · obtain ⟨δ, hδ, H⟩ := hloc a ha haW
      exact ⟨δ, hδ, fun b hbW hba hbN => haN ((H b hbN.1 hbW hba).1 hbN)⟩
    · obtain ⟨δ, hδ, H⟩ := Metric.isOpen_iff.1 isClosed_mandelbrot.isOpen_compl a ha
      exact ⟨δ, hδ, fun b _ hba hbN => H (by rw [mem_ball, dist_eq_norm]; exact hba) hbN.1⟩

end

end MLC.Quadratic

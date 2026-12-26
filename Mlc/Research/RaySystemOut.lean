import Mlc.Research.RaySystem

/-!
# Systems of rays outside `M`

Let `c = R_ξ(r) ∉ M`, and let no angle `θ i` be `ξ` modulo `1`. Then `f_c` has a system of rays of the angles `θ i`
(**`exists_raySystem_of_exterior`**). The sides of the rays may be different, and the landing points need not be fixed; `exists_star_of_exterior` is the
case of one side.

Proof of the existence. On `D = {G < G(c)}` there are the two branches `±Q` of the inverse of `f_c`, and they map `D` into the compact set `{G ≤ G(0)}`.

* **`Comp.deriv_bound`**: the derivative of a composition of `n` maps of `D` into a compact subset is at most `B qⁿ`, `q < 1`. Replace each map `R` by
  `z ↦ R z + ε (R z - R w)`, where `w` is the point of the orbit. This still maps `D` into `D`, and it multiplies the derivative at `w` by `1 + ε`. Now use
  the estimate of Cauchy. This is the idea of the theorem of Earle and Hamilton; no hyperbolic metric is used.
* So the pull-backs of the rays converge, and the landing points are repelling.

Part of step R3 of `docs/plans/finitely_renormalizable.md`. By hand: classical.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-! ## Compositions of maps into a compact subset -/

/-- `H` is a composition of `n` maps of the family `𝓡`. -/
inductive Comp (𝓡 : Set (ℂ → ℂ)) : ℕ → (ℂ → ℂ) → Prop
  | id : Comp 𝓡 0 id
  | step {n : ℕ} {R H : ℂ → ℂ} (hR : R ∈ 𝓡) (hH : Comp 𝓡 n H) : Comp 𝓡 (n + 1) (R ∘ H)

/-- The maps of `D` into `N`. -/
def MapsInto (D N : Set ℂ) : Set (ℂ → ℂ) := {R | DifferentiableOn ℂ R D ∧ MapsTo R D N}

variable {D N : Set ℂ}

lemma Comp.maps (hND : N ⊆ D) {n : ℕ} {H : ℂ → ℂ} (h : Comp (MapsInto D N) n H) : DifferentiableOn ℂ H D ∧ MapsTo H D D := by
  induction h with
  | id => exact ⟨differentiableOn_id, fun x hx => hx⟩
  | step hR _ ih => exact ⟨hR.1.comp ih.1 ih.2, fun x hx => hND (hR.2 (ih.2 hx))⟩

/-- The maps can be made steeper along an orbit. -/
lemma Comp.steeper (hD : IsOpen D) (hND : N ⊆ D) {ε : ℝ} (hε : ∀ x ∈ N, ∀ y ∈ N, x + ε * (x - y) ∈ D) {w : ℂ} (hw : w ∈ D) {n : ℕ} {H : ℂ → ℂ}
    (h : Comp (MapsInto D N) n H) :
    ∃ H' : ℂ → ℂ, DifferentiableOn ℂ H' D ∧ MapsTo H' D D ∧ H' w = H w ∧ deriv H' w = (1 + ε) ^ n * deriv H w := by
  induction h with
  | id => exact ⟨_root_.id, differentiableOn_id, fun x hx => hx, rfl, by simp⟩
  | @step n R H hR hH ih =>
    obtain ⟨H', h1, h2, h3, h4⟩ := ih
    obtain ⟨g1, g2⟩ := hH.maps hND
    set S : ℂ → ℂ := fun z => R z + ε * (R z - R (H w)) with hS
    have hSd : DifferentiableOn ℂ S D := hR.1.add ((hR.1.sub_const _).const_mul _)
    refine ⟨S ∘ H', hSd.comp h1 h2, fun x hx => hε _ (hR.2 (h2 hx)) _ (hR.2 (g2 hw)), ?_, ?_⟩
    · show R (H' w) + ε * (R (H' w) - R (H w)) = R (H w)
      rw [h3]; ring
    · have hRd : HasDerivAt R (deriv R (H w)) (H w) := (hR.1.differentiableAt (hD.mem_nhds (g2 hw))).hasDerivAt
      have hSd' : HasDerivAt S (deriv R (H w) + ε * deriv R (H w)) (H' w) := by
        rw [h3]; exact hRd.add ((hRd.sub_const _).const_mul _)
      have d1 := (hSd'.comp w (h1.differentiableAt (hD.mem_nhds hw)).hasDerivAt).deriv
      have d2 := (hRd.comp w (g1.differentiableAt (hD.mem_nhds hw)).hasDerivAt).deriv
      rw [d1, d2, h4]; ring

/-- **The contraction.** On a small disc about every point the derivatives of the compositions of `n` maps are at most `B qⁿ`. -/
theorem Comp.deriv_bound (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hN : IsCompact N) (hND : N ⊆ D) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ w ∈ D, ∃ r > 0, ∃ B : ℝ, 0 < B ∧ ball w r ⊆ D ∧
      ∀ n H, Comp (MapsInto D N) n H → ∀ v ∈ ball w r, ‖deriv H v‖ ≤ B * q ^ n := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ D, ‖x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hDb.exists_norm_le
    exact ⟨max M 1, lt_max_of_lt_right one_pos, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  obtain ⟨δ, hδ, hsub⟩ := hN.exists_thickening_subset_open hD hND
  set ε : ℝ := δ / (4 * M) with hε
  have hε0 : 0 < ε := by positivity
  have hεD : ∀ x ∈ N, ∀ y ∈ N, x + ε * (x - y) ∈ D := fun x hx y hy => by
    refine hsub (mem_thickening_iff.2 ⟨x, hx, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have h1 : ‖x - y‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hM x (hND hx), hM y (hND hy)])
    calc ε * ‖x - y‖ ≤ ε * (2 * M) := by gcongr
      _ = δ / 2 := by rw [hε]; field_simp; ring
      _ < δ := half_lt_self hδ
  refine ⟨(1 + ε)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (by linarith), fun w hw => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD w hw
  refine ⟨r / 2, half_pos hr, M / (r / 4), by positivity, (ball_subset_ball (by linarith)).trans hball, fun n H hH v hv => ?_⟩
  have hvD : closedBall v (r / 4) ⊆ D := fun x hx => hball (by
    rw [mem_ball] at hv ⊢
    rw [mem_closedBall] at hx
    linarith [dist_triangle x v w])
  obtain ⟨H', h1, h2, -, h4⟩ := hH.steeper hD hND hεD (hvD (mem_closedBall_self (by positivity)))
  have h5 : ‖deriv H' v‖ ≤ M / (r / 4) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun z hz => hM _ (h2 (hvD (sphere_subset_closedBall hz)))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball v (by positivity)]
    exact h1.mono hvD
  have h6 : ‖(1 + (ε : ℂ)) ^ n‖ = (1 + ε) ^ n := by
    rw [norm_pow, show (1 + (ε : ℂ)) = ((1 + ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h4, norm_mul, h6] at h5
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- **The compositions contract every compact set.** -/
theorem Comp.dist_bound (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hDc : IsPreconnected D) (hN : IsCompact N) (hND : N ⊆ D) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ C ⊆ D, IsCompact C → ∃ B : ℝ, 0 < B ∧ ∀ n H, Comp (MapsInto D N) n H →
      (∀ x ∈ C, ∀ y ∈ C, dist (H x) (H y) ≤ B * q ^ n) ∧ ∀ x ∈ C, ‖deriv H x‖ ≤ B * q ^ n := by
  obtain ⟨q, hq0, hq1, hloc⟩ := Comp.deriv_bound hD hDb hN hND
  refine ⟨q, hq0, hq1, fun C hCD hC => ?_⟩
  have hball : ∀ w ∈ D, ∃ r > 0, ∃ B : ℝ, 0 < B ∧ ball w r ⊆ D ∧ ∀ n H, Comp (MapsInto D N) n H → ∀ v ∈ ball w r,
      ‖deriv H v‖ ≤ B * q ^ n ∧ dist (H v) (H w) ≤ B * q ^ n := fun w hw => by
    obtain ⟨r, hr, B, hB, hsub, hd⟩ := hloc w hw
    refine ⟨r, hr, B * (1 + r), by positivity, hsub, fun n H hH v hv => ?_⟩
    have hqn : 0 < q ^ n := by positivity
    have h1 := (convex_ball w r).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun x hx => (hH.maps hND).1.differentiableAt (hD.mem_nhds (hsub hx))) (hd n H hH) (mem_ball_self hr) hv
    have h2 : ‖v - w‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.1 hv).le
    have h3 := hd n H hH v hv
    refine ⟨h3.trans ?_, ?_⟩
    · nlinarith [mul_pos (mul_pos hB hr) hqn]
    · rw [dist_eq_norm]
      refine h1.trans ?_
      nlinarith [mul_pos hB hqn, mul_le_mul_of_nonneg_left h2 (mul_pos hB hqn).le]
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, one_pos, fun n H _ => ⟨fun x hx => hx.elim, fun x hx => hx.elim⟩⟩
  have hx₀D := hCD hx₀
  -- the points at a bounded distance form an open and closed subset
  set W : Set ℂ := {y | ∃ B : ℝ, ∀ n H, Comp (MapsInto D N) n H → dist (H y) (H x₀) ≤ B * q ^ n} with hW
  have hWD : D ⊆ W := by
    have key := PairAngles.forall_of_locally_constant hDc (S := fun y => y ∈ W) (fun x hx => ?_) hx₀D ⟨0, fun n H _ => by simp⟩
    · exact key
    obtain ⟨r, hr, B, hB, hsub, hd⟩ := hball x hx
    filter_upwards [ball_mem_nhds x hr] with y hy
    constructor
    · rintro ⟨B', hB'⟩
      refine ⟨B + B', fun n H hH => ?_⟩
      have h1 := (hd n H hH y hy).2
      have h2 := hB' n H hH
      rw [dist_comm] at h1
      linarith [dist_triangle (H x) (H y) (H x₀)]
    · rintro ⟨B', hB'⟩
      refine ⟨B + B', fun n H hH => ?_⟩
      have h1 := (hd n H hH y hy).2
      have h2 := hB' n H hH
      linarith [dist_triangle (H y) (H x) (H x₀)]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n H, Comp (MapsInto D N) n H → ∀ y ∈ C, dist (H y) (H x₀) ≤ B * q ^ n ∧ ‖deriv H y‖ ≤ B * q ^ n := by
    refine hC.induction_on (p := fun t => ∃ B : ℝ, ∀ n H, Comp (MapsInto D N) n H → ∀ y ∈ t, dist (H y) (H x₀) ≤ B * q ^ n ∧ ‖deriv H y‖ ≤ B * q ^ n)
      ⟨0, fun _ _ _ y hy => hy.elim⟩ (fun s t hst ⟨B, hB⟩ => ⟨B, fun n H hH y hy => hB n H hH y (hst hy)⟩) (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ?_) fun x hx => ?_
    · refine ⟨max B B', fun n H hH y hy => ?_⟩
      have hqn : 0 ≤ q ^ n := by positivity
      rcases hy with hy | hy
      · have := hB n H hH y hy
        exact ⟨this.1.trans (by gcongr; exact le_max_left _ _), this.2.trans (by gcongr; exact le_max_left _ _)⟩
      · have := hB' n H hH y hy
        exact ⟨this.1.trans (by gcongr; exact le_max_right _ _), this.2.trans (by gcongr; exact le_max_right _ _)⟩
    · obtain ⟨r, hr, B, hB, hsub, hd⟩ := hball x (hCD hx)
      obtain ⟨B', hB'⟩ := hWD (hCD hx)
      refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), B + max B' 0, fun n H hH y hy => ?_⟩
      have hqn : 0 ≤ q ^ n := by positivity
      obtain ⟨h1, h2⟩ := hd n H hH y hy
      have h3 := hB' n H hH
      have h4 : B' * q ^ n ≤ max B' 0 * q ^ n := by gcongr; exact le_max_left _ _
      have h5 : 0 ≤ max B' 0 * q ^ n := mul_nonneg (le_max_right _ _) hqn
      constructor
      · linarith [dist_triangle (H y) (H x) (H x₀)]
      · linarith
  refine ⟨2 * max B 1, by positivity, fun n H hH => ⟨fun x hx y hy => ?_, fun x hx => ?_⟩⟩
  · have hqn : 0 ≤ q ^ n := by positivity
    have h1 := (hB n H hH x hx).1
    have h2 := (hB n H hH y hy).1
    have h3 : B * q ^ n ≤ max B 1 * q ^ n := by gcongr; exact le_max_left _ _
    linarith [dist_triangle_right (H x) (H y) (H x₀)]
  · have hqn : 0 ≤ q ^ n := by positivity
    have h1 := (hB n H hH x hx).2
    have h3 : B * q ^ n ≤ max B 1 * q ^ n := by gcongr; exact le_max_left _ _
    have h4 : 0 ≤ max B 1 * q ^ n := by positivity
    linarith

/-! ## The system outside `M` -/

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c : ℂ}

set_option maxHeartbeats 1000000 in
/-- **The system of rays outside `M`.** Let `c = R_ξ(r)`, and let the angles `θ i` be invariant under doubling and different from `ξ` modulo `1`. Then
`f_c` has a system of rays of these angles. -/
theorem exists_raySystem_of_exterior [Finite I] {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k)
    (hξ : ∀ i, ∀ k : ℤ, θ i ≠ ξ + k) : ∃ E A, RaySystem c σ θ E A := by
  obtain ⟨hG0, hlogr, her, hcray, hr2⟩ := exterior_levels hr hcξ
  have he1 := one_le_eG c
  have he1' : 1 < eG c := Real.one_lt_exp_iff.2 hG0
  obtain ⟨hRcl, hRG, Q, hQd, hQ, hQA⟩ := exists_exterior_branch hr hcξ
  set R := valueRay c ξ r with hR
  have hcR : c ∈ R := ⟨r, self_mem_Ici, hcray⟩
  -- the branch of the side of `θ i`
  have hside : ∀ i, ∃ P : ℂ → ℂ, DifferentiableOn ℂ P Rᶜ ∧ (∀ x ∉ R, fc c (P x) = x) ∧
      ∀ t, eG c < t → P (dynRay c (θ (σ i)) (t ^ 2)) = dynRay c (θ i) t := by
    intro i
    obtain ⟨m, hm⟩ := hθ i
    obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, ξ / 2 < θ i + k ∧ θ i + k ≤ ξ / 2 + 1 := by
      refine ⟨⌊ξ / 2 - θ i⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (ξ / 2 - θ i), Int.floor_le (ξ / 2 - θ i)]
    have n1 : θ i + k ≠ ξ / 2 + 1 := fun e => hξ (σ i) (m + 2 - 2 * k) (by rw [hm]; push_cast; linarith)
    have n2 : θ i + k ≠ ξ / 2 + 1 / 2 := fun e => hξ (σ i) (m + 1 - 2 * k) (by rw [hm]; push_cast; linarith)
    rcases lt_or_gt_of_ne n2 with h | h
    · refine ⟨Q, hQd, hQ, fun t ht => ?_⟩
      have ht0 : 0 < t := (eG_pos c).trans ht
      have h1 := hQA (θ i + k) t k1 h ht
      rw [dynRay_add_int c _ _ ht0] at h1
      rw [← h1, hm, show 2 * (θ i + k) = 2 * θ i + m + ((2 * k - m : ℤ) : ℝ) by push_cast; ring]
      exact congrArg Q (dynRay_add_int c _ _ (by positivity)).symm
    · refine ⟨fun x => -Q x, hQd.neg, fun x hx => by rw [fc_neg]; exact hQ x hx, fun t ht => ?_⟩
      have ht0 : 0 < t := (eG_pos c).trans ht
      have h1 := hQA (θ i + k - 1 / 2) t (by linarith) (by linarith [lt_of_le_of_ne k2 n1]) ht
      have h2 : dynRay c (θ i) t = -dynRay c (θ i + k - 1 / 2) t := by
        rw [← dynRay_add_half ht, sub_add_cancel]; exact (dynRay_add_int c _ _ ht0).symm
      show -Q _ = _
      rw [h2, ← h1, hm, show 2 * (θ i + k - 1 / 2) = 2 * θ i + m + ((2 * k - 1 - m : ℤ) : ℝ) by push_cast; ring]
      exact congrArg (fun x => -Q x) (dynRay_add_int c _ _ (by positivity)).symm
  choose P hPd hP hPA using hside
  have hPG : ∀ i, ∀ x ∉ R, 2 * green_function c (P i x) = green_function c x := fun i x hx => by
    have h1 := PuzzleBase.green_fc (c := c) (P i x)
    rw [hP i x hx] at h1; exact h1.symm
  -- the rays
  obtain ⟨E, hE0, hE1⟩ := exists_pullback_system σ (fun i => dynRay c (θ i)) (fun i _ => P i) r
  have hoff : ∀ i s, eG c < s → dynRay c (θ i) s ∉ R := by
    rintro i s hs ⟨s', hs', e⟩
    obtain ⟨-, n, hn⟩ := dynRay_eq (her.trans_le hs') hs e
    exact hξ i (-n) (by push_cast; linarith)
  have hEd : ∀ i s, eG c < s → E i s = dynRay c (θ i) s := by
    have key : ∀ i s, 1 < s → eG c < s → E i s = dynRay c (θ i) s := by
      refine level_induction_system (σ := σ) (T := r) (fun i s hs _ => hE0 i s hs) fun i s h1 h2 ih h3 => ?_
      rw [hE1 i s h1 h2, ih (h3.trans (by nlinarith)), hPA i s h3]
    exact fun i s hs => key i s (he1.trans_lt hs) hs
  have hER : ∀ i s, 1 < s → E i s ∉ R ∧ green_function c (E i s) = Real.log s := by
    refine level_induction_system (σ := σ) (T := eG c) (fun i s hs => ?_) fun i s h1 h2 ih => ?_
    · rw [hEd i s hs]; exact ⟨hoff i s hs, green_dynRay hs⟩
    · rw [hE1 i s h1 (h2.trans her.le)]
      have h3 := hPG i _ ih.1
      rw [ih.2, Real.log_pow] at h3
      push_cast at h3
      have h4 : green_function c (P i (E (σ i) (s ^ 2))) = Real.log s := by linarith
      refine ⟨fun h => ?_, h4⟩
      have h5 := hRG _ h
      rw [h4] at h5
      have h6 := Real.log_le_log (by linarith) h2
      rw [eG, Real.log_exp] at h6
      linarith
  have hstep : ∀ i s, 1 < s → fc c (E i s) = E (σ i) (s ^ 2) := fun i s h1 => by
    rcases le_or_gt s r with h2 | h2
    · rw [hE1 i s h1 h2, hP i _ (hER _ _ (one_lt_pow₀ h1 two_ne_zero)).1]
    · have h3 := her.trans h2
      obtain ⟨m, hm⟩ := hθ i
      rw [hEd i s h3, hEd _ _ (h3.trans (by nlinarith)), fc_dynRay h3, hm]
      exact (dynRay_add_int c _ _ (by positivity)).symm
  have hcont : ∀ i s, 1 < s → ContinuousAt (E i) s := by
    refine level_induction_system (σ := σ) (T := eG c) (P := fun i s => ContinuousAt (E i) s) (fun i s hs => ?_) fun i s h1 h2 ih => ?_
    · refine ((continuousOn_dynRay_level c (θ i)).continuousAt (Ioi_mem_nhds hs)).congr ?_
      filter_upwards [Ioi_mem_nhds hs] with t ht using (hEd i t ht).symm
    · have e : (fun t => P i (E (σ i) (t ^ 2))) =ᶠ[𝓝 s] E i := by
        filter_upwards [Ioo_mem_nhds h1 (h2.trans_lt her)] with t ht using (hE1 i t ht.1 ht.2.le).symm
      refine ContinuousAt.congr ?_ e
      have c1 : ContinuousAt (fun t : ℝ => E (σ i) (t ^ 2)) s :=
        ContinuousAt.comp (g := E (σ i)) (f := fun t : ℝ => t ^ 2) ih (by fun_prop)
      have c2 : ContinuousAt (P i) (E (σ i) (s ^ 2)) :=
        (hPd i).continuousOn.continuousAt (hRcl.isOpen_compl.mem_nhds (hER _ _ (one_lt_pow₀ h1 two_ne_zero)).1)
      exact ContinuousAt.comp (g := P i) (f := fun t : ℝ => E (σ i) (t ^ 2)) c2 c1
  -- the domain and its compact subset
  set D : Set ℂ := {x | green_function c x < 2 * green_function c 0} with hD
  set N : Set ℂ := {x | green_function c x ≤ green_function c 0} with hN
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  have hDc : IsPreconnected D := isPreconnected_sublevel_green (by linarith)
  have hDb : Bornology.IsBounded D := (isBounded_closedBall (x := (0 : ℂ))).subset fun z hz => by
    rw [mem_closedBall, dist_zero_right]; exact norm_le_of_green_le c (le_of_lt hz)
  have hND : N ⊆ D := fun x hx => by
    have hx : green_function c x ≤ green_function c 0 := hx
    show green_function c x < 2 * green_function c 0
    linarith
  have hNc : IsCompact N := Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_green_function c) continuous_const) (hDb.subset hND)
  have hDR : D ⊆ Rᶜ := fun x hx hxR => absurd (hRG x hxR) (not_le.2 hx)
  have hPM : ∀ i, P i ∈ MapsInto D N := fun i => ⟨(hPd i).mono hDR, fun x hx => by
    have h1 := hPG i x (hDR hx)
    have hx : green_function c x < 2 * green_function c 0 := hx
    show green_function c (P i x) ≤ green_function c 0
    linarith⟩
  obtain ⟨q, hq0, hq1, hcon⟩ := Comp.dist_bound hDo hDb hDc hNc hND
  -- the compositions along the itinerary
  let H : ℕ → I → ℂ → ℂ := fun n => n.rec (fun _ => id) fun _ F i => P i ∘ F (σ i)
  have hHC : ∀ n i, Comp (MapsInto D N) n (H n i) := fun n => by
    induction n with
    | zero => exact fun i => Comp.id
    | succ n ih => exact fun i => Comp.step (hPM i) (ih (σ i))
  have hHE : ∀ n i s, 1 < s → s ^ 2 ^ n ≤ r → E i s = H n i (E (σ^[n] i) (s ^ 2 ^ n)) := by
    intro n
    induction n with
    | zero => intro i s _ _; simp [H]
    | succ n ih =>
      intro i s h1 h2
      have h3 : s ≤ r := (le_self_pow₀ h1.le (by positivity)).trans h2
      rw [hE1 i s h1 h3, ih (σ i) (s ^ 2) (one_lt_pow₀ h1 two_ne_zero) (by rwa [← pow_mul, ← pow_succ']), ← pow_mul, ← pow_succ',
        ← Function.iterate_succ_apply]
      rfl
  -- a fundamental ring
  obtain ⟨u, hu1, hu2⟩ : ∃ u : ℝ, 1 < u ∧ u ^ 2 < r := by
    refine ⟨(1 + eG c) / 2, by linarith, ?_⟩
    rw [hr2]; exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  set C : Set ℂ := ⋃ j, E j '' Icc u (u ^ 2) with hC
  have hCc : IsCompact C := isCompact_iUnion fun j =>
    isCompact_Icc.image_of_continuousOn fun s hs => (hcont j s (hu1.trans_le hs.1)).continuousWithinAt
  have hCD : C ⊆ D := by
    intro x hx
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hx
    show green_function c (E j s) < 2 * green_function c 0
    rw [(hER j s (hu1.trans_le hs.1)).2, ← hlogr]
    exact Real.log_lt_log (by linarith [hs.1]) (hs.2.trans_lt hu2)
  obtain ⟨B, hB0, hB⟩ := hcon C hCD hCc
  -- the level at which a point enters the ring
  have hlev : ∀ s, 1 < s → s ≤ u → ∃ n : ℕ, u ≤ s ^ 2 ^ n ∧ s ^ 2 ^ n ≤ u ^ 2 := fun s h1 h2 => by
    have hex := exists_pow_gt h1 u
    refine ⟨Nat.find hex, (Nat.find_spec hex).le, ?_⟩
    have h0 : Nat.find hex ≠ 0 := fun e => by
      have := Nat.find_spec hex
      rw [e, pow_zero, pow_one] at this
      exact absurd this (not_lt.2 h2)
    have h5 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at h5
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hm] at h5 ⊢
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h5
    rw [Nat.succ_eq_add_one, pow_succ, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h5 2
  -- the points of the levels `u^{1/2^n}`
  set v : ℕ → ℝ := fun n => u ^ ((1 : ℝ) / 2 ^ n) with hv
  have hv1 : ∀ n, 1 < v n := fun n => Real.one_lt_rpow hu1 (by positivity)
  have hvp : ∀ n, v n ^ 2 ^ n = u := fun n => by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    push_cast
    rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hvs : ∀ n, v (n + 1) ^ 2 = v n := fun n => by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    rw [pow_succ]; field_simp
  have hblock : ∀ n i s t, 1 < s → 1 < t → u ≤ s ^ 2 ^ n → s ^ 2 ^ n ≤ u ^ 2 → u ≤ t ^ 2 ^ n → t ^ 2 ^ n ≤ u ^ 2 →
      dist (E i s) (E i t) ≤ B * q ^ n := fun n i s t h1 h2 h3 h4 h5 h6 => by
    rw [hHE n i s h1 (h4.trans hu2.le), hHE n i t h2 (h6.trans hu2.le)]
    exact (hB n _ (hHC n i)).1 _ (mem_iUnion.2 ⟨_, _, ⟨h3, h4⟩, rfl⟩) _ (mem_iUnion.2 ⟨_, _, ⟨h5, h6⟩, rfl⟩)
  have hu12 : u ≤ u ^ 2 := by nlinarith
  have hseq : ∀ i n, dist (E i (v n)) (E i (v (n + 1))) ≤ B * q * q ^ n := fun i n => by
    have := hblock (n + 1) i (v n) (v (n + 1)) (hv1 _) (hv1 _) (by rw [pow_succ, pow_mul, hvp]; exact hu12) (by rw [pow_succ, pow_mul, hvp])
      (hvp _).ge (by rw [hvp]; exact hu12)
    rwa [pow_succ', ← mul_assoc] at this
  have hlim : ∀ i, ∃ a, Tendsto (fun n => E i (v n)) atTop (𝓝 a) := fun i =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (B * q) hq1 (hseq i))
  choose A hA using hlim
  have hlands : ∀ i, Tendsto (E i) (𝓝[>] 1) (𝓝 (A i)) := fun i => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have t1 : Tendsto (fun n => B * q ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul B
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
      ((t1.eventually (gt_mem_nhds (half_pos hε))).and ((Metric.tendsto_nhds.1 (hA i)) (ε / 2) (half_pos hε)))
    have h1 : Tendsto (fun s : ℝ => s ^ 2 ^ n₀) (𝓝[>] 1) (𝓝 1) := by
      have := (continuous_pow (M := ℝ) (2 ^ n₀)).tendsto 1
      rw [one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1.eventually (gt_mem_nhds hu1)] with s hs hs'
    have hs1 : 1 < s := hs
    have hsu : s ≤ u := (le_self_pow₀ hs1.le (by positivity)).trans hs'.le
    obtain ⟨n, h2, h3⟩ := hlev s hs1 hsu
    have h4 : n₀ ≤ n := by
      by_contra h; push Not at h
      exact absurd (h2.trans (pow_le_pow_right₀ hs1.le (Nat.pow_le_pow_right two_pos h.le))) (not_le.2 hs')
    obtain ⟨h5, h6⟩ := hn₀ n h4
    have h7 := hblock n i s (v n) hs1 (hv1 n) h2 h3 (hvp n).ge (by rw [hvp]; exact hu12)
    linarith [dist_triangle (E i s) (E i (v n)) (A i)]
  -- the landing points
  have hAG : ∀ i, A i ∈ D := fun i => by
    show green_function c (A i) < 2 * green_function c 0
    have h1 : Tendsto (fun s => green_function c (E i s)) (𝓝[>] 1) (𝓝 (green_function c (A i))) :=
      ((continuous_green_function c).tendsto _).comp (hlands i)
    have h2 : Tendsto Real.log (𝓝[>] 1) (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto
      rw [Real.log_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 : green_function c (A i) = 0 := by
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs using (hER i s hs).2.symm
    linarith
  have hPAi : ∀ i, P i (A (σ i)) = A i := fun i => by
    have h1 : ContinuousAt (P i) (A (σ i)) := (hPd i).continuousOn.continuousAt (hRcl.isOpen_compl.mem_nhds (hDR (hAG _)))
    have h2 : Tendsto (fun s : ℝ => P i (E (σ i) (s ^ 2))) (𝓝[>] 1) (𝓝 (P i (A (σ i)))) := h1.tendsto.comp ((hlands _).comp tendsto_sq_nhdsGT_one)
    refine tendsto_nhds_unique (h2.congr' ?_) (hlands i)
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs using (hE1 i s hs.1 hs.2.le).symm
  -- the product of the derivatives
  have hder : ∀ n i, H n i (A (σ^[n] i)) = A i ∧ (∏ j ∈ Finset.range n, 2 * A (σ^[j] i)) * deriv (H n i) (A (σ^[n] i)) = 1 := by
    intro n
    induction n with
    | zero => intro i; exact ⟨rfl, by simp [H]⟩
    | succ n ih =>
      intro i
      obtain ⟨i1, i2⟩ := ih (σ i)
      rw [← Function.iterate_succ_apply] at i1 i2
      have h1 : HasDerivAt (H n (σ i)) (deriv (H n (σ i)) (A (σ^[n + 1] i))) (A (σ^[n + 1] i)) :=
        (((hHC n (σ i)).maps hND).1.differentiableAt (hDo.mem_nhds (hAG _))).hasDerivAt
      have h2 : HasDerivAt (P i) (deriv (P i) (A (σ i))) (H n (σ i) (A (σ^[n + 1] i))) := by
        rw [i1]; exact ((hPM i).1.differentiableAt (hDo.mem_nhds (hAG _))).hasDerivAt
      have h3 : 2 * A i * deriv (P i) (A (σ i)) = 1 := by
        have hf : HasDerivAt (fc c) (2 * A i) (P i (A (σ i))) := by
          rw [hPAi]
          have : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * A i) (A i) := by simpa using (hasDerivAt_pow 2 (A i)).add_const c
          exact this
        refine (hf.comp (A (σ i)) ((hPM i).1.differentiableAt (hDo.mem_nhds (hAG _))).hasDerivAt).unique
          ((hasDerivAt_id (A (σ i))).congr_of_eventuallyEq ?_)
        filter_upwards [hDo.mem_nhds (hAG (σ i))] with x hx using hP i x (hDR hx)
      refine ⟨?_, ?_⟩
      · show P i (H n (σ i) (A (σ^[n + 1] i))) = A i
        rw [i1, hPAi]
      · have h4 : deriv (H (n + 1) i) (A (σ^[n + 1] i)) = deriv (P i) (A (σ i)) * deriv (H n (σ i)) (A (σ^[n + 1] i)) := (h2.comp _ h1).deriv
        rw [h4, Finset.prod_range_succ']
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
        simp only [Function.iterate_succ_apply] at i2
        linear_combination i2 + (∏ j ∈ Finset.range n, 2 * A (σ^[j] (σ i))) * deriv (H n (σ i)) (A (σ^[n] (σ i))) * h3
  have hrep : ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ ∀ i, w (σ i) < ‖2 * A i‖ * w i := by
    obtain ⟨B', hB'0, hB'⟩ := hcon (range A) (by rintro _ ⟨i, rfl⟩; exact hAG i) (finite_range A).isCompact
    have t1 : Tendsto (fun n => B' * q ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul B'
    obtain ⟨n, hn, hn1⟩ := ((t1.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
    refine exists_weights (p := n) (fun i => norm_pos_iff.2 fun e => ?_) hn1 fun i => ?_
    · have h1 := (hder 1 i).2
      simp only [Finset.range_one, Finset.prod_singleton, Function.iterate_zero, id, e, zero_mul] at h1
      exact zero_ne_one h1
    · have h1 := congrArg norm (hder n i).2
      rw [norm_mul, norm_one, norm_prod] at h1
      have h2 := (hB' n _ (hHC n i)).2 _ ⟨σ^[n] i, rfl⟩
      have h3 : 0 ≤ ∏ j ∈ Finset.range n, ‖2 * A (σ^[j] i)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      by_contra h4
      push Not at h4
      nlinarith [norm_nonneg (deriv (H n i) (A (σ^[n] i)))]
  refine ⟨E, A, fun i s hs => (hcont i s hs).continuousWithinAt, hlands, hEd, hstep, fun i s h1 e => ?_, hrep⟩
  have := (hER (σ i) (s ^ 2) (one_lt_pow₀ h1 two_ne_zero)).1
  rw [← hstep i s h1, e, fc_zero_eq] at this
  exact this hcR

end

end MLC.Quadratic

import Mlc.Foundations.FDynExtNorm

/-!
# The side of a point with respect to two rays landing together is stable under perturbation

Let `c₀ ∈ M`, let the rays `θ₁, θ₂` of `f_{c₀}` land together at a non-precritical point `w₀` whose image is a
repelling periodic point, and let `x₀` be joined, by a path avoiding the two rays and `w₀`, to the point
`γ_{c₀}(φ, e^{s₀})`. For `c` near `c₀` (inside `M` or not) the rays `θ₁, θ₂` of `f_c` continue below the
critical level and land together at a point `w` (`exists_extended_pair`). The path, thickened a little, still
avoids them: the continued curves are close to `w₀` below a fixed level, uniformly close to the rays of `f_{c₀}`
on a compact range of levels, and of large potential above it.

* `JoinedOff Γ x y`: a path from `x` to `y` avoids `Γ`.
* `side_stable`: **for `c` near `c₀` and `x` near `x₀`, `x` is joined to `γ_c(φ, e^{s₀})` by a path avoiding
  the continued rays `θ₁, θ₂` of `f_c` and their common landing point.**

This is the dynamical half of the Douady–Hubbard correspondence between the parameter and the dynamical sectors
at a Misiurewicz parameter. No improvement on the literature.
-/

open Complex Filter Topology Set Metric

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

/-- A path from `x` to `y` avoids `Γ`. -/
def JoinedOff (Γ : Set ℂ) (x y : ℂ) : Prop := ∃ q : C(𝕀, ℂ), q 0 = x ∧ q 1 = y ∧ ∀ t, q t ∉ Γ

/-- The straight path from `a` to `b`. -/
def segPath (a b : ℂ) : Path a b where
  toFun t := a + ((t : ℝ) : ℂ) * (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

lemma segPath_dist_left (a b : ℂ) (t : 𝕀) : ‖segPath a b t - a‖ ≤ ‖b - a‖ := by
  show ‖a + ((t : ℝ) : ℂ) * (b - a) - a‖ ≤ _
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

lemma segPath_dist_right (a b : ℂ) (t : 𝕀) : ‖segPath a b t - b‖ ≤ ‖b - a‖ := by
  show ‖a + ((t : ℝ) : ℂ) * (b - a) - b‖ ≤ _
  have e : a + ((t : ℝ) : ℂ) * (b - a) - b = ((1 - (t : ℝ) : ℝ) : ℂ) * (a - b) := by push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2]),
    norm_sub_rev a b]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])

/-- A positive continuous function on a nonempty compact set has a positive lower bound. -/
lemma exists_pos_lower_bound {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ η > 0, ∀ x ∈ K, η ≤ f x := by
  obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne hf
  exact ⟨f x0, hpos x0 hx0, fun x hx => hmin hx⟩

/-- **Stability of the side.** -/
theorem side_stable {c0 z0 w0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {θ1 θ2 : ℝ} {k p : ℕ}
    (hp : 1 ≤ p) {m1 m2 : ℤ} (hm1 : (2 : ℝ) ^ p * (2 ^ k * θ1) = 2 ^ k * θ1 + m1)
    (hm2 : (2 : ℝ) ^ p * (2 ^ k * θ2) = 2 ^ k * θ2 + m2)
    (hz1 : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ1) s) (𝓝[>] 1) (𝓝 z0))
    (hz2 : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ2) s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖)
    (hw1 : Tendsto (fun s : ℝ => dynRay c0 θ1 s) (𝓝[>] 1) (𝓝 w0))
    (hw2 : Tendsto (fun s : ℝ => dynRay c0 θ2 s) (𝓝[>] 1) (𝓝 w0))
    (hd : deriv ((fc c0)^[k]) w0 ≠ 0) {φ s₀ : ℝ} (hs₀ : 0 < s₀) {x0 : ℂ}
    (hx0 : JoinedOff (rayGraph (psiU c0) θ1 θ2 w0) x0 (extRay (psiU c0) φ s₀)) :
    ∃ δ > 0, ∀ c : ℂ, ‖c - c0‖ < δ → Real.exp (green_function c 0) < Real.exp s₀ ∧
      ∃ (E1 E2 : ℝ → ℂ) (w : ℂ),
        ContinuousOn E1 (Ioi 1) ∧ ContinuousOn E2 (Ioi 1) ∧
        Tendsto E1 (𝓝[>] 1) (𝓝 w) ∧ Tendsto E2 (𝓝[>] 1) (𝓝 w) ∧
        (∀ s : ℝ, Real.exp (green_function c 0) < s → E1 s = dynRay c θ1 s) ∧
        (∀ s : ℝ, Real.exp (green_function c 0) < s → E2 s = dynRay c θ2 s) ∧
        (∀ s : ℝ, 1 < s → green_function c (E1 s) = Real.log s) ∧
        (∀ s : ℝ, 1 < s → green_function c (E2 s) = Real.log s) ∧
        ∀ x : ℂ, ‖x - x0‖ < δ →
          JoinedOff ({w} ∪ E1 '' Ioi 1 ∪ E2 '' Ioi 1) x (extRay (psiU c) φ s₀) := by
  obtain ⟨P, hP0, hP1, hPΓ⟩ := hx0
  have hG1 : Real.exp (green_function c0 0) = 1 := exp_green_zero_of_mem hc0
  -- the path stays away from `w₀`
  obtain ⟨η0, hη0, Hη0⟩ := exists_pos_lower_bound (K := (univ : Set 𝕀)) isCompact_univ
    univ_nonempty (f := fun t => ‖P t - w0‖) (P.continuous.sub continuous_const).norm.continuousOn
    (fun t _ => norm_pos_iff.2 (sub_ne_zero.2 fun h => hPΓ t (Or.inl h)))
  obtain ⟨δe, hδe, s1, hs1, H⟩ := exists_extended_pair hc0 hp hm1 hm2 hz1 hz2 hrep hw1 hw2 hd
    (ε := η0 / 3) (by positivity)
  -- a bound for the potential near the path
  have hKc : IsCompact (closedBall c0 1 ×ˢ cthickening 1 (range P)) :=
    (isCompact_closedBall c0 1).prod ((isCompact_range P.continuous).cthickening)
  obtain ⟨B, hB⟩ := hKc.bddAbove_image continuous_green_joint.continuousOn
  set R : ℝ := Real.exp (|B| + 1) + s1 with hRdef
  have hRs1 : s1 ≤ R := by have := Real.exp_pos (|B| + 1); linarith
  -- the critical level stays below `s₁` and below `e^{s₀}`
  have hlev : Real.exp (green_function c0 0) < min s1 (Real.exp s₀) := by
    rw [hG1]; exact lt_min hs1 (Real.one_lt_exp_iff.2 hs₀)
  obtain ⟨δg, hδg, Hg⟩ := Metric.continuousAt_iff.1
    (continuous_green_zero.rexp.continuousAt (x := c0)) _ (sub_pos.2 hlev)
  have hGc : ∀ c : ℂ, ‖c - c0‖ < δg →
      Real.exp (green_function c 0) < min s1 (Real.exp s₀) := by
    intro c hc
    have := Hg (by rw [dist_eq_norm]; exact hc)
    rw [Real.dist_eq] at this
    linarith [le_abs_self (Real.exp (green_function c 0) - Real.exp (green_function c0 0))]
  -- the rays of `f_{c₀}` on the levels `[s₁, R]` stay away from the path
  have hray_cont : ∀ θ : ℝ, ContinuousOn (fun q : ℂ × ℝ => dynRay q.1 θ q.2)
      {q : ℂ × ℝ | Real.exp (green_function q.1 0) < q.2} := by
    intro θ
    refine continuousOn_dynRay.comp (f := fun q : ℂ × ℝ => (q.1, θ, q.2))
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn ?_
    intro q hq; exact hq
  have hmid : ∀ {θ : ℝ}, (θ = θ1 ∨ θ = θ2) → ∃ η1 > 0, ∀ t : 𝕀, ∀ s ∈ Icc s1 R,
      η1 ≤ ‖P t - dynRay c0 θ s‖ := by
    intro θ hθ
    have hcont : ContinuousOn (fun q : 𝕀 × ℝ => ‖P q.1 - dynRay c0 θ q.2‖)
        ((univ : Set 𝕀) ×ˢ Icc s1 R) := by
      refine ((P.continuous.comp continuous_fst).continuousOn.sub ?_).norm
      refine (hray_cont θ).comp (f := fun q : 𝕀 × ℝ => (c0, q.2))
        (continuous_const.prodMk continuous_snd).continuousOn ?_
      intro q hq
      show Real.exp (green_function c0 0) < q.2
      rw [hG1]; linarith [hq.2.1]
    have hpos : ∀ q ∈ (univ : Set 𝕀) ×ˢ Icc s1 R, 0 < ‖P q.1 - dynRay c0 θ q.2‖ := by
      rintro ⟨t, s⟩ ⟨-, hs⟩
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => hPΓ t (Or.inr ⟨Real.log s, ?_, ?_⟩))
      · exact Real.log_pos (by linarith [hs.1])
      · have hs0 : 0 < s := by linarith [hs.1]
        have h' : P t = dynRay c0 θ s := h
        rw [extRay_eq_dynRay, extRay_eq_dynRay, Real.exp_log hs0]
        rcases hθ with e | e
        · exact Or.inl (e ▸ h')
        · exact Or.inr (e ▸ h')
    obtain ⟨η1, hη1, H1⟩ := exists_pos_lower_bound (K := (univ : Set 𝕀) ×ˢ Icc s1 R)
      (isCompact_univ.prod isCompact_Icc) ⟨(0, s1), mem_univ _, left_mem_Icc.2 hRs1⟩ hcont hpos
    exact ⟨η1, hη1, fun t s hs => H1 (t, s) ⟨mem_univ _, hs⟩⟩
  obtain ⟨η1, hη1, Hm1⟩ := hmid (Or.inl rfl)
  obtain ⟨η2, hη2, Hm2⟩ := hmid (Or.inr rfl)
  set η : ℝ := min (min (η0 / 3) (min η1 η2 / 3)) 1 with hηdef
  have hη : 0 < η := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hηη0 : η ≤ η0 / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hηη1 : η ≤ η1 / 3 := (min_le_left _ _).trans ((min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
  have hηη2 : η ≤ η2 / 3 := (min_le_left _ _).trans ((min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
  have hη1 : η ≤ 1 := min_le_right _ _
  -- uniform closeness of the rays on `[s₁, R]`
  have hunif : ∀ θ : ℝ, ∃ δm > 0, ∀ c : ℂ, ‖c - c0‖ < δm → ∀ s ∈ Icc s1 R,
      ‖dynRay c θ s - dynRay c0 θ s‖ < η := by
    intro θ
    have hK : IsCompact (closedBall c0 (δg / 2) ×ˢ Icc s1 R) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have hsub : closedBall c0 (δg / 2) ×ˢ Icc s1 R ⊆
        {q : ℂ × ℝ | Real.exp (green_function q.1 0) < q.2} := by
      rintro ⟨c, s⟩ ⟨hc, hs⟩
      have := hGc c (lt_of_le_of_lt (mem_closedBall_iff_norm.1 hc) (by linarith))
      exact lt_of_lt_of_le (lt_of_lt_of_le this (min_le_left _ _)) hs.1
    have hU := hK.uniformContinuousOn_of_continuous ((hray_cont θ).mono hsub)
    rw [Metric.uniformContinuousOn_iff] at hU
    obtain ⟨δm, hδm, Hm⟩ := hU η hη
    refine ⟨min δm (δg / 2), lt_min hδm (by linarith), fun c hc s hs => ?_⟩
    have h1 : (c, s) ∈ closedBall c0 (δg / 2) ×ˢ Icc s1 R :=
      ⟨mem_closedBall_iff_norm.2 (lt_of_lt_of_le hc (min_le_right _ _)).le, hs⟩
    have h2 : (c0, s) ∈ closedBall c0 (δg / 2) ×ˢ Icc s1 R :=
      ⟨mem_closedBall_self (by linarith), hs⟩
    have := Hm _ h1 _ h2 (by
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt (lt_of_lt_of_le hc (min_le_left _ _)) hδm)
    rwa [dist_eq_norm] at this
  obtain ⟨δm1, hδm1, U1⟩ := hunif θ1
  obtain ⟨δm2, hδm2, U2⟩ := hunif θ2
  -- the end point moves continuously
  have hq : ContinuousAt (fun c : ℂ => extRay (psiU c) φ s₀) c0 := by
    have e : (fun c : ℂ => extRay (psiU c) φ s₀) = fun c => dynRay c φ (Real.exp s₀) := by
      funext c; exact extRay_eq_dynRay c φ s₀
    rw [e]
    have := (hray_cont φ).continuousAt (x := (c0, Real.exp s₀))
      ((isOpen_lt (continuous_green_zero.comp continuous_fst).rexp continuous_snd).mem_nhds
        (by show Real.exp (green_function c0 0) < Real.exp s₀
            exact lt_of_lt_of_le hlev (min_le_right _ _)))
    exact this.comp (f := fun c : ℂ => (c, Real.exp s₀)) (by fun_prop)
  obtain ⟨δq, hδq, Hq⟩ := Metric.continuousAt_iff.1 hq η hη
  set δ := min (min (min δe δg) (min δm1 δm2)) (min δq η) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδe hδg) (lt_min hδm1 hδm2)) (lt_min hδq hη)
  refine ⟨δ, hδ, fun c hc => ?_⟩
  have hce : ‖c - c0‖ < δe := lt_of_lt_of_le hc (by simp [hδdef])
  have hcg : ‖c - c0‖ < δg := lt_of_lt_of_le hc (by simp [hδdef])
  have hcm1 : ‖c - c0‖ < δm1 := lt_of_lt_of_le hc (by simp [hδdef])
  have hcm2 : ‖c - c0‖ < δm2 := lt_of_lt_of_le hc (by simp [hδdef])
  have hcq : ‖c - c0‖ < δq := lt_of_lt_of_le hc (by simp [hδdef])
  have hcη : ‖c - c0‖ < η := lt_of_lt_of_le hc (by simp [hδdef])
  have hGc' := hGc c hcg
  obtain ⟨-, E1, E2, w, hE1c, hE2c, hE1l, hE2l, hE1r, hE2r, hE1g, hE2g, hE1n, hE2n, hwn⟩ := H c hce
  refine ⟨lt_of_lt_of_le hGc' (min_le_right _ _), E1, E2, w, hE1c, hE2c, hE1l, hE2l, hE1r, hE2r,
    hE1g, hE2g, fun x hx => ?_⟩
  -- points near the path avoid the continued rays
  have havoid : ∀ y : ℂ, (∃ t : 𝕀, ‖y - P t‖ < η) → y ∉ ({w} ∪ E1 '' Ioi 1 ∪ E2 '' Ioi 1) := by
    rintro y ⟨t, hyt⟩
    have hyw0 : 2 * η0 / 3 < ‖y - w0‖ := by
      have := Hη0 t (mem_univ _)
      have h2 : ‖P t - w0‖ ≤ ‖y - P t‖ + ‖y - w0‖ := by
        calc ‖P t - w0‖ = ‖(y - w0) - (y - P t)‖ := by congr 1; ring
          _ ≤ ‖y - w0‖ + ‖y - P t‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
    have hyB : green_function c y ≤ B := by
      refine hB ⟨(c, y), ⟨mem_closedBall_iff_norm.2 (by linarith), ?_⟩, rfl⟩
      refine mem_cthickening_of_dist_le y (P t) 1 _ (mem_range_self t) ?_
      rw [dist_eq_norm]; linarith
    have hcase : ∀ {E : ℝ → ℂ} {θ : ℝ} {η' : ℝ}, (∀ s ∈ Ioc 1 s1, ‖E s - w0‖ < η0 / 3) →
        (∀ s : ℝ, Real.exp (green_function c 0) < s → E s = dynRay c θ s) →
        (∀ s : ℝ, 1 < s → green_function c (E s) = Real.log s) →
        (∀ s ∈ Icc s1 R, η' ≤ ‖P t - dynRay c0 θ s‖) → η ≤ η' / 3 →
        (∀ s ∈ Icc s1 R, ‖dynRay c θ s - dynRay c0 θ s‖ < η) → ∀ s ∈ Ioi (1 : ℝ), E s ≠ y := by
      intro E θ η' hn hr hg hm hηη' hu s hs heq
      have hs : (1 : ℝ) < s := hs
      by_cases h1 : s ≤ s1
      · have := hn s ⟨hs, h1⟩
        rw [heq] at this
        linarith
      · push Not at h1
        by_cases h2 : s ≤ R
        · have hsI : s ∈ Icc s1 R := ⟨h1.le, h2⟩
          have hE : E s = dynRay c θ s :=
            hr s (lt_trans (lt_of_lt_of_le hGc' (min_le_left _ _)) h1)
          have a1 := hm s hsI
          have a2 := hu s hsI
          rw [hE] at heq
          rw [heq] at a2
          have : ‖P t - dynRay c0 θ s‖ ≤ ‖y - P t‖ + ‖y - dynRay c0 θ s‖ := by
            calc ‖P t - dynRay c0 θ s‖ = ‖(y - dynRay c0 θ s) - (y - P t)‖ := by congr 1; ring
              _ ≤ ‖y - dynRay c0 θ s‖ + ‖y - P t‖ := norm_sub_le _ _
              _ = _ := add_comm _ _
          linarith
        · push Not at h2
          have hG := hg s hs
          rw [heq] at hG
          have h3 : |B| + 1 < Real.log s := by
            rw [Real.lt_log_iff_exp_lt (by linarith)]
            have := Real.exp_pos (|B| + 1)
            linarith
          linarith [le_abs_self B]
    rintro ((h | ⟨s, hs, h⟩) | ⟨s, hs, h⟩)
    · rw [h] at hyw0; linarith
    · exact hcase hE1n hE1r hE1g (Hm1 t) hηη1 (U1 c hcm1) s hs h
    · exact hcase hE2n hE2r hE2g (Hm2 t) hηη2 (U2 c hcm2) s hs h
  -- the path: segment, `P`, segment
  set q0 := extRay (psiU c0) φ s₀
  set qc := extRay (psiU c) φ s₀
  let P' : Path x0 q0 := ⟨P, hP0, hP1⟩
  let Q : Path x qc := ((segPath x x0).trans P').trans (segPath q0 qc)
  refine ⟨Q.toContinuousMap, Q.source, Q.target, fun u => havoid _ ?_⟩
  have hxx : ‖x0 - x‖ < η := by rw [norm_sub_rev]; exact lt_of_lt_of_le hx (by simp [hδdef])
  have hqq : ‖qc - q0‖ < η := by have := Hq (by rw [dist_eq_norm]; exact hcq); rwa [dist_eq_norm] at this
  show ∃ t : 𝕀, ‖Q u - P t‖ < η
  rcases path_trans_cases ((segPath x x0).trans P') (segPath q0 qc) u with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [hv]
    rcases path_trans_cases (segPath x x0) P' v with ⟨v', hv'⟩ | ⟨v', hv'⟩
    · rw [hv']
      refine ⟨0, ?_⟩
      have : P 0 = x0 := hP0
      rw [this]
      exact lt_of_le_of_lt (segPath_dist_right x x0 v') hxx
    · rw [hv']
      exact ⟨v', by simp [P']; exact hη⟩
  · rw [hv]
    refine ⟨1, ?_⟩
    have : P 1 = q0 := hP1
    rw [this]
    exact lt_of_le_of_lt (segPath_dist_left q0 qc v) hqq

end

end MLC.Quadratic

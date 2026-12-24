import Mlc.Research.YoccozEnergy

/-!
# Inner pieces of depth `1` stay inner

A piece of depth `1` *touches* the graph `Γ` if its closure contains a point of `Γ` of a potential `< ρ/2` (`Touch`).

* `Star.mem_or_neg_mem`, `Star.neg_not_mem`: `f^{-1}(Γ) = Γ ∪ -Γ`, and `Γ ∩ -Γ = ∅`.
* `Star.eventually_touch`: near a point of `Γ` of a potential `≤ ρ/2` all the pieces of depth `1` touch `Γ`, also for nearby parameters.
* **`Star.touch_unique`**: in one sector of `Γ` at most one piece of depth `1` touches `Γ`. If there are two, neither `Γ` nor `-Γ` separates them, and so
  their union does not (Janiszewski's theorem).
* **`AlphaPair.not_touch_of_inner`**: if the piece of depth `1` of `f_{c₀}^n(c₀)` does not touch `Γ`, the same holds for `f_x^n(x)` for all `x` in the
  parameter piece `𝒫_{n+1}`.

This is the first half of section 5 of `docs/plans/yoccoz_theorem_proof.md`, step Y4 of `docs/plans/yoccoz_theorem.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c c₀ α y : ℂ} {a b ρ : ℝ} {p : ℕ} {E : ℕ → ℝ → ℂ}

/-- The piece of depth `1` at `v` touches the graph below the potential `ρ/2`. -/
def Touch (a : ℝ) (p : ℕ) (ρ : ℝ) (c v : ℂ) : Prop :=
  ∃ g ∈ closure (jointPiece a p ρ 1 c v), g ∈ alphaGraph a p c ∧ green_function c g < ρ / 2

namespace Star

/-! ## The preimage of the graph -/

/-- `f^{-1}(Γ) ⊆ Γ ∪ -Γ`. -/
lemma mem_or_neg_mem (h : Star c a p E α) (hp : 1 ≤ p) {v : ℂ} (hv : fc c v ∈ alphaGraph a p c) :
    v ∈ alphaGraph a p c ∨ -v ∈ alphaGraph a p c := by
  rw [h.graph_eq] at hv ⊢
  have key : ∀ w ∈ starSet E α, fc c w = fc c v → v ∈ starSet E α ∨ -v ∈ starSet E α := fun w hw e => by
    rcases fc_eq_fc_iff.1 e with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw
  rcases hv with e | ⟨i, s, hs, e⟩
  · exact key α (Or.inl rfl) (by rw [h.fixed, e])
  · have hs' : 1 < Real.sqrt s := by rw [Real.lt_sqrt zero_le_one]; simpa using hs
    refine key (E (i + p - 1) (Real.sqrt s)) (Or.inr ⟨_, _, hs', rfl⟩) ?_
    rw [h.step _ _ hs', Real.sq_sqrt (by linarith), show i + p - 1 + 1 = i + p by omega, h.per i s hs, e]

/-- `Γ ∩ -Γ = ∅`. -/
lemma neg_not_mem (h : Star c a p E α) (hp : 1 ≤ p) {v : ℂ} (hv : v ∈ alphaGraph a p c) : -v ∉ alphaGraph a p c := by
  rw [h.graph_eq] at hv ⊢
  have hαE : ∀ i s, 1 < s → α ≠ -E i s := fun i s hs e => by
    have h1 := h.green i hs
    have h2 := PuzzleBase.green_fc (c := c) (-E i s)
    rw [fc_neg, PuzzleBase.green_fc, ← e, h.green_alpha, h1] at h2
    linarith [Real.log_pos hs]
  rintro (e' | ⟨j, t, ht, e'⟩) <;> rcases hv with e | ⟨i, s, hs, e⟩
  · rw [e] at e'; exact h.alpha_ne (self_eq_neg.1 e'.symm)
  · rw [e] at e'; exact hαE i s hs e'.symm
  · rw [e] at e'; exact hαE j t ht (by rw [← e', neg_neg])
  · rw [e] at e'
    -- the two rays have one image
    have hG : Real.log s = Real.log t := by
      have h1 := PuzzleBase.green_fc (c := c) (-E i s)
      rw [fc_neg, PuzzleBase.green_fc, h.green i hs, e', h.green j ht] at h1
      linarith
    have hst := Real.log_injOn_pos (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hG
    subst hst
    have h2 : E (i + 1) (s ^ 2) = E (j + 1) (s ^ 2) := by rw [← h.step i s hs, ← h.step j s hs, ← e', fc_neg]
    obtain ⟨n, hn⟩ := exists_pow_gt (one_lt_pow₀ hs two_ne_zero) (eG c)
    -- the angles agree after `n + 1` steps, so they agree
    have h3 : ∀ m, n ≤ m → ∃ k : ℤ, (2 : ℝ) ^ (i + 1 + m) * a = 2 ^ (j + 1 + m) * a + k := fun m hm => by
      have hm' : eG c < (s ^ 2) ^ 2 ^ m := hn.trans_le (pow_le_pow_right₀ (one_lt_pow₀ hs two_ne_zero).le (Nat.pow_le_pow_right two_pos hm))
      have h4 := congrArg ((fc c)^[m]) h2
      rw [h.iterate _ _ (one_lt_pow₀ hs two_ne_zero), h.iterate _ _ (one_lt_pow₀ hs two_ne_zero), h.eq _ _ hm', h.eq _ _ hm'] at h4
      exact (dynRay_eq hm' hm' h4).2
    have h5 : ∀ t, eG c < t → E i t = E j t := fun t ht => by
      have ht1 := (one_le_eG c).trans_lt ht
      obtain ⟨M, hM1, hM2⟩ : ∃ M, n ≤ M ∧ ∃ k, 1 + M = p * k := ⟨p * (n + 1) - 1, by have := Nat.le_mul_of_pos_left (n + 1) hp; omega, n + 1, by
        have := Nat.le_mul_of_pos_left (n + 1) hp; omega⟩
      obtain ⟨k, hk⟩ := hM2
      have hper : ∀ l q, E (l + p * q) t = E l t := fun l q => by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← add_assoc, h.per _ _ ht1, ih]
      obtain ⟨l, hl⟩ := h3 M hM1
      rw [← hper i k, ← hper j k, ← hk, h.eq _ _ ht, h.eq _ _ ht, ← add_assoc, ← add_assoc, hl]
      exact dynRay_add_int c _ _ ((eG_pos c).trans ht)
    -- two stars with the same angles
    have hshift : ∀ l, Star c (2 ^ l * a) p (fun m => E (l + m)) α := fun l =>
      ⟨fun m => h.cont _, fun m => h.lands _, fun m t ht => by show E (l + m) t = _; rw [h.eq _ _ ht, pow_add, mul_comm ((2 : ℝ) ^ l), mul_assoc],
        fun m t ht => h.step _ t ht, fun m t ht => by show E (l + (m + p)) t = _; rw [← add_assoc]; exact h.per _ t ht, fun m t ht => h.ne _ t ht, h.rep⟩
    have hs1 := hshift i
    have hs2 : Star c (2 ^ i * a) p (fun m => E (j + m)) α := by
      refine ⟨(hshift j).cont, (hshift j).lands, fun m t ht => ?_, (hshift j).step, (hshift j).per, (hshift j).ne, h.rep⟩
      rw [← hs1.eq m t ht]
      -- `E_{j+m} = E_{i+m}` above the critical level
      show E (j + m) t = E (i + m) t
      have ht1 := (one_le_eG c).trans_lt ht
      have h7 : ∀ m t, eG c < t → E (i + m) t = E (j + m) t := by
        intro m
        induction m with
        | zero => exact fun t ht => h5 t ht
        | succ m ih =>
          intro t ht
          have ht0 : 0 < t := (eG_pos c).trans ht
          obtain ⟨k, hk⟩ : ∃ k : ℤ, (2 : ℝ) ^ (i + m) * a = 2 ^ (j + m) * a + k := by
            have := ih t ht
            rw [h.eq _ _ ht, h.eq _ _ ht] at this
            exact (dynRay_eq ht ht this).2
          rw [h.eq _ _ ht, h.eq _ _ ht, show i + (m + 1) = i + m + 1 by omega, show j + (m + 1) = j + m + 1 by omega, pow_succ', pow_succ', mul_assoc,
            mul_assoc, hk, mul_add, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; ring]
          exact dynRay_add_int c _ _ ht0
      exact (h7 m t ht).symm
    have h8 := (hs1.unique hs2).2 0 s hs
    simp only [add_zero] at h8
    rw [← h8] at e'
    exact h.ne i s hs (self_eq_neg.1 e'.symm)

/-- The domain of depth `1` is `{G < ρ/2}` without `Γ` and `-Γ`. -/
lemma mem_domain_one_iff (h : Star c a p E α) (hp : 1 ≤ p) {v : ℂ} :
    (c, v) ∈ jointDom a p ρ 1 ↔ green_function c v < ρ / 2 ∧ v ∉ alphaGraph a p c ∧ -v ∉ alphaGraph a p c := by
  have h1 : (c, v) ∈ jointDom a p ρ 1 ↔ green_function c (fc c v) < ρ ∧ fc c v ∉ alphaGraph a p c := Iff.rfl
  rw [h1, PuzzleBase.green_fc]
  have hinv : ∀ w ∈ alphaGraph a p c, fc c w ∈ alphaGraph a p c := by rw [h.graph_eq]; exact h.inv_starSet
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨by linarith, fun h4 => h3 (hinv v h4), fun h4 => h3 (by rw [← fc_neg]; exact hinv _ h4)⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨by linarith, fun h5 => (h.mem_or_neg_mem hp h5).elim h3 h4⟩

/-! ## Near the graph all pieces touch it -/

/-- Near a point of the graph of a potential `< ρ/2` all the pieces of depth `1` touch the graph. -/
theorem eventually_touch_of_lt (h : Star c₀ a p E α) (hp : 1 ≤ p) {g : ℂ} (hg : g ∈ alphaGraph a p c₀) (hgρ : green_function c₀ g < ρ / 2) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), q ∈ jointDom a p ρ 1 → Touch a p ρ q.1 q.2 := by
  have e1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), green_function q.1 q.2 < ρ / 2 := (continuous_green_joint.tendsto (c₀, g)).eventually (gt_mem_nhds hgρ)
  have e2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), -q.2 ∉ alphaGraph a p q.1 := by
    have ht : Tendsto (fun q : ℂ × ℂ => (q.1, -q.2)) (𝓝 (c₀, g)) (𝓝 (c₀, -g)) :=
      (by fun_prop : Continuous fun q : ℂ × ℂ => (q.1, -q.2)).tendsto (c₀, g)
    exact ht.eventually (h.eventually_not_mem_graph hp (h.neg_not_mem hp hg))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and e2)
  -- the graph of a nearby parameter meets the ball
  have e3 : ∀ᶠ x in 𝓝 c₀, ∃ E' α', Star x a p E' α' ∧ ∃ g' ∈ alphaGraph a p x, dist g' g < δ := by
    have hg' := hg
    rw [h.graph_eq] at hg'
    rcases hg' with rfl | ⟨i, s, hs, rfl⟩
    · filter_upwards [h.stable hp hδ 1] with x hx
      obtain ⟨E', α', h', q1, -⟩ := hx
      exact ⟨E', α', h', α', by rw [h'.graph_eq]; exact Or.inl rfl, by rwa [dist_eq_norm]⟩
    · filter_upwards [h.stable hp hδ s] with x hx
      obtain ⟨E', α', h', -, q2⟩ := hx
      exact ⟨E', α', h', E' i s, by rw [h'.graph_eq]; exact Or.inr ⟨i, s, hs, rfl⟩, by rw [dist_eq_norm]; exact q2 i s hs le_rfl⟩
  filter_upwards [ball_mem_nhds (c₀, g) hδ, (continuous_fst.tendsto (c₀, g)).eventually e3] with ⟨x, v⟩ hq ⟨E', α', h', g', hg', hgd⟩ hv
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
  have hb : ∀ w, dist w g < δ → green_function x w < ρ / 2 ∧ -w ∉ alphaGraph a p x := fun w hw =>
    hball (x, w) (by rw [mem_ball, Prod.dist_eq]; exact max_lt hq.1 hw)
  set γ : ℝ → ℂ := fun t => AffineMap.lineMap v g' t with hγ
  have hγc : Continuous γ := AffineMap.lineMap_continuous
  have hγb : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) g < δ := fun t ht =>
    (convex_ball g δ).segment_subset hq.2 hgd (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
  have hcl : IsClosed (alphaGraph a p x) := by rw [h'.graph_eq]; exact h'.isClosed_starSet hp
  -- the first point of the segment on the graph
  set Z : Set ℝ := Icc 0 1 ∩ γ ⁻¹' alphaGraph a p x with hZ
  have hZc : IsCompact Z := isCompact_Icc.inter_right (hcl.preimage hγc)
  have hZn : Z.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by show γ 1 ∈ alphaGraph a p x; simpa [hγ] using hg'⟩
  obtain ⟨t₀, ⟨ht₀, ht₀Γ⟩, hmin⟩ := hZc.exists_isLeast hZn
  have hvΓ : v ∉ alphaGraph a p x := ((h'.mem_domain_one_iff hp).1 hv).2.1
  have ht₀0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun e => hvΓ (by
    have : γ t₀ ∈ alphaGraph a p x := ht₀Γ
    rw [← e] at this; simpa [hγ] using this)
  have hsub : γ '' Ico 0 t₀ ⊆ jointPiece a p ρ 1 x v := by
    refine (isPreconnected_Ico.image _ hγc.continuousOn).subset_connectedComponentIn ⟨0, ⟨le_rfl, ht₀0⟩, by simp [hγ]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀.2⟩
    obtain ⟨q1, q2⟩ := hb _ (hγb t ht')
    exact (h'.mem_domain_one_iff hp).2 ⟨q1, fun h1 => absurd (hmin ⟨ht', h1⟩) (not_le.2 ht.2), q2⟩
  refine ⟨γ t₀, closure_mono hsub ?_, ht₀Γ, (hb _ (hγb t₀ ht₀)).1⟩
  have h1 : t₀ ∈ closure (Ico 0 t₀) := by rw [closure_Ico ht₀0.ne]; exact ⟨ht₀0.le, le_rfl⟩
  exact image_closure_subset_closure_image hγc ⟨t₀, h1, rfl⟩

lemma touch_congr {v w : ℂ} (hw : w ∈ jointPiece a p ρ 1 c v) (ht : Touch a p ρ c w) : Touch a p ρ c v := by
  obtain ⟨g, h1, h2⟩ := ht
  have e : jointPiece a p ρ 1 c v = jointPiece a p ρ 1 c w := connectedComponentIn_eq hw
  exact ⟨g, by rw [e]; exact h1, h2⟩

/-- A ray of the domain of depth `1` stays in one piece between two levels. -/
lemma ray_piece_one (h : Star c a p E α) {φ s t : ℝ} (hφ : ¬ StarAngle a (2 * φ)) (hs : eG c < s) (ht : eG c < t) (hsρ : s < Real.exp (ρ / 2))
    (htρ : t < Real.exp (ρ / 2)) : dynRay c φ t ∈ jointPiece a p ρ 1 c (dynRay c φ s) := by
  refine (isPreconnected_uIcc.image (dynRay c φ) ((continuousOn_dynRay_level c φ).mono fun u hu => ?_)).subset_connectedComponentIn
    ⟨s, left_mem_uIcc, rfl⟩ ?_ ⟨t, right_mem_uIcc, rfl⟩
  · exact (lt_min hs ht).trans_le hu.1
  · rintro _ ⟨u, hu, rfl⟩
    have h1 : eG c < u := (lt_min hs ht).trans_le hu.1
    refine (AlphaPair.dynRay_mem_jointDom_iff ⟨E, α, h⟩ h1).2 ⟨?_, by simpa using hφ⟩
    have h2 : Real.log u < ρ / 2 := (Real.log_lt_iff_lt_exp ((eG_pos c).trans h1)).2 (hu.2.trans_lt (max_lt hsρ htρ))
    rw [pow_one]; linarith

end Star

lemma mul_paraRayPt (κ φ s : ℝ) : (κ : ℂ) * paraRayPt φ s = paraRayPt φ (κ * s) := by unfold paraRayPt; push_cast; ring

/-- The exterior coordinate of `f_c`, for all `c`. -/
def phiU (q : ℂ × ℂ) : ℂ := bottcherU q.1 (LogChoice q.1) q.2

lemma continuousAt_phiU {q : ℂ × ℂ} (hq : q.2 ∈ Uc q.1) : ContinuousAt phiU q :=
  (continuousOn_phiJoint fun c => (goodLog_choice c).1).continuousAt (isOpen_W.mem_nhds hq)

lemma norm_phiU {q : ℂ × ℂ} (hq : q.2 ∈ Uc q.1) : ‖phiU q‖ = Real.exp (green_function q.1 q.2) := by
  have h1 := log_norm_bottcherU (goodLog_choice q.1).1 hq
  have h2 : 0 < ‖phiU q‖ := (Real.exp_pos _).trans (bottcherU_mem_Omc (goodLog_choice q.1).1 hq)
  rw [← h1]; exact (Real.exp_log h2).symm

lemma phiU_dynRay {x : ℂ} {φ s : ℝ} (hs : eG x < s) : phiU (x, dynRay x φ s) = paraRayPt φ s := (psiU_mem (paraRayPt_mem_Omc hs)).2

namespace Star

/-- **Near a point of the graph of a potential `≤ ρ/2` all the pieces of depth `1` touch the graph**, for a parameter of `M`. -/
theorem eventually_touch (h : Star c₀ a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) {g : ℂ} (hg : g ∈ alphaGraph a p c₀)
    (hgρ : green_function c₀ g ≤ ρ / 2) : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), q ∈ jointDom a p ρ 1 → Touch a p ρ q.1 q.2 := by
  rcases hgρ.lt_or_eq with hlt | heq
  · exact h.eventually_touch_of_lt hp hg hlt
  -- `g` is on a ray at the level `ρ/2`: go down to the level `ρ/4` along the rays
  have hG0 : green_function c₀ 0 = 0 := (green_function_eq_zero_iff_mem_K c₀ 0).2 (zero_mem_K hc₀)
  have hG1 : eG c₀ = 1 := by unfold eG; rw [hG0, Real.exp_zero]
  have hgU : g ∈ Uc c₀ := by show green_function c₀ 0 < green_function c₀ g; rw [hG0, heq]; linarith
  set κ : ℝ := Real.exp (-(ρ / 4)) with hκ
  have hΦc : ContinuousAt phiU (c₀, g) := continuousAt_phiU hgU
  set low : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, psiU q.1 (κ * phiU q)) with hlow
  have hdom : (c₀, (κ : ℂ) * phiU (c₀, g)) ∈ Dom := by
    show Real.exp (green_function c₀ 0) < ‖(κ : ℂ) * phiU (c₀, g)‖
    rw [norm_mul, norm_phiU (q := (c₀, g)) hgU, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, heq, ← Real.exp_add, hG0]
    exact Real.exp_lt_exp.2 (by linarith)
  have hlowc : Tendsto low (𝓝 (c₀, g)) (𝓝 (low (c₀, g))) := by
    have c1 : ContinuousAt (fun q : ℂ × ℂ => (q.1, (κ : ℂ) * phiU q)) (c₀, g) := continuousAt_fst.prodMk (continuousAt_const.mul hΦc)
    have c2 : ContinuousAt (fun q : ℂ × ℂ => psiU q.1 q.2) (c₀, (κ : ℂ) * phiU (c₀, g)) := continuousOn_psiU.continuousAt (isOpen_Dom.mem_nhds hdom)
    exact continuousAt_fst.prodMk (ContinuousAt.comp (g := fun q : ℂ × ℂ => psiU q.1 q.2) (f := fun q : ℂ × ℂ => (q.1, (κ : ℂ) * phiU q)) c2 c1)
  -- the lower point is on the graph
  have hg' : (low (c₀, g)).2 ∈ alphaGraph a p c₀ ∧ green_function c₀ (low (c₀, g)).2 < ρ / 2 := by
    obtain ⟨φ, hφ⟩ := exists_dynRay_eq hgU
    set s := Real.exp (green_function c₀ g) with hs
    have hs1 : eG c₀ < s := Real.exp_lt_exp.2 hgU
    have hκs : κ * s = Real.exp (ρ / 4) := by rw [hκ, hs, heq, ← Real.exp_add]; congr 1; ring
    have hs2 : eG c₀ < κ * s := by rw [hκs, hG1]; exact Real.one_lt_exp_iff.2 (by linarith)
    have e : (low (c₀, g)).2 = dynRay c₀ φ (κ * s) := by
      show psiU c₀ (κ * phiU (c₀, g)) = psiU c₀ (paraRayPt φ (κ * s))
      rw [← mul_paraRayPt, ← phiU_dynRay hs1, hφ]
    rw [e]
    refine ⟨(h.dynRay_mem_graph hs2).2 ((h.dynRay_mem_graph hs1).1 (by rw [hφ]; exact hg)), ?_⟩
    rw [green_dynRay hs2, hκs, Real.log_exp]; linarith
  have hT := h.eventually_touch_of_lt (ρ := ρ) hp hg'.1 hg'.2
  have e1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), q.2 ∈ Uc q.1 := isOpen_W.mem_nhds hgU
  have e2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), (q.1, (κ : ℂ) * phiU q) ∈ Dom :=
    (continuousAt_fst.prodMk (continuousAt_const.mul hΦc)).eventually (isOpen_Dom.mem_nhds hdom)
  filter_upwards [hlowc.eventually hT, e1, e2, (continuous_fst.tendsto (c₀, g)).eventually (h.eventually_star hp)]
    with ⟨x, v⟩ q1 q2 q3 ⟨E', α', h'⟩ hv
  obtain ⟨φ, hφ⟩ : ∃ φ, dynRay x φ (Real.exp (green_function x v)) = v := exists_dynRay_eq q2
  set s := Real.exp (green_function x v) with hs
  have hs1 : eG x < s := Real.exp_lt_exp.2 q2
  have e : (low (x, v)).2 = dynRay x φ (κ * s) := by
    show psiU x (κ * phiU (x, v)) = psiU x (paraRayPt φ (κ * s))
    rw [← mul_paraRayPt, ← phiU_dynRay hs1, hφ]
  have hs2 : eG x < κ * s := by
    have : Real.exp (green_function x 0) < ‖(κ : ℂ) * phiU (x, v)‖ := q3
    rwa [norm_mul, norm_phiU (q := (x, v)) q2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
  have hvD := hv
  rw [← hφ] at hvD
  obtain ⟨d1, d2⟩ := (AlphaPair.dynRay_mem_jointDom_iff ⟨E', α', h'⟩ hs1).1 hvD
  rw [pow_one] at d1 d2
  have hsρ : s < Real.exp (ρ / 2) := (Real.log_lt_iff_lt_exp (Real.exp_pos _)).1 (by linarith)
  have hκ1 : κ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsρ' : κ * s < Real.exp (ρ / 2) := (mul_le_of_le_one_left (Real.exp_pos _).le hκ1).trans_lt hsρ
  have hmem := h'.ray_piece_one (ρ := ρ) d2 hs1 hs2 hsρ hsρ'
  rw [hφ, ← e] at hmem
  refine touch_congr hmem (q1 ?_)
  have : (low (x, v)).2 ∈ {w | (x, w) ∈ jointDom a p ρ 1} := connectedComponentIn_subset _ _ hmem
  exact this

/-! ## One touching piece in each sector -/

/-- **At most one piece of depth `1` in a sector touches the graph.** -/
theorem touch_unique (h : Star c a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) (hG : green_function c 0 < ρ / 2) {v q : ℂ} (hv : Touch a p ρ c v)
    (hq : Touch a p ρ c q) (hs : q ∈ (h.base hp (half_pos hρ)).piece 0 v) : q ∈ jointPiece a p ρ 1 c v := by
  obtain ⟨g₁, hg₁, hg₁Γ, hg₁ρ⟩ := hv
  obtain ⟨g₂, hg₂, hg₂Γ, hg₂ρ⟩ := hq
  have hdom : ∀ {w x : ℂ}, x ∈ jointPiece a p ρ 1 c w → green_function c x < ρ / 2 ∧ x ∉ alphaGraph a p c ∧ -x ∉ alphaGraph a p c := fun {w x} hx =>
    (h.mem_domain_one_iff hp).1 (connectedComponentIn_subset {x | (c, x) ∈ jointDom a p ρ 1} _ hx)
  have hv1 : v ∈ jointPiece a p ρ 1 c v :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 (closure_nonempty_iff.1 ⟨g₁, hg₁⟩))
  have hq1 : q ∈ jointPiece a p ρ 1 c q :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 (closure_nonempty_iff.1 ⟨g₂, hg₂⟩))
  have hcl : IsClosed (alphaGraph a p c) := by rw [h.graph_eq]; exact h.isClosed_starSet hp
  have hnegc : Continuous fun z : ℂ => -z := continuous_neg
  have hGc := continuous_green_function c
  -- the ring `T`
  set T : Set ℂ := {z | ρ / 2 ≤ green_function c z ∧ green_function c z ≤ ρ} with hT
  have hsub : ∀ {S : Set ℂ}, IsClosed S → (∀ z ∈ S, green_function c z ≤ ρ) → IsCompact S := fun {S} hS hb =>
    (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset hS fun z hz => by
      rw [mem_closedBall, dist_zero_right]; exact norm_le_of_green_le c (hb z hz)
  have hTcl : IsClosed T := (isClosed_le continuous_const hGc).inter (isClosed_le hGc continuous_const)
  have hTc : IsPreconnected T := by
    have e : T = (fun q : ℝ × ℝ => dynRay c q.1 q.2) '' (univ ×ˢ Icc (Real.exp (ρ / 2)) (Real.exp ρ)) := by
      have hlev : ∀ s, Real.exp (ρ / 2) ≤ s → eG c < s := fun s hs => (Real.exp_lt_exp.2 hG).trans_le hs
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨φ, hφ⟩ := exists_dynRay_eq (c := c) (z := z) (hG.trans_le h1)
        exact ⟨(φ, _), ⟨mem_univ _, Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩, hφ⟩
      · rintro ⟨⟨φ, s⟩, ⟨-, h1, h2⟩, rfl⟩
        show ρ / 2 ≤ green_function c (dynRay c φ s) ∧ green_function c (dynRay c φ s) ≤ ρ
        have hs0 : 0 < s := (Real.exp_pos _).trans_le h1
        rw [green_dynRay (hlev s h1)]
        exact ⟨(Real.le_log_iff_exp_le hs0).2 h1, (Real.log_le_iff_le_exp hs0).2 h2⟩
    rw [e]
    exact ((convex_univ.prod (convex_Icc _ _)).isPreconnected).image _ ((continuousOn_dynRay_snd c).mono fun q hq =>
      ⟨mem_univ _, (Real.exp_lt_exp.2 hG).trans_le hq.2.1⟩)
  set A : Set ℂ := (alphaGraph a p c ∩ {z | green_function c z ≤ ρ}) ∪ T with hA
  set B : Set ℂ := ({z | -z ∈ alphaGraph a p c} ∩ {z | green_function c z ≤ ρ}) ∪ T with hB
  have hAc : IsCompact A := (hsub (hcl.inter (isClosed_le hGc continuous_const)) fun z hz => hz.2).union (hsub hTcl fun z hz => hz.2)
  have hBc : IsCompact B := (hsub ((hcl.preimage hnegc).inter (isClosed_le hGc continuous_const)) fun z hz => hz.2).union (hsub hTcl fun z hz => hz.2)
  have hABi : A ∩ B = T := by
    ext z
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact (h.neg_not_mem hp h1.1 h2.1).elim
      · exact h2
      · exact h1
      · exact h1
    · exact fun hz => ⟨Or.inr hz, Or.inr hz⟩
  have hnT : ∀ {z}, green_function c z < ρ / 2 → z ∉ T := fun hz h' => absurd h'.1 (not_le.2 hz)
  -- `Γ` does not separate `v` from `q`
  have hsA : q ∈ connectedComponentIn Aᶜ v := by
    refine connectedComponentIn_mono v ?_ hs
    intro z hz
    rw [PuzzleBase.domain_zero] at hz
    rintro (h1 | h1)
    · exact hz.2 h1.1
    · exact hnT hz.1 h1
  -- `-Γ` does not separate them, as both pieces touch `Γ`
  have hΓc : IsPreconnected (alphaGraph a p c ∩ {z | green_function c z < ρ / 2}) := by
    refine isPreconnected_of_forall α fun z hz => ?_
    have hαG : α ∈ alphaGraph a p c ∩ {z | green_function c z < ρ / 2} := ⟨by rw [h.graph_eq]; exact Or.inl rfl, by
      show green_function c α < ρ / 2; rw [h.green_alpha]; linarith⟩
    have hz1 := hz.1
    rw [h.graph_eq] at hz1
    rcases hz1 with rfl | ⟨i, s, hs, rfl⟩
    · exact ⟨{z}, singleton_subset_iff.2 hαG, rfl, rfl, isPreconnected_singleton⟩
    refine ⟨closeAt (E i) α '' Icc 1 s, ?_, ⟨1, ⟨le_rfl, hs.le⟩, by simp [closeAt]⟩, ⟨s, ⟨hs.le, le_rfl⟩, closeAt_of_ne hs.ne'⟩,
      isPreconnected_Icc.image _ ((continuousOn_closeAt (h.cont i) (h.lands i)).mono Icc_subset_Ici_self)⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with e | ht1
    · rw [← e, show closeAt (E i) α 1 = α by simp [closeAt]]; exact hαG
    · rw [closeAt_of_ne ht1.ne', h.graph_eq]
      refine ⟨Or.inr ⟨i, t, ht1, rfl⟩, ?_⟩
      have h1 : green_function c (E i s) < ρ / 2 := hz.2
      show green_function c (E i t) < ρ / 2
      rw [h.green i hs] at h1
      rw [h.green i ht1]
      exact (Real.log_le_log (by linarith) ht.2).trans_lt h1
  have hpiece : ∀ {w g}, g ∈ closure (jointPiece a p ρ 1 c w) → IsPreconnected (insert g (jointPiece a p ρ 1 c w)) := fun {w g} hg =>
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hg subset_closure)
  have hSc : IsPreconnected (insert g₁ (jointPiece a p ρ 1 c v) ∪ (alphaGraph a p c ∩ {z | green_function c z < ρ / 2}) ∪ insert g₂ (jointPiece a p ρ 1 c q)) :=
    IsPreconnected.union g₂ (Or.inr ⟨hg₂Γ, hg₂ρ⟩) (mem_insert _ _)
      (IsPreconnected.union g₁ (mem_insert _ _) ⟨hg₁Γ, hg₁ρ⟩ (hpiece hg₁) hΓc) (hpiece hg₂)
  have hΓB : ∀ z ∈ alphaGraph a p c, green_function c z < ρ / 2 → z ∉ B := by
    rintro z h1 h2 (h3 | h3)
    · exact h.neg_not_mem hp h1 h3.1
    · exact hnT h2 h3
  have hPB : ∀ {w z}, z ∈ jointPiece a p ρ 1 c w → z ∉ B := by
    rintro w z hz (h3 | h3)
    · exact (hdom hz).2.2 h3.1
    · exact hnT (hdom hz).1 h3
  have hsB : q ∈ connectedComponentIn Bᶜ v := by
    refine hSc.subset_connectedComponentIn (Or.inl (Or.inl (mem_insert_of_mem _ hv1))) ?_ (Or.inr (mem_insert_of_mem _ hq1))
    rintro z (((rfl | hz) | hz) | (rfl | hz))
    · exact hΓB _ hg₁Γ hg₁ρ
    · exact hPB hz
    · exact hΓB z hz.1 hz.2
    · exact hΓB _ hg₂Γ hg₂ρ
    · exact hPB hz
  have hnA : ∀ {w z}, z ∈ jointPiece a p ρ 1 c w → z ∉ A := by
    rintro w z hz (h3 | h3)
    · exact (hdom hz).2.1 h3.1
    · exact hnT (hdom hz).1 h3
  have hJ := MLC.Foundations.Wind.janiszewski hAc hBc (by rw [hABi]; exact hTc) (hnA hv1) (hPB hv1) (hnA hq1) (hPB hq1) hsA hsB
  -- the component is below the level `ρ/2`
  have hvAB : v ∈ (A ∪ B)ᶜ := fun h' => h'.elim (hnA hv1) (hPB hv1)
  set C := connectedComponentIn (A ∪ B)ᶜ v with hC
  have hCl : C ⊆ {z | green_function c z < ρ / 2} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_lt hGc continuous_const) (isOpen_lt continuous_const hGc)
      (disjoint_left.2 fun z (h1 : green_function c z < ρ / 2) (h2 : ρ < green_function c z) => by linarith) (fun z hz => ?_)
      ⟨v, mem_connectedComponentIn hvAB, (hdom hv1).1⟩
    by_contra hno
    rw [mem_union, not_or] at hno
    exact connectedComponentIn_subset _ _ hz (Or.inl (Or.inr ⟨not_lt.1 hno.1, not_lt.1 hno.2⟩))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hvAB) (fun z hz => ?_) hJ
  have h1 : green_function c z < ρ / 2 := hCl hz
  have h2 := connectedComponentIn_subset _ _ hz
  exact (h.mem_domain_one_iff hp).2 ⟨h1, fun h3 => h2 (Or.inl (Or.inl ⟨h3, by show green_function c z ≤ ρ; linarith⟩)),
    fun h3 => h2 (Or.inr (Or.inl ⟨h3, by show green_function c z ≤ ρ; linarith⟩))⟩

end Star

/-! ## The angles next to the star -/

/-- The angles of the star are finitely many in a bounded interval. -/
lemma finite_starAngle {m : ℤ} (hp : 1 ≤ p) (hm : (2 : ℝ) ^ p * a = a + m) (x z : ℝ) : {φ | StarAngle a φ ∧ x ≤ φ ∧ φ ≤ z}.Finite := by
  have hred : ∀ i : ℕ, ∃ j < p, ∃ k : ℤ, (2 : ℝ) ^ i * a = 2 ^ j * a + k := by
    intro i
    induction i with
    | zero => exact ⟨0, hp, 0, by simp⟩
    | succ i ih =>
      obtain ⟨j, hj, k, hk⟩ := ih
      by_cases h1 : j + 1 < p
      · exact ⟨j + 1, h1, 2 * k, by rw [pow_succ', mul_assoc, hk, pow_succ']; push_cast; ring⟩
      · obtain rfl : p = j + 1 := by omega
        refine ⟨0, hp, m + 2 * k, ?_⟩
        rw [pow_succ', mul_assoc, hk]
        rw [pow_succ', mul_assoc] at hm
        push_cast; linear_combination hm
  refine ((Finset.range p).finite_toSet.biUnion (t := fun j => (fun k : ℤ => (2 : ℝ) ^ j * a + k) '' Icc ⌈x - 2 ^ j * a⌉ ⌊z - 2 ^ j * a⌋)
    fun j _ => (finite_Icc _ _).image _).subset ?_
  rintro φ ⟨⟨i, k, rfl⟩, h1, h2⟩
  obtain ⟨j, hj, l, hl⟩ := hred i
  refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) ⟨l + k, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

/-- An angle next to the star, in the sector of `θ`. -/
lemma exists_near_angle {m : ℤ} (hp : 1 ≤ p) (hm : (2 : ℝ) ^ p * a = a + m) {θ : ℝ} (hθ : ¬ StarAngle a θ) :
    ∃ θ₀ η, StarAngle a θ₀ ∧ θ₀ < η ∧ η ≤ θ ∧ (∀ x, θ₀ < x → x ≤ θ → ¬ StarAngle a x) ∧ ∀ x, θ₀ < x → x ≤ η → ¬ StarAngle a (2 * x) := by
  have hF := finite_starAngle hp hm (θ - 1) θ
  have hne : {φ | StarAngle a φ ∧ θ - 1 ≤ φ ∧ φ ≤ θ}.Nonempty :=
    ⟨a + ⌊θ - a⌋, ⟨0, ⌊θ - a⌋, by simp⟩, by linarith [Int.lt_floor_add_one (θ - a)], by linarith [Int.floor_le (θ - a)]⟩
  obtain ⟨θ₀, ⟨h0, h1, h2⟩, hmax⟩ := hF.exists_maximal hne
  have hlt : θ₀ < θ := lt_of_le_of_ne h2 fun e => hθ (e ▸ h0)
  have hgap : ∀ x, θ₀ < x → x ≤ θ → ¬ StarAngle a x := fun x h3 h4 h5 => absurd (hmax ⟨h5, by linarith, h4⟩ h3.le) (not_le.2 h3)
  have hF2 : ({x | StarAngle a (2 * x) ∧ θ₀ ≤ x ∧ x ≤ θ} \ {θ₀}).Finite := by
    refine Finite.sdiff (((finite_starAngle hp hm (2 * θ₀) (2 * θ)).preimage (f := fun x : ℝ => 2 * x) fun x _ y _ e => by
      have : 2 * x = 2 * y := e; linarith).subset ?_)
    rintro x ⟨h3, h4, h5⟩
    exact ⟨h3, by show 2 * θ₀ ≤ 2 * x; linarith, by show 2 * x ≤ 2 * θ; linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF2.isClosed.isOpen_compl θ₀ (fun h => h.2 rfl)
  refine ⟨θ₀, θ₀ + min (ε / 2) (θ - θ₀), h0, ?_, by linarith [min_le_right (ε / 2) (θ - θ₀)], hgap, fun x h3 h4 h5 => ?_⟩
  · linarith [lt_min (half_pos hε) (sub_pos.2 hlt)]
  · have h6 := min_le_left (ε / 2) (θ - θ₀)
    have h7 := min_le_right (ε / 2) (θ - θ₀)
    exact hball (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith) ⟨⟨h5, h3.le, by linarith⟩, h3.ne'⟩

/-- A ray next to the star touches the graph. -/
lemma Star.touch_of_near (h : Star c a p E α) {θ₀ η s : ℝ} (h0 : StarAngle a θ₀) (h1 : θ₀ < η)
    (h2 : ∀ x, θ₀ < x → x ≤ η → ¬ StarAngle a (2 * x)) (hs : eG c < s) (hsρ : s < Real.exp (ρ / 2)) : Touch a p ρ c (dynRay c η s) := by
  have hlog : Real.log s < ρ / 2 := (Real.log_lt_iff_lt_exp ((eG_pos c).trans hs)).2 hsρ
  have hcont : Continuous fun φ : ℝ => dynRay c φ s :=
    (continuousOn_dynRay_snd c).comp_continuous (f := fun φ : ℝ => (φ, s)) (by fun_prop) fun φ => ⟨mem_univ _, hs⟩
  have hsub : (fun φ => dynRay c φ s) '' Ioc θ₀ η ⊆ jointPiece a p ρ 1 c (dynRay c η s) := by
    refine (isPreconnected_Ioc.image _ hcont.continuousOn).subset_connectedComponentIn ⟨η, ⟨h1, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (AlphaPair.dynRay_mem_jointDom_iff ⟨E, α, h⟩ hs).2 ⟨by rw [pow_one]; linarith, by simpa using h2 x hx.1 hx.2⟩
  refine ⟨dynRay c θ₀ s, closure_mono hsub ?_, (h.dynRay_mem_graph hs).2 h0, by rw [green_dynRay hs]; exact hlog⟩
  exact image_closure_subset_closure_image hcont ⟨θ₀, by rw [closure_Ioc h1.ne]; exact ⟨le_rfl, h1.le⟩, rfl⟩

lemma critF_mem_jointDom {x : ℂ} {N k : ℕ} : (x, critF k x) ∈ jointDom a p ρ N ↔ (x, x) ∈ jointDom a p ρ (N + k) := by
  unfold jointDom critF
  simp only [mem_ofPred_eq]
  rw [Function.iterate_add_apply]

/-- **An inner piece stays inner over the parameter piece.** -/
theorem AlphaPair.not_touch_of_inner (H : AlphaPair a b p y) (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) (hρ : 0 < ρ)
    (hc₀ : c₀ ∈ MandelbrotSet) {n : ℕ} (h0 : ¬ Touch a p ρ c₀ (critF n c₀)) {x : ℂ} (hx : x ∈ paraPiece a p ρ (wake a b y) (n + 1) c₀) :
    ¬ Touch a p ρ x (critF n x) := by
  have hp := H.pair.hp
  obtain ⟨m, hm⟩ := H.per
  set Pn := paraPiece a p ρ (wake a b y) (n + 1) c₀ with hPP
  have hPPc : IsPreconnected Pn := isPreconnected_connectedComponentIn
  have hsub : ∀ z ∈ Pn, z ∈ wake a b y ∧ (z, z) ∈ jointDom a p ρ (n + 1) := fun z hz => connectedComponentIn_subset _ _ hz
  have hc₀Pn : c₀ ∈ Pn := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩)
  have h1D : ∀ z ∈ Pn, (z, critF n z) ∈ jointDom a p ρ 1 := fun z hz => critF_mem_jointDom.2 (by rw [add_comm]; exact (hsub z hz).2)
  have hv1 : ∀ z ∈ Pn, (z, z) ∈ jointDom a p ρ 1 := fun z hz => by
    obtain ⟨E, α, h⟩ := hstar z (hsub z hz).1
    have key : ∀ k, (z, z) ∈ jointDom a p ρ (k + 1) → (z, z) ∈ jointDom a p ρ 1 := fun k => by
      induction k with
      | zero => exact id
      | succ k ih => exact fun h' => ih (h.mem_of_succ hp hρ h')
    exact key n (hsub z hz).2
  -- a fixed level
  set s := Real.exp (ρ / 3) with hs
  have hsG : ∀ z ∈ Pn, eG z < s ∧ green_function z 0 < ρ / 2 := fun z hz => by
    have h1 : green_function z (fc z z) < ρ := (hv1 z hz).1
    have h2 := PuzzleBase.green_fc (c := z) 0
    rw [fc_zero_eq] at h2
    rw [PuzzleBase.green_fc] at h1
    exact ⟨Real.exp_lt_exp.2 (by linarith), by linarith⟩
  have hsρ : s < Real.exp (ρ / 2) := Real.exp_lt_exp.2 (by linarith)
  have hslog : Real.log s = ρ / 3 := by rw [hs, Real.log_exp]
  have hrayD : ∀ {φ}, ¬ StarAngle a (2 * φ) → ∀ z ∈ Pn, (z, dynRay z φ s) ∈ jointDom a p ρ 1 := fun hφ z hz =>
    (dynRay_mem_jointDom_iff (hstar z (hsub z hz).1) (hsG z hz).1).2 ⟨by rw [pow_one, hslog]; linarith, by simpa using hφ⟩
  -- relations of moving points are constant over `Pn`
  have hconst : ∀ f g : ℂ → ℂ, (∀ z ∈ Pn, ContinuousAt f z) → (∀ z ∈ Pn, ContinuousAt g z) → (∀ z ∈ Pn, (z, f z) ∈ jointDom a p ρ 1) →
      (∀ z ∈ Pn, (z, g z) ∈ jointDom a p ρ 1) → ∀ z ∈ Pn, g z ∈ jointPiece a p ρ 1 z (f z) → ∀ w ∈ Pn, g w ∈ jointPiece a p ρ 1 w (f w) := by
    intro f g hf hg hfD hgD z hz hgz
    refine PairAngles.forall_of_locally_constant hPPc (S := fun z => g z ∈ jointPiece a p ρ 1 z (f z)) (fun w hw => ?_) hz hgz
    obtain ⟨E, α, h⟩ := hstar w (hsub w hw).1
    have ht : Tendsto (fun z => (z, f z, g z)) (𝓝 w) (𝓝 (w, f w, g w)) := continuousAt_id.prodMk ((hf w hw).prodMk (hg w hw))
    by_cases hS : g w ∈ jointPiece a p ρ 1 w (f w)
    · filter_upwards [ht.eventually (h.eventually_mem_piece hp hρ hS)] with z hz using ⟨fun _ => hS, fun _ => hz⟩
    · filter_upwards [ht.eventually (h.eventually_not_mem_piece hp hρ (hv1 w hw) (hfD w hw) (hgD w hw) hS)] with z hz
      exact ⟨fun h' => (hz h').elim, fun h' => (hS h').elim⟩
  have hFc : ∀ z ∈ Pn, ContinuousAt (critF n) z := fun z _ => (differentiable_critF n z).continuousAt
  have hRc : ∀ φ, ∀ z ∈ Pn, ContinuousAt (fun z => dynRay z φ s) z := fun φ z hz => continuousAt_dynRay_param (hsG z hz).1
  -- an angle of the piece at `c₀`
  obtain ⟨θ, hθ, hθP⟩ : ∃ θ, ¬ StarAngle a (2 * θ) ∧ dynRay c₀ θ s ∈ jointPiece a p ρ 1 c₀ (critF n c₀) := by
    obtain ⟨E, α, h⟩ := hstar c₀ (hsub c₀ hc₀Pn).1
    set B := h.base hp hρ with hB
    have hu : critF n c₀ ∈ B.domain 1 := h1D c₀ hc₀Pn
    have hfu : fc c₀ (critF n c₀) ∈ B.domain 0 := by rw [B.domain_succ] at hu; exact hu
    have hG0 : green_function c₀ 0 = 0 := (green_function_eq_zero_iff_mem_K c₀ 0).2 (zero_mem_K hc₀)
    obtain ⟨φ, t, ht, -, -, hmem⟩ := h.exists_ray_point hp hρ (by rw [hG0]; exact hρ) hfu
    rw [← B.image_piece_succ hu] at hmem
    obtain ⟨w, hw, e⟩ := hmem
    have hwG : green_function c₀ 0 < green_function c₀ w := by
      have h1 := PuzzleBase.green_fc (c := c₀) w
      rw [e, green_dynRay ht] at h1
      have h2 := Real.log_pos ((one_le_eG c₀).trans_lt ht)
      rw [hG0]; linarith
    obtain ⟨θ, hθ⟩ := exists_dynRay_eq hwG
    have ht' : eG c₀ < Real.exp (green_function c₀ w) := Real.exp_lt_exp.2 hwG
    have hwD : (c₀, dynRay c₀ θ (Real.exp (green_function c₀ w))) ∈ jointDom a p ρ 1 := by rw [hθ]; exact B.piece_subset_domain _ _ hw
    obtain ⟨d1, d2⟩ := (dynRay_mem_jointDom_iff ⟨E, α, h⟩ ht').1 hwD
    rw [pow_one] at d1 d2
    refine ⟨θ, d2, ?_⟩
    have h3 := h.ray_piece_one (ρ := ρ) d2 ht' (hsG c₀ hc₀Pn).1 ((Real.log_lt_iff_lt_exp (Real.exp_pos _)).1 (by linarith)) hsρ
    rw [hθ] at h3
    have e2 : jointPiece a p ρ 1 c₀ w = jointPiece a p ρ 1 c₀ (critF n c₀) := (connectedComponentIn_eq hw).symm
    rwa [e2] at h3
  have hθ' : ¬ StarAngle a θ := by
    rintro ⟨i, k, rfl⟩
    exact hθ ⟨i + 1, 2 * k, by push_cast; ring⟩
  obtain ⟨θ₀, η, a0, a1, a2, a3, a4⟩ := exists_near_angle hp hm hθ'
  intro ht
  -- at `x` the piece of `θ` touches, so it is the piece of `η`
  obtain ⟨E, α, h⟩ := hstar x (hsub x hx).1
  have hθx := hconst (critF n) (fun z => dynRay z θ s) hFc (hRc θ) h1D (hrayD hθ) c₀ hc₀Pn hθP x hx
  have hθx' : critF n x ∈ jointPiece a p ρ 1 x (dynRay x θ s) := by
    have e : jointPiece a p ρ 1 x (critF n x) = jointPiece a p ρ 1 x (dynRay x θ s) := connectedComponentIn_eq hθx
    rw [← e]; exact mem_connectedComponentIn (h1D x hx)
  have hηx : dynRay x η s ∈ jointPiece a p ρ 1 x (dynRay x θ s) := by
    refine h.touch_unique hp hρ (hsG x hx).2 (Star.touch_congr hθx' ht) (h.touch_of_near a0 a1 a4 (hsG x hx).1 hsρ) ?_
    refine h.sector_piece hp (half_pos hρ) (fun z hz => ?_) (hsG x hx).1 hsρ (hsG x hx).1 hsρ
    rw [uIcc_of_ge a2] at hz
    exact a3 z (a1.trans_le hz.1) hz.2
  -- so it is the piece of `η` at `c₀`, which touches
  have hη : ¬ StarAngle a (2 * η) := a4 η a1 le_rfl
  have hη₀ := hconst (fun z => dynRay z θ s) (fun z => dynRay z η s) (hRc θ) (hRc η) (hrayD hθ) (hrayD hη) x hx hηx c₀ hc₀Pn
  obtain ⟨E₀, α₀, h₀⟩ := hstar c₀ (hsub c₀ hc₀Pn).1
  exact h0 (Star.touch_congr hθP (Star.touch_congr hη₀ (h₀.touch_of_near a0 a1 a4 (hsG c₀ hc₀Pn).1 hsρ)))

end

end MLC.Quadratic

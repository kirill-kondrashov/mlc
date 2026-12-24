import Mlc.Research.YoccozDepth

/-!
# A puzzle over a family of graphs

The proof of the theorem of Yoccoz in the parameter plane uses few properties of the graph `Γ_c` of the puzzle. `GraphFamily W Γ Θ` collects them, for the
parameters `c` of an open set `W`: `Γ_c` is closed, also jointly in `c` and the point; it is invariant; above the critical level it is a union of rays with
the angles `Θ`; every piece of depth `0` has a point above the critical level; and the relation "in one piece of depth `0`" of two rays does not depend on
the parameter. The star at the fixed point `α` is an example (`YoccozJoint.lean`), and so are the rays at finitely many repelling cycles
(`RaySystemFamily.lean`).

`famDom Γ ρ n` is the set `𝒯_n` of the `(c, z)` with `f_c^n(z)` in `{G_c < ρ} ∖ Γ_c`. `famPiece` is the piece of depth `n` of `f_c`.

* `GraphFamily.mem_famDom_eventually`: `𝒯_n` is open at the parameters of `W`.
* `GraphFamily.mem_piece_eventually`: if `y`, `z` are in one piece of depth `n` for `c₀`, the same holds for nearby `c`, `y`, `z`.
* `GraphFamily.value_mem_piece`: if `z` and `-z` are in one piece of depth `n + 1`, then `c` is in the image piece.
* **`GraphFamily.not_mem_piece_eventually`**: if `y`, `z` are in **different** pieces of depth `n` for `c₀`, and the critical value is in the domain of
  depth `n`, the same holds for nearby `c`, `y`, `z`.

The last statement is proved by induction on the depth. It replaces the argument with finitely many stars of preimages of `α` in section 3 of
`docs/plans/yoccoz_theorem_proof.md`: no such star is used, and no separation theorem at a depth `n ≥ 1`.

Step Y3 of `docs/plans/yoccoz_theorem.md` and step R4 of `docs/plans/finitely_renormalizable.md`. No source was used for the induction.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} {c c₀ : ℂ} {ρ : ℝ}

/-- **The set `𝒯_n`** of the parameters with a point of the domain of depth `n`. -/
def famDom (Γ : ℂ → Set ℂ) (ρ : ℝ) (n : ℕ) : Set (ℂ × ℂ) :=
  {q | green_function q.1 ((fc q.1)^[n] q.2) < ρ ∧ (fc q.1)^[n] q.2 ∉ Γ q.1}

/-- The piece of depth `n` of `f_c` at `z`. -/
def famPiece (Γ : ℂ → Set ℂ) (ρ : ℝ) (n : ℕ) (c z : ℂ) : Set ℂ := connectedComponentIn {w | (c, w) ∈ famDom Γ ρ n} z

/-- **A family of graphs** over the open set `W` of parameters; `Θ` are the angles of its rays. -/
structure GraphFamily (W : Set ℂ) (Γ : ℂ → Set ℂ) (Θ : ℝ → Prop) : Prop where
  isOpen : IsOpen W
  closed : ∀ c ∈ W, IsClosed (Γ c)
  inv : ∀ c ∈ W, ∀ z ∈ Γ c, fc c z ∈ Γ c
  joint : ∀ c ∈ W, ∀ z ∉ Γ c, ∀ᶠ q : ℂ × ℂ in 𝓝 (c, z), q.2 ∉ Γ q.1
  ray : ∀ c ∈ W, ∀ φ s, eG c < s → (dynRay c φ s ∈ Γ c ↔ Θ φ)
  point : ∀ c ∈ W, ∀ ρ, 0 < ρ → green_function c 0 < ρ → ∀ y, (c, y) ∈ famDom Γ ρ 0 →
    ∃ φ s, eG c < s ∧ s < Real.exp ρ ∧ ¬ Θ φ ∧ dynRay c φ s ∈ famPiece Γ ρ 0 c y
  same : ∀ c ∈ W, ∀ c' ∈ W, ∀ ρ, 0 < ρ → ∀ φ φ' s s', ¬ Θ φ → ¬ Θ φ' → eG c < s → eG c' < s → s < Real.exp ρ → eG c < s' → eG c' < s' →
    s' < Real.exp ρ → dynRay c φ' s' ∈ famPiece Γ ρ 0 c (dynRay c φ s) → dynRay c' φ' s' ∈ famPiece Γ ρ 0 c' (dynRay c' φ s)

namespace GraphFamily

/-- A family over a smaller open set. -/
lemma mono (F : GraphFamily W Γ Θ) {U : Set ℂ} (hU : IsOpen U) (h : U ⊆ W) : GraphFamily U Γ Θ :=
  ⟨hU, fun c hc => F.closed c (h hc), fun c hc => F.inv c (h hc), fun c hc => F.joint c (h hc), fun c hc => F.ray c (h hc), fun c hc => F.point c (h hc),
    fun c hc c' hc' => F.same c (h hc) c' (h hc')⟩

/-- **The puzzle base** of a graph of the family. -/
def base (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) : PuzzleBase c where
  Γ := Γ c
  ρ := ρ
  ρ_pos := hρ
  closed := F.closed c hc
  inv := F.inv c hc

/-- **`𝒯_n` is open** at the parameters with a star. -/
theorem mem_famDom_eventually (F : GraphFamily W Γ Θ) (hc₀ : c₀ ∈ W) {n : ℕ} {z₀ : ℂ} (hz : (c₀, z₀) ∈ famDom Γ ρ n) :
    ∀ᶠ q in 𝓝 (c₀, z₀), q ∈ famDom Γ ρ n := by
  have hc : Continuous fun q : ℂ × ℂ => (fc q.1)^[n] q.2 := continuous_iterate_joint n
  have h1 := (continuous_green_joint.comp (continuous_fst.prodMk hc)).tendsto (c₀, z₀) |>.eventually (gt_mem_nhds hz.1)
  have h2 := ((continuous_fst.prodMk hc).tendsto (c₀, z₀)).eventually (F.joint c₀ hc₀ _ hz.2)
  filter_upwards [h1, h2] with q q1 q2 using ⟨q1, q2⟩

/-- **Two points of one piece stay in one piece.** -/
theorem mem_piece_eventually (F : GraphFamily W Γ Θ) (hc₀ : c₀ ∈ W) (hρ : 0 < ρ) {n : ℕ} {y z : ℂ} (hz : z ∈ famPiece Γ ρ n c₀ y) :
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), q.2.2 ∈ famPiece Γ ρ n q.1 q.2.1 := by
  set B := F.base hc₀ hρ
  have hy : y ∈ B.domain n := connectedComponentIn_nonempty_iff.1 ⟨_, hz⟩
  have hzD : z ∈ B.domain n := B.piece_subset_domain n y hz
  have hpc : IsPathConnected (B.piece n y) :=
    (B.isOpen_piece n _).isConnected_iff_isPathConnected.1 ⟨⟨_, hz⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (B.mem_piece_self hy) _ hz
  have hball : ∀ w, w ∈ B.domain n → ∃ ε > 0, ∀ c w', dist c c₀ < ε → dist w' w < ε → (c, w') ∈ famDom Γ ρ n := fun w hw => by
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1 (F.mem_famDom_eventually hc₀ (ρ := ρ) (n := n) (z₀ := w) hw)
    exact ⟨ε, hε, fun c w' h1 h2 => H (c, w') (by rw [mem_ball, Prod.dist_eq]; exact max_lt h1 h2)⟩
  obtain ⟨ε₁, hε₁, H₁⟩ := hball y hy
  obtain ⟨ε₂, hε₂, H₂⟩ := hball z hzD
  have hpath : ∀ᶠ c in 𝓝 c₀, ∀ t ∈ (univ : Set 𝕀), (c, γ t) ∈ famDom Γ ρ n := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun q : ℂ × 𝕀 => (q.1, γ q.2) := by fun_prop
    exact (hc.tendsto (c₀, t)).eventually (F.mem_famDom_eventually hc₀ (B.piece_subset_domain n y (hγ t)))
  have e1 : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), dist q.1 c₀ < min ε₁ ε₂ :=
    (continuous_fst.tendsto (c₀, y, z)).eventually (ball_mem_nhds c₀ (lt_min hε₁ hε₂))
  have e2 : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), dist q.2.1 y < ε₁ :=
    ((continuous_fst.comp continuous_snd).tendsto (c₀, y, z)).eventually (ball_mem_nhds y hε₁)
  have e3 : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), dist q.2.2 z < ε₂ :=
    ((continuous_snd.comp continuous_snd).tendsto (c₀, y, z)).eventually (ball_mem_nhds z hε₂)
  filter_upwards [e1, e2, e3, (continuous_fst.tendsto (c₀, y, z)).eventually hpath] with ⟨c, y', z'⟩ q1 q2 q3 q4
  rw [lt_min_iff] at q1
  have hR : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hU : IsPreconnected (ball y ε₁ ∪ range γ ∪ ball z ε₂) :=
    IsPreconnected.union z (Or.inr ⟨1, γ.target⟩) (mem_ball_self hε₂)
      (IsPreconnected.union y (mem_ball_self hε₁) ⟨0, γ.source⟩ isPreconnected_ball hR) isPreconnected_ball
  refine hU.subset_connectedComponentIn (Or.inl (Or.inl q2)) ?_ (Or.inr q3)
  rintro w ((hw | ⟨t, rfl⟩) | hw)
  · exact H₁ c w q1.1 hw
  · exact q4 t (mem_univ _)
  · exact H₂ c w q1.2 hw

/-- The critical value has at least the potential of the critical point. -/
lemma green_zero_lt (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) {n : ℕ} (hcn : (c, c) ∈ famDom Γ ρ n) : green_function c 0 < ρ := by
  have h1 := (F.base hc hρ).green_lt_of_mem_domain (n := n) (x := c) hcn
  have h2 := PuzzleBase.green_fc (c := c) 0
  rw [fc_zero_eq] at h2
  have h3 : ρ / 2 ^ n ≤ ρ := div_le_self hρ.le (one_le_pow₀ (by norm_num))
  have h4 : green_function c c < ρ / 2 ^ n := h1
  linarith [green_function_nonneg c 0]

lemma mem_of_succ (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) {n : ℕ} {z : ℂ} (hz : (c, z) ∈ famDom Γ ρ (n + 1)) :
    (c, z) ∈ famDom Γ ρ n := (F.base hc hρ).domain_succ_subset n hz

/-- **A symmetric piece contains the critical point.** If `z` and `-z` are in one piece of depth `n + 1`, the critical value is in the image piece. -/
theorem value_mem_piece (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) {n : ℕ} (hcn : (c, c) ∈ famDom Γ ρ n) {z : ℂ}
    (hz : -z ∈ famPiece Γ ρ (n + 1) c z) : c ∈ famPiece Γ ρ n c (fc c z) := by
  set B := F.base hc hρ with hB
  have hzD : z ∈ B.domain (n + 1) := connectedComponentIn_nonempty_iff.1 ⟨_, hz⟩
  have hcD : c ∈ B.domain n := hcn
  by_contra hcP
  have hfzD : fc c z ∈ B.domain n := by rwa [B.domain_succ] at hzD
  have hdis : Disjoint (B.piece n c) (B.piece n (fc c z)) := by
    rw [disjoint_left]
    intro x h1 h2
    refine hcP ?_
    show c ∈ B.piece n (fc c z)
    rw [← B.piece_eq_of_mem h2, B.piece_eq_of_mem h1]
    exact B.mem_piece_self hcD
  -- a point of the piece of `c` above the critical level
  obtain ⟨x, hxP, hxG⟩ : ∃ x ∈ B.piece n c, green_function c 0 < green_function c x := by
    by_cases hcM : c ∈ MandelbrotSet
    · have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hcM)
      obtain ⟨φ, s, hs, -, -, hmem⟩ := F.point c hc ρ hρ (by rw [hG0]; exact hρ) ((fc c)^[n] c) hcD
      have hmem : dynRay c φ s ∈ B.piece 0 ((fc c)^[n] c) := hmem
      rw [← B.image_piece_iterate hcD] at hmem
      obtain ⟨x, hx, e⟩ := hmem
      refine ⟨x, hx, ?_⟩
      have h1 := PuzzleBase.green_iterate (c := c) n x
      rw [e, green_dynRay hs] at h1
      have h2 := Real.log_pos ((one_le_eG c).trans_lt hs)
      rw [h1] at h2
      rw [hG0]
      exact (mul_pos_iff_of_pos_left (by positivity)).1 h2
    · refine ⟨c, B.mem_piece_self hcD, ?_⟩
      have h2 := PuzzleBase.green_fc (c := c) 0
      rw [fc_zero_eq] at h2
      have h3 : 0 < green_function c 0 := lt_of_le_of_ne (green_function_nonneg c 0) fun e =>
        hcM ((green_function_eq_zero_iff_mem_K c 0).1 e.symm)
      linarith
  obtain ⟨φ, hφ⟩ := exists_dynRay_eq hxG
  set s := Real.exp (green_function c x) with hs
  have hsG : eG c < s := Real.exp_lt_exp.2 hxG
  have hs1 : 1 < s := (one_le_eG c).trans_lt hsG
  have hbig : ∀ t, s ≤ t → eG c < t ^ 2 ^ n := fun t ht =>
    (hsG.trans_le ht).trans_le (le_self_pow₀ (by linarith) (by positivity))
  have hoff : ¬ Θ (2 ^ n * φ) := fun hS => by
    have h1 := (B.piece_subset_domain n c hxP).2
    rw [← hφ, iterate_dynRay c n _ _ hsG] at h1
    exact h1 ((F.ray c hc _ _ (hbig s le_rfl)).2 hS)
  -- the ray from `x` to infinity
  set L := dynRay c φ '' Ici s with hL
  have hLcont : ContinuousOn (dynRay c φ) (Ici s) := (continuousOn_dynRay_level c φ).mono fun t ht => hsG.trans_le ht
  have hLc : IsPreconnected L := isPreconnected_Ici.image _ hLcont
  have hLP : ∀ w ∈ L, w ∉ B.piece n (fc c z) := by
    rintro _ ⟨t, ht, rfl⟩ hw
    have hst : s ≤ t := ht
    have hwD := B.piece_subset_domain n _ hw
    have hseg : dynRay c φ '' Icc s t ⊆ B.domain n := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, fun hm => hoff ?_⟩
      · have h1 : green_function c ((fc c)^[n] (dynRay c φ t)) < ρ := hwD.1
        show green_function c ((fc c)^[n] (dynRay c φ u)) < ρ
        rw [PuzzleBase.green_iterate, green_dynRay (hsG.trans_le hst)] at h1
        rw [PuzzleBase.green_iterate, green_dynRay (hsG.trans_le hu.1)]
        refine lt_of_le_of_lt ?_ h1
        gcongr
        · linarith [hu.1]
        · exact hu.2
      · rw [iterate_dynRay c n _ _ (hsG.trans_le hu.1)] at hm
        exact (F.ray c hc _ _ (hbig u hu.1)).1 hm
    have h1 : dynRay c φ t ∈ B.piece n x := by
      refine (isPreconnected_Icc.image _ (hLcont.mono Icc_subset_Ici_self)).subset_connectedComponentIn ⟨s, ⟨le_rfl, hst⟩, hφ⟩ hseg ⟨t, ⟨hst, le_rfl⟩, rfl⟩
    rw [B.piece_eq_of_mem hxP] at h1
    exact disjoint_left.1 hdis h1 hw
  have hLb : ¬ Bornology.IsBounded L := by
    refine not_isBounded_of_green (c := c) fun M => ⟨dynRay c φ (max s (Real.exp M)), ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩, ?_⟩
    rw [green_dynRay (hsG.trans_le (le_max_left _ _))]
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))).2 (le_max_right _ _)
  have hRc : IsPreconnected (B.piece n c ∪ L) :=
    IsPreconnected.union x hxP ⟨s, self_mem_Ici, hφ⟩ isPreconnected_connectedComponentIn hLc
  have hcR : c ∈ B.piece n c ∪ L := Or.inl (B.mem_piece_self hcD)
  have hPR : ∀ w ∈ B.piece n (fc c z), w ∉ B.piece n c ∪ L := fun w hw h' =>
    h'.elim (fun h' => disjoint_left.1 hdis h' hw) fun h' => hLP w h' hw
  obtain ⟨q, hqd, hq⟩ := exists_sqrt_sub hRc (fun hb => hLb (hb.subset subset_union_right)) hcR (B.isOpen_piece n (fc c z))
    ⟨⟨_, B.mem_piece_self hfzD⟩, isPreconnected_connectedComponentIn⟩ hPR
  -- the two branches of the root separate `z` and `-z`
  have himg := B.image_piece_succ hzD
  have hmaps : ∀ w ∈ B.piece (n + 1) z, fc c w ∈ B.piece n (fc c z) := fun w hw => himg ▸ mem_image_of_mem _ hw
  have hne : ∀ {w}, w ∈ B.piece (n + 1) z → q (fc c w) ≠ 0 := fun {w} hw e => by
    have h1 := hq _ (hmaps w hw)
    rw [e] at h1
    have h2 : fc c w = c := by linear_combination -h1
    exact hPR _ (hmaps w hw) (by rw [h2]; exact hcR)
  have hzz : z = -z := by
    have hfn : fc c (-z) = fc c z := fc_neg c z
    rcases (isPreconnected_connectedComponentIn (x := z) (F := B.domain (n + 1))).eq_or_eq_neg_of_sq_eq continuousOn_id
      (hqd.continuousOn.comp (continuous_fc c).continuousOn hmaps) (fun w hw => by
        show w ^ 2 = q (fc c w) ^ 2
        rw [hq _ (hmaps w hw), fc_eq]; ring) hne with h' | h'
    · have h1 := h' (B.mem_piece_self hzD)
      have h2 := h' hz
      simp only [id, Function.comp] at h1 h2
      rw [hfn, ← h1] at h2; exact h2.symm
    · have h1 := h' (B.mem_piece_self hzD)
      have h2 := h' hz
      simp only [id, Function.comp, Pi.neg_apply] at h1 h2
      rw [hfn, ← h1] at h2; exact h2.symm
  have hz0 : z = 0 := self_eq_neg.1 hzz
  refine hcP ?_
  have := B.mem_piece_self hfzD
  rw [hz0, fc_zero_eq] at this ⊢
  exact this

/-- **Two points of different pieces of depth `0` stay in different pieces.** -/
theorem not_mem_piece_zero_eventually (F : GraphFamily W Γ Θ) (hc₀ : c₀ ∈ W) (hρ : 0 < ρ) (hG : green_function c₀ 0 < ρ) {y z : ℂ}
    (hy : (c₀, y) ∈ famDom Γ ρ 0) (hz : (c₀, z) ∈ famDom Γ ρ 0) (hn : z ∉ famPiece Γ ρ 0 c₀ y) :
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), q.2.2 ∉ famPiece Γ ρ 0 q.1 q.2.1 := by
  set B := F.base hc₀ hρ with hB
  obtain ⟨φ, s, hs, hsρ, hφ, hm⟩ := F.point c₀ hc₀ ρ hρ hG y hy
  obtain ⟨φ', s', hs', hsρ', hφ', hm'⟩ := F.point c₀ hc₀ ρ hρ hG z hz
  have H : dynRay c₀ φ' s' ∉ famPiece Γ ρ 0 c₀ (dynRay c₀ φ s) := fun h1 => by
    have h1 : dynRay c₀ φ' s' ∈ B.piece 0 (dynRay c₀ φ s) := h1
    have hm : dynRay c₀ φ s ∈ B.piece 0 y := hm
    have hm' : dynRay c₀ φ' s' ∈ B.piece 0 z := hm'
    refine hn ?_
    show z ∈ B.piece 0 y
    rw [← B.piece_eq_of_mem hm, ← B.piece_eq_of_mem h1, B.piece_eq_of_mem hm']
    exact B.mem_piece_self hz
  have hGc : ∀ t, eG c₀ < t → ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), eG q.1 < t := fun t ht =>
    ((Real.continuous_exp.comp (continuous_green_zero.comp continuous_fst)).tendsto (c₀, y, z)).eventually (gt_mem_nhds ht)
  have hray : ∀ φ t, eG c₀ < t → ContinuousAt (fun c => dynRay c φ t) c₀ := fun φ t ht => by
    have hO : IsOpen {q : ℂ × ℝ × ℝ | Real.exp (green_function q.1 0) < q.2.2} :=
      isOpen_lt (Real.continuous_exp.comp (continuous_green_zero.comp continuous_fst)) (by fun_prop)
    exact ContinuousAt.comp (g := fun q : ℂ × ℝ × ℝ => dynRay q.1 q.2.1 q.2.2) (f := fun c : ℂ => (c, φ, t))
      (continuousOn_dynRay.continuousAt (hO.mem_nhds ht)) (by fun_prop)
  have cf : ContinuousAt (fun q : ℂ × ℂ × ℂ => q.1) (c₀, y, z) := continuous_fst.continuousAt
  have t1 : Tendsto (fun q : ℂ × ℂ × ℂ => (q.1, q.2.1, dynRay q.1 φ s)) (𝓝 (c₀, y, z)) (𝓝 (c₀, y, dynRay c₀ φ s)) :=
    cf.prodMk ((by fun_prop : ContinuousAt (fun q : ℂ × ℂ × ℂ => q.2.1) (c₀, y, z)).prodMk
      (ContinuousAt.comp (g := fun c => dynRay c φ s) (f := fun q : ℂ × ℂ × ℂ => q.1) (hray φ s hs) cf))
  have t2 : Tendsto (fun q : ℂ × ℂ × ℂ => (q.1, q.2.2, dynRay q.1 φ' s')) (𝓝 (c₀, y, z)) (𝓝 (c₀, z, dynRay c₀ φ' s')) :=
    cf.prodMk ((by fun_prop : ContinuousAt (fun q : ℂ × ℂ × ℂ => q.2.2) (c₀, y, z)).prodMk
      (ContinuousAt.comp (g := fun c => dynRay c φ' s') (f := fun q : ℂ × ℂ × ℂ => q.1) (hray φ' s' hs') cf))
  filter_upwards [hGc s hs, hGc s' hs', t1.eventually (F.mem_piece_eventually hc₀ hρ hm), t2.eventually (F.mem_piece_eventually hc₀ hρ hm'),
    cf.eventually (F.isOpen.mem_nhds hc₀)] with ⟨c, y', z'⟩ q1 q2 q3 q4 hcW hmem
  set B' := F.base hcW hρ with hB'
  have q3 : dynRay c φ s ∈ B'.piece 0 y' := q3
  have q4 : dynRay c φ' s' ∈ B'.piece 0 z' := q4
  have hmem : z' ∈ B'.piece 0 y' := hmem
  refine H (F.same c hcW c₀ hc₀ ρ hρ φ φ' s s' hφ hφ' q1 hs hsρ q2 hs' hsρ' ?_)
  show dynRay c φ' s' ∈ B'.piece 0 (dynRay c φ s)
  rw [B'.piece_eq_of_mem q3, ← B'.piece_eq_of_mem hmem]
  exact q4

lemma neg_mem_domain (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) {n : ℕ} {z : ℂ} (hz : z ∈ (F.base hc hρ).domain (n + 1)) :
    -z ∈ (F.base hc hρ).domain (n + 1) := by
  rw [PuzzleBase.domain_succ] at hz ⊢
  rw [mem_preimage, fc_neg]; exact hz

/-- **Two points of different pieces stay in different pieces.** -/
theorem not_mem_piece_eventually (F : GraphFamily W Γ Θ) (hc₀ : c₀ ∈ W) (hρ : 0 < ρ) {n : ℕ} (hcn : (c₀, c₀) ∈ famDom Γ ρ n) {y z : ℂ}
    (hy : (c₀, y) ∈ famDom Γ ρ n) (hz : (c₀, z) ∈ famDom Γ ρ n) (hn : z ∉ famPiece Γ ρ n c₀ y) :
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), q.2.2 ∉ famPiece Γ ρ n q.1 q.2.1 := by
  induction n generalizing y z with
  | zero => exact F.not_mem_piece_zero_eventually hc₀ hρ (F.green_zero_lt hc₀ hρ hcn) hy hz hn
  | succ n ih =>
    set B := F.base hc₀ hρ with hB
    have hcn' := F.mem_of_succ hc₀ hρ hcn
    have hyD : y ∈ B.domain (n + 1) := hy
    have hzD : z ∈ B.domain (n + 1) := hz
    have hfy : fc c₀ y ∈ B.domain n := by rw [B.domain_succ] at hyD; exact hyD
    have hfz : fc c₀ z ∈ B.domain n := by rw [B.domain_succ] at hzD; exact hzD
    by_contra hcon
    have hfr : ∃ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), q.2.2 ∈ famPiece Γ ρ (n + 1) q.1 q.2.1 := by
      intro h'; exact hcon h'
    have hst : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), q.1 ∈ W := (continuous_fst.tendsto (c₀, y, z)).eventually (F.isOpen.mem_nhds hc₀)
    -- the images are in one piece
    have h1 : fc c₀ z ∈ B.piece n (fc c₀ y) := by
      by_contra h1
      have ht : Tendsto (fun q : ℂ × ℂ × ℂ => (q.1, fc q.1 q.2.1, fc q.1 q.2.2)) (𝓝 (c₀, y, z)) (𝓝 (c₀, fc c₀ y, fc c₀ z)) := by
        have : Continuous fun q : ℂ × ℂ × ℂ => (q.1, fc q.1 q.2.1, fc q.1 q.2.2) := by unfold fc; fun_prop
        exact this.tendsto (c₀, y, z)
      obtain ⟨⟨c, y', z'⟩, ⟨q1, q2⟩, h'⟩ := ((hfr.and_eventually (ht.eventually (ih hcn' hfy hfz h1))).and_eventually hst).exists
      set B' := F.base h' hρ
      have q1 : z' ∈ B'.piece (n + 1) y' := q1
      have hy' : y' ∈ B'.domain (n + 1) := connectedComponentIn_nonempty_iff.1 ⟨_, q1⟩
      refine q2 ?_
      show fc c z' ∈ B'.piece n (fc c y')
      rw [← B'.image_piece_succ hy']
      exact mem_image_of_mem _ q1
    rw [← B.image_piece_succ hyD] at h1
    obtain ⟨x, hx, e⟩ := h1
    rcases fc_eq_fc_iff.1 e with rfl | rfl
    · exact hn hx
    -- `-z` is in the piece of `y`, so `z'` and `-z'` are in one piece for some `c` near `c₀`
    have ht : Tendsto (fun q : ℂ × ℂ × ℂ => (q.1, q.2.1, -q.2.2)) (𝓝 (c₀, y, z)) (𝓝 (c₀, y, -z)) := by
      have : Continuous fun q : ℂ × ℂ × ℂ => (q.1, q.2.1, -q.2.2) := by fun_prop
      exact this.tendsto (c₀, y, z)
    have hdiag : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), (q.1, q.1) ∈ famDom Γ ρ n := by
      have : Continuous fun q : ℂ × ℂ × ℂ => (q.1, q.1) := by fun_prop
      exact (this.tendsto (c₀, y, z)).eventually (F.mem_famDom_eventually hc₀ hcn')
    have h2 : c₀ ∈ B.piece n (fc c₀ z) := by
      by_contra h2
      have ht2 : Tendsto (fun q : ℂ × ℂ × ℂ => (q.1, fc q.1 q.2.2, q.1)) (𝓝 (c₀, y, z)) (𝓝 (c₀, fc c₀ z, c₀)) := by
        have : Continuous fun q : ℂ × ℂ × ℂ => (q.1, fc q.1 q.2.2, q.1) := by unfold fc; fun_prop
        exact this.tendsto (c₀, y, z)
      obtain ⟨⟨c, y', z'⟩, ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, h'⟩ := ((((hfr.and_eventually (ht.eventually (F.mem_piece_eventually hc₀ hρ hx))).and_eventually
        hdiag).and_eventually (ht2.eventually (ih hcn' hfz hcn' h2))).and_eventually hst).exists
      set B' := F.base h' hρ
      have q1 : z' ∈ B'.piece (n + 1) y' := q1
      have q2 : -z' ∈ B'.piece (n + 1) y' := q2
      refine q4 (F.value_mem_piece h' hρ q3 ?_)
      show -z' ∈ B'.piece (n + 1) z'
      rw [B'.piece_eq_of_mem q1]; exact q2
    -- so the piece of `z` contains `0`
    rw [← B.image_piece_succ hzD] at h2
    obtain ⟨x, hx0, e0⟩ := h2
    have hx00 : x = 0 := by
      rw [fc_eq] at e0
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination e0)
    subst hx00
    have h3 : (0 : ℂ) ∈ B.piece (n + 1) (-z) := by
      refine ((isPreconnected_connectedComponentIn (x := z) (F := B.domain (n + 1))).image (fun w => -w) (by fun_prop)).subset_connectedComponentIn
        ⟨z, B.mem_piece_self hzD, rfl⟩ ?_ ⟨0, hx0, neg_zero⟩
      rintro _ ⟨w, hw, rfl⟩
      exact F.neg_mem_domain hc₀ hρ (B.piece_subset_domain _ _ hw)
    refine hn ?_
    show z ∈ B.piece (n + 1) y
    rw [← B.piece_eq_of_mem hx, ← B.piece_eq_of_mem h3, B.piece_eq_of_mem hx0]
    exact B.mem_piece_self hzD

end GraphFamily

end

end MLC.Quadratic

import MlcUnconditional.ReturnCount
import Mlc.Research.CornerPieces
import Mlc.Research.RaySeparable
import Mlc.Foundations.FDynInverseBranch

/-!
# Two graphs of rays, one inside the other

Tools for a graph `Γ` of rays with a part `Γ₁` that is a graph too.

* `critCount_le_of_subset`: the number of critical returns for the pieces of `Γ` is bounded if the critical orbit leaves the critical nest of the *smaller graph* `Γ₁`.
* `corner_eventually`: near a point of `Γ₁` all the pieces of `Γ` are corners at rays of `Γ₁`, also for nearby parameters.
* `mem_piece_const`: "two moving points are in one piece" does not change over a connected set of parameters.
* **`landing_eq_of_corners`**: if two periodic rays have the same corners at all depths, and these corners do not contain the critical point from some depth on, the rays land at one point. The inverse
  branches of `f^p` on the corner tend to the landing point (`tendsto_backward_of_isPreconnected`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-! ## The number of critical returns, for two puzzles -/

section count
variable {c : ℂ} (B B' : PuzzleBase c) (h0 : ∀ n, (0 : ℂ) ∈ B.domain n)
  (hinj : ∀ n x, x ∈ B.domain (n + 1) → (0 : ℂ) ∉ B.piece (n + 1) x → InjOn (fc c) (B.piece (n + 1) x)) {P M : ℕ}

include h0 hinj in
/-- **The count for a finer puzzle `B'`.** The orbit leaves the nest of `B` at the depth `h`; after that the pieces of depth `M` of `B'` on the orbit do not contain `0`. -/
theorem critCount_le_of_subset (hsub : ∀ n x, B'.piece n x ⊆ B.piece n x) (hP : 1 ≤ P) (hr : ∀ r, 0 < r → r < P → (fc c)^[r] 0 ∉ B.piece M 0) {h N k : ℕ} (h1 : (fc c)^[P] 0 ∈ B.piece h 0)
    (h2 : (fc c)^[P] 0 ∉ B.piece (h + 1) 0) (hT : h + P ≤ N + k) (hlate : ∀ q, h + P < q → q + M ≤ N + k → (fc c)^[q] 0 ∉ B'.piece M 0) : critCount B' N k c ≤ 2 * M + P + 2 := by
  classical
  set S : Finset ℕ := (Finset.range k).filter fun i => (0 : ℂ) ∈ B'.piece (N + k - i) ((fc c)^[i] c) with hS
  have hcount : critCount B' N k c = S.card := by
    unfold critCount
    rw [hS, Finset.card_filter]
  have hsub : S ⊆ Finset.Ico (h - M) (h + P + 1) ∪ Finset.Ico (N + k - M) (N + k) := by
    intro i hi
    rw [hS, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hik, hi0⟩ := hi
    have e : (fc c)^[i] c = (fc c)^[i + 1] 0 := by rw [Function.iterate_succ_apply]; simp [fc_eq]
    rw [e] at hi0
    have hi0 := B'.mem_piece_symm hi0
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    by_contra hcon
    rw [not_or, not_and_or, not_and_or] at hcon
    obtain ⟨a1, a2⟩ := hcon
    have a3 : i < N + k - M := by omega
    rcases a1 with a1 | a1
    · refine not_mem_of_early B h0 hinj hP hr h1 h2 (q := i + 1) (n := N + k - i - 1) (by omega) (by omega) (by omega) (by omega) ?_
      rw [show N + k - i - 1 + 1 = N + k - i by omega]
      exact hsub _ _ hi0
    · exact hlate (i + 1) (by omega) (by omega) (B'.mem_piece_of_le (by omega) hi0)
  rw [hcount]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Ico, Nat.card_Ico]
  omega

end count

/-! ## Relations over a connected set of parameters -/

/-- **Two moving points stay in one piece** over a connected set of parameters, if they stay in the domain. -/
theorem mem_piece_const {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (F : GraphFamily W Γ Θ) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {S : Set ℂ} (hS : IsPreconnected S) (hSW : S ⊆ W) {u v : ℂ → ℂ}
    (hu : ∀ x ∈ S, ContinuousAt u x) (hv : ∀ x ∈ S, ContinuousAt v x) (hcD : ∀ x ∈ S, (x, x) ∈ famDom Γ ρ n) (huD : ∀ x ∈ S, (x, u x) ∈ famDom Γ ρ n) (hvD : ∀ x ∈ S, (x, v x) ∈ famDom Γ ρ n)
    {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (h : v a ∈ famPiece Γ ρ n a (u a)) : v b ∈ famPiece Γ ρ n b (u b) := by
  have hcont : ∀ x ∈ S, Tendsto (fun y : ℂ => (y, u y, v y)) (𝓝 x) (𝓝 (x, u x, v x)) := fun x hx => continuousAt_id.prodMk ((hu x hx).prodMk (hv x hx))
  by_contra hn
  obtain ⟨x, -, ⟨U, hU, h1⟩, ⟨U', hU', h2⟩⟩ := hS {x | ∃ U ∈ 𝓝 x, ∀ y ∈ U, v y ∈ famPiece Γ ρ n y (u y)} {x | ∃ U ∈ 𝓝 x, ∀ y ∈ U, v y ∉ famPiece Γ ρ n y (u y)}
    (isOpen_iff_mem_nhds.2 fun x ⟨U, hU, h⟩ => by filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, h⟩)
    (isOpen_iff_mem_nhds.2 fun x ⟨U, hU, h⟩ => by filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, h⟩)
    (fun x hx => by
      by_cases hr : v x ∈ famPiece Γ ρ n x (u x)
      · exact Or.inl ⟨_, (hcont x hx).eventually (F.mem_piece_eventually (hSW hx) hρ hr), fun y hy => hy⟩
      · exact Or.inr ⟨_, (hcont x hx).eventually (F.not_mem_piece_eventually (hSW hx) hρ (hcD x hx) (huD x hx) (hvD x hx) hr), fun y hy => hy⟩)
    ⟨a, ha, _, (hcont a ha).eventually (F.mem_piece_eventually (hSW ha) hρ h), fun y hy => hy⟩
    ⟨b, hb, _, (hcont b hb).eventually (F.not_mem_piece_eventually (hSW hb) hρ (hcD b hb) (huD b hb) (hvD b hb) hn), fun y hy => hy⟩
  exact h2 x (mem_of_mem_nhds hU') (h1 x (mem_of_mem_nhds hU))

/-! ## Near a part of the graph -/

section part
variable {W : Set ℂ} {Γ Γ₁ Γ₂ : ℂ → Set ℂ} {Θ Θ₁ Θ₂ : ℝ → Prop} {ρ : ℝ} {c₀ c : ℂ}

/-- Near a point of `Γ₁` all the pieces of `Γ = Γ₁ ∪ Γ₂` touch `Γ₁`. -/
theorem touch_part_eventually (F : InnerFamily W Γ Θ) (F₁ : InnerFamily W Γ₁ Θ₁) (F₂ : GraphFamily W Γ₂ Θ₂) (hΓ : ∀ x ∈ W, Γ x = Γ₁ x ∪ Γ₂ x) (hd : ∀ x ∈ W, Disjoint (Γ₁ x) (Γ₂ x))
    (hc₀W : c₀ ∈ W) {m : ℕ} {g : ℂ} (hg : g ∈ Γ₁ c₀) (hgρ : green_function c₀ g < ρ / 2 ^ m) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), q ∈ famDom Γ ρ m → ∃ g' ∈ closure (famPiece Γ ρ m q.1 q.2), g' ∈ Γ₁ q.1 ∧ green_function q.1 g' < ρ / 2 ^ m := by
  have hgΓ : g ∈ Γ c₀ := by rw [hΓ c₀ hc₀W]; exact Or.inl hg
  have e1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), green_function q.1 q.2 < ρ / 2 ^ m := (continuous_green_joint.tendsto (c₀, g)).eventually (gt_mem_nhds hgρ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and ((F.sat_iterate hc₀W hgΓ m).and (F₂.joint c₀ hc₀W g (disjoint_left.1 (hd c₀ hc₀W) hg))))
  have e3 : ∀ᶠ x in 𝓝 c₀, x ∈ W ∧ ∃ g' ∈ Γ₁ x, dist g' g < δ := by
    filter_upwards [F.isOpen.mem_nhds hc₀W, F₁.lower c₀ hc₀W g hg δ hδ] with x h1 h2 using ⟨h1, h2⟩
  filter_upwards [ball_mem_nhds (c₀, g) hδ, (continuous_fst.tendsto (c₀, g)).eventually e3] with ⟨x, v⟩ hq ⟨hx, g', hg', hgd⟩ hv
  have hx : x ∈ W := hx
  have hg' : g' ∈ Γ x := by rw [hΓ x hx]; exact Or.inl hg'
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
  have hb : ∀ w, dist w g < δ → green_function x w < ρ / 2 ^ m ∧ ((fc x)^[m] w ∈ Γ x → w ∈ Γ x) ∧ w ∉ Γ₂ x := fun w hw =>
    hball (x, w) (by rw [mem_ball, Prod.dist_eq]; exact max_lt hq.1 hw)
  set γ : ℝ → ℂ := fun t => AffineMap.lineMap v g' t with hγ
  have hγc : Continuous γ := AffineMap.lineMap_continuous
  have hγb : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) g < δ := fun t ht =>
    (convex_ball g δ).segment_subset hq.2 hgd (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
  have hcl : IsClosed (Γ x) := F.closed x hx
  set Z : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Γ x with hZ
  have hZc : IsCompact Z := isCompact_Icc.inter_right (hcl.preimage hγc)
  have hZn : Z.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by show γ 1 ∈ Γ x; simpa [hγ] using hg'⟩
  obtain ⟨t₀, ⟨ht₀, ht₀Γ⟩, hmin⟩ := hZc.exists_isLeast hZn
  have hvΓ : (fc x)^[m] v ∉ Γ x := (mem_famDom_iff.1 hv).2
  have ht₀0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun e => hvΓ (F.iterate_mem hx (by
    have : γ t₀ ∈ Γ x := ht₀Γ
    rw [← e] at this; simpa [hγ] using this) m)
  have hsub : γ '' Ico 0 t₀ ⊆ famPiece Γ ρ m x v := by
    refine (isPreconnected_Ico.image _ hγc.continuousOn).subset_connectedComponentIn ⟨0, ⟨le_rfl, ht₀0⟩, by simp [hγ]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀.2⟩
    obtain ⟨q1, q2, -⟩ := hb _ (hγb t ht')
    exact mem_famDom_iff.2 ⟨q1, fun h1 => absurd (hmin ⟨ht', q2 h1⟩) (not_le.2 ht.2)⟩
  have ht₀Γ : γ t₀ ∈ Γ x := ht₀Γ
  rw [hΓ x hx] at ht₀Γ
  refine ⟨γ t₀, closure_mono hsub ?_, ht₀Γ.resolve_right (hb _ (hγb t₀ ht₀)).2.2, (hb _ (hγb t₀ ht₀)).1⟩
  have h1 : t₀ ∈ closure (Ico 0 t₀) := by rw [closure_Ico ht₀0.ne]; exact ⟨ht₀0.le, le_rfl⟩
  exact image_closure_subset_closure_image hγc ⟨t₀, h1, rfl⟩

/-- A piece of a ray that touches `Γ₁` is the piece of a ray next to `Γ₁`. As `InnerFamily.near`, with the star taken in `Γ₁`. -/
theorem near_part (F : InnerFamily W Γ Θ) (F₁ : InnerFamily W Γ₁ Θ₁) (F₂ : GraphFamily W Γ₂ Θ₂) (hΓ : ∀ x ∈ W, Γ x = Γ₁ x ∪ Γ₂ x) (hd : ∀ x ∈ W, Disjoint (Γ₁ x) (Γ₂ x))
    (hc : c ∈ W) (hρ : 0 < ρ) {m : ℕ} (hG : green_function c 0 < ρ / 2 ^ m) {x s : ℝ} (hx : ¬ Θ (2 ^ m * x))
    (hs : eG c < s) (hsρ : s < Real.exp (ρ / 2 ^ m)) (ht : ∃ g ∈ closure (famPiece Γ ρ m c (dynRay c x s)), g ∈ Γ₁ c ∧ green_function c g < ρ / 2 ^ m) :
    ∃ θ₀ η, Θ₁ θ₀ ∧ θ₀ < η ∧ (∀ u, θ₀ < u → u ≤ η → ¬ Θ (2 ^ m * u)) ∧ dynRay c η s ∈ famPiece Γ ρ m c (dynRay c x s) := by
  obtain ⟨g, hg, hgΓ, hgρ⟩ := ht
  obtain ⟨S, Ψ, hgS, hSΓ₁, hSc, hSr₁, hconn, hne, hadd, hray⟩ := F₁.star c hc g hgΓ
  have hSΓ : S ⊆ Γ c := fun z hz => by rw [hΓ c hc]; exact Or.inl (hSΓ₁ hz)
  have hSr : IsClosed (Γ c \ S) := by
    have e : Γ c \ S = (Γ₁ c \ S) ∪ Γ₂ c := by
      rw [hΓ c hc]
      ext z
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h1
      · rintro (⟨h1, h2⟩ | h1)
        · exact ⟨Or.inl h1, h2⟩
        · exact ⟨Or.inr h1, fun h2 => disjoint_left.1 (hd c hc) (hSΓ₁ h2) h1⟩
    rw [e]; exact hSr₁.union (F₂.closed c hc)
  set R := {z | (fc c)^[m] z ∈ Γ c} \ S with hR
  have hΨΘ₁ : ∀ φ, Ψ φ → Θ₁ φ := fun φ h => (F₁.ray c hc φ s hs).1 (hSΓ₁ ((hray φ s hs).2 h))
  have hΨΘ : ∀ φ, Ψ φ → Θ φ := fun φ h => (F.ray c hc φ s hs).1 (hSΓ ((hray φ s hs).2 h))
  have hRc : IsClosed R := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    by_cases hzS : z ∈ S
    · have ht : Tendsto (fun w : ℂ => (c, w)) (𝓝 z) (𝓝 (c, z)) := (by fun_prop : Continuous fun w : ℂ => (c, w)).tendsto z
      filter_upwards [ht.eventually (F.sat_iterate hc (hSΓ hzS) m), hSr.isOpen_compl.mem_nhds fun h1 => h1.2 hzS] with w h1 h2 h3
      exact h2 ⟨h1 h3.1, h3.2⟩
    · have hT : IsClosed {z | (fc c)^[m] z ∈ Γ c} := (F.closed c hc).preimage ((continuous_fc c).iterate m)
      filter_upwards [hT.isOpen_compl.mem_nhds fun h1 => hz ⟨h1, hzS⟩] with w h1 h2 using h1 h2.1
  have hdom : {z | (c, z) ∈ famDom Γ ρ m} = {z | green_function c z < ρ / 2 ^ m ∧ z ∉ S ∧ z ∉ R} := by
    ext z
    exact mem_famDom_iff.trans (and_congr_right fun _ => ⟨fun h1 => ⟨fun h2 => h1 (F.iterate_mem hc (hSΓ h2) m), fun h2 => h1 h2.1⟩,
      fun h1 h2 => h1.2 ⟨h2, h1.1⟩⟩)
  have hxΨ : ¬ Ψ x := fun h =>
    ((F.dynRay_mem_iff (ρ := ρ) (m := m) hc hs).2 ⟨hsρ, hx⟩).2 (F.iterate_mem hc (hSΓ ((hray x s hs).2 h)) m)
  obtain ⟨θ₀, η, a0, a1, a2, a3, a4⟩ := exists_near_angle_of_finite (fun x z => (F.finite x z).subset fun φ h => ⟨hΨΘ φ h.1, h.2⟩) F.finite hadd hne hxΨ m
  refine ⟨θ₀, η, hΨΘ₁ _ a0, a1, a4, ?_⟩
  have hlog : Real.log s < ρ / 2 ^ m := (Real.log_lt_iff_lt_exp ((eG_pos c).trans hs)).2 hsρ
  have hcl := F.mem_closure_of_near (ρ := ρ) hc a1 a4 hs hsρ
  unfold famPiece at hg hcl ⊢
  rw [hdom] at hg hcl ⊢
  have key := component_unique_of_touch (c := c) (ρ := 2 * (ρ / 2 ^ m)) (S := S) (R := R) (v := dynRay c x s) (q := dynRay c η s) (by positivity)
  rw [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at key
  refine key hG hSc hRc (fun z hz h1 => h1.2 hz) (hconn _) ⟨g, hg, hgS, hgρ⟩
    ⟨_, hcl, (hray θ₀ s hs).2 a0, by rw [green_dynRay hs]; exact hlog⟩ ?_
  have hcont : Continuous fun φ : ℝ => dynRay c φ s :=
    (continuousOn_dynRay_snd c).comp_continuous (f := fun φ : ℝ => (φ, s)) (by fun_prop) fun φ => ⟨mem_univ _, hs⟩
  refine (isPreconnected_Icc.image _ hcont.continuousOn).subset_connectedComponentIn ⟨x, ⟨a2, le_rfl⟩, rfl⟩ ?_ ⟨η, ⟨le_rfl, a2⟩, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨by show green_function c (dynRay c u s) < ρ / 2 ^ m; rw [green_dynRay hs]; exact hlog,
    fun h => a3 u (a1.trans_le hu.1) hu.2 ((hray u s hs).1 h)⟩

/-- **Near a point of `Γ₁` all the pieces are corners at rays of `Γ₁`**, for the parameters of `M`. -/
theorem corner_eventually (F : InnerFamily W Γ Θ) (F₁ : InnerFamily W Γ₁ Θ₁) (F₂ : GraphFamily W Γ₂ Θ₂) (hΓ : ∀ x ∈ W, Γ x = Γ₁ x ∪ Γ₂ x) (hd : ∀ x ∈ W, Disjoint (Γ₁ x) (Γ₂ x))
    (hc₀W : c₀ ∈ W) (hρ : 0 < ρ) {m : ℕ} {g : ℂ} (hg : g ∈ Γ₁ c₀) (hgρ : green_function c₀ g < ρ / 2 ^ m) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), q.1 ∈ MandelbrotSet → q ∈ famDom Γ ρ m → ∃ θ₀, Θ₁ θ₀ ∧ q.2 ∈ corner Γ Θ ρ m q.1 θ₀ := by
  filter_upwards [touch_part_eventually F F₁ F₂ hΓ hd hc₀W hg hgρ, (continuous_fst.tendsto (c₀, g)).eventually (F.isOpen.mem_nhds hc₀W)] with ⟨x, z⟩ h1 hx hxM hz
  have hx : x ∈ W := hx
  have hG0 : green_function x 0 = 0 := (green_function_eq_zero_iff_mem_K x 0).2 (zero_mem_K hxM)
  obtain ⟨φ, s, hs, hsρ, hφ, hmem⟩ := F.toGraphFamily.exists_ray_mem_piece hx hxM hρ hz
  have e : famPiece Γ ρ m x z = famPiece Γ ρ m x (dynRay x φ s) := connectedComponentIn_eq hmem
  have ht := h1 hz
  simp only at ht
  rw [e] at ht
  obtain ⟨θ₀, η, h1, h2, h3, h4⟩ := near_part F F₁ F₂ hΓ hd hx hρ (by rw [hG0]; positivity) hφ hs hsρ ht
  have e' : famPiece Γ ρ m x (dynRay x φ s) = famPiece Γ ρ m x (dynRay x η s) := connectedComponentIn_eq h4
  exact ⟨θ₀, h1, η, s, h2, h3, hs, hsρ, by rw [← e', ← e]; exact mem_connectedComponentIn hz⟩

end part

/-! ## Two rays with the same corners -/

section corners
variable {I : Type*} {σ : I → I} {θ : I → ℝ} {A : I → ℂ} {p : ℕ} {W : Set ℂ} {c : ℂ} {ρ : ℝ}

/-- **Two periodic rays with the same corners land at one point**, if the corners on their orbits do not contain the critical point from the depth `M₀` on. -/
theorem landing_eq_of_corners (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ) (hp : 1 ≤ p) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k)
    (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c (θ i) (A i)) (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) (hcD : ∀ N, (c, c) ∈ famDom (sysGraph σ θ) ρ N) {i j : I} {M₀ : ℕ}
    (h0 : ∀ l, (0 : ℂ) ∉ corner (sysGraph σ θ) (SysAngle θ) ρ M₀ c (θ (σ^[l] i)))
    (heq : ∀ m, corner (sysGraph σ θ) (SysAngle θ) ρ m c (θ i) = corner (sysGraph σ θ) (SysAngle θ) ρ m c (θ j)) : A i = A j := by
  have G := F.toGraphFamily
  set B := G.base hcW hρ with hB
  set K : ℕ → I → Set ℂ := fun m i => corner (sysGraph σ θ) (SysAngle θ) ρ m c (θ i) with hK
  have hG1 : eG c = 1 := exp_green_zero_of_mem hc
  have hKne : ∀ m i, (K m i).Nonempty := fun m i => G.corner_nonempty hcW F.finite hc hρ m (θ i)
  have hKimg : ∀ m i, fc c '' K (m + 1) i = K m (σ i) := fun m i => by
    obtain ⟨k, hk⟩ := hθ i
    rw [show K m (σ i) = corner (sysGraph σ θ) (SysAngle θ) ρ m c (2 * θ i) from G.corner_congr hcW hk]
    exact G.image_corner hcW hρ (hKne (m + 1) i)
  have hKanti : ∀ {m n i}, m ≤ n → K n i ⊆ K m i := fun {m n i} h => antitone_nat_of_succ_le (f := fun m => K m i) (fun m => G.corner_succ_subset hcW hρ) h
  have hKimg' : ∀ n m i, (fc c)^[n] '' K (m + n) i = K m (σ^[n] i) := fun n => by
    induction n with
    | zero => intro m i; simp
    | succ n ih => intro m i; rw [Function.iterate_succ, image_comp, ← add_assoc, hKimg, ih, Function.iterate_succ_apply]
  have h0' : ∀ m, M₀ ≤ m → ∀ l, (0 : ℂ) ∉ K m (σ^[l] i) := fun m hm l h => h0 l (hKanti hm h)
  -- `f^n` is one-to-one on the corner
  have hinj : ∀ n l, InjOn ((fc c)^[n]) (K (M₀ + n) (σ^[l] i)) := fun n => by
    induction n with
    | zero => intro l; exact injOn_id _
    | succ n ih =>
      intro l
      rw [Function.iterate_succ]
      refine InjOn.comp (t := K (M₀ + n) (σ^[l + 1] i)) (ih (l + 1)) (G.injOn_corner hcW hρ (hcD _) (h0' (M₀ + n + 1) (by omega) l)) fun z hz => ?_
      rw [Function.iterate_succ_apply', ← hKimg]
      exact mem_image_of_mem _ hz
  set Q := K M₀ i with hQ
  set S := K (M₀ + p) i with hS
  have himg : (fc c)^[p] '' S = Q := by rw [hS, hKimg', hper]
  have hSQ : S ⊆ Q := hKanti (by omega)
  have hpiece : ∀ m i, ∃ z, K m i = B.piece m z := fun m i => by obtain ⟨z, hz⟩ := hKne m i; exact ⟨z, G.corner_eq hcW hz⟩
  have hopen : ∀ m i, IsOpen (K m i) := fun m i => by obtain ⟨z, hz⟩ := hpiece m i; rw [hz]; exact B.isOpen_piece m z
  have hQc : IsPreconnected Q := by obtain ⟨z, hz⟩ := hpiece M₀ i; rw [hQ, hz]; exact isPreconnected_connectedComponentIn
  have hcrit : ∀ w ∈ S, deriv ((fc c)^[p]) w ≠ 0 := fun w hw h => by
    obtain ⟨n, hn, hn0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c w p).1 h
    refine h0' (M₀ + (p - n)) (by omega) n ?_
    rw [← hKimg' n, ← hn0]
    exact ⟨w, by rw [show M₀ + (p - n) + n = M₀ + p by omega]; exact hw, rfl⟩
  obtain ⟨g, hgd, hg1, hg2⟩ := exists_differentiable_inverse ((differentiable_fc c).iterate p) (hopen _ _) (hopen _ _) (hinj p 0) himg hcrit
  have hgQ : MapsTo g Q Q := fun w hw => hSQ (hg1 w hw).1
  have hgkd : ∀ k, DifferentiableOn ℂ (g^[k]) Q := fun k => by
    induction k with
    | zero => exact differentiableOn_id
    | succ k ih => rw [Function.iterate_succ']; exact hgd.comp ih (hgQ.iterate k)
  have hbd : ∀ k, ∀ z ∈ Q, ‖g^[k] z‖ ≤ max (48 * (1 + ‖c‖)) (Real.exp ρ + 1) := fun k z hz => by
    refine norm_le_of_green_le c ?_
    have h1 := hgQ.iterate k hz
    obtain ⟨y, hy⟩ := hpiece M₀ i
    rw [hQ, hy] at h1
    have h2 : (c, g^[k] z) ∈ famDom (sysGraph σ θ) ρ M₀ := B.piece_subset_domain _ _ h1
    exact ((mem_famDom_iff.1 h2).1.le).trans (div_le_self hρ.le (one_le_pow₀ one_le_two))
  have hstep : ∀ k, ∀ z ∈ Q, (fc c)^[p] (g^[k + 1] z) = g^[k] z := fun k z hz => by
    rw [Function.iterate_succ_apply']; exact (hg1 _ (hgQ.iterate k hz)).2
  -- the backward orbits next to the two rays
  have key : ∀ a, (∀ m, K m i = K m a) → ∀ z ∈ Q, Tendsto (fun k => g^[k] z) atTop (𝓝 (A a)) := by
    intro a ha
    obtain ⟨z, η, s, h1, h2, h3, h4, -⟩ := hKne M₀ a
    have hs0 : 0 < s := (eG_pos c).trans h3
    have hs1 : 1 < s := by rwa [hG1] at h3
    set t := Real.log s with ht
    have ht0 : 0 < t := Real.log_pos hs1
    have htρ : t < ρ / 2 ^ M₀ := (Real.log_lt_iff_lt_exp hs0).2 h4
    obtain ⟨j', hj'⟩ : ∃ j' : ℤ, (2 : ℝ) ^ p * θ a = θ a + j' := by
      obtain ⟨k, hk⟩ := angle_iterate hθ p a
      exact ⟨-k, by rw [hper] at hk; push_cast; linarith⟩
    have hfix : (fc c)^[p] (A a) = A a := by rw [iterate_land_of_lands hc hθ hl, hper]
    set x := η - θ a with hx
    have hx0 : 0 < x := sub_pos.2 h1
    set y : ℕ → ℂ := fun k => dynRay c (θ a + x / 2 ^ (p * k)) (Real.exp (t / 2 ^ (p * k))) with hy
    have hlim : Tendsto y atTop (𝓝 (A a)) := tendsto_dynRay_pull hc hj' (hl a) hp (hrep a) hfix x ht0
    have hpow : ∀ k : ℕ, ∃ l : ℤ, (2 : ℝ) ^ (p * k) * θ a = θ a + l := fun k => by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨l, hl⟩ := ih
        exact ⟨j' + 2 ^ p * l, by rw [Nat.mul_succ, pow_add, mul_comm ((2 : ℝ) ^ (p * k)), mul_assoc, hl, mul_add, hj']; push_cast; ring⟩
    have hyK : ∀ k, y k ∈ K (M₀ + p * k) a := fun k => by
      have h2k : (0 : ℝ) < 2 ^ (p * k) := by positivity
      have hr1 : eG c < Real.exp (t / 2 ^ (p * k)) := by rw [hG1]; exact Real.one_lt_exp_iff.2 (by positivity)
      have hr2 : Real.exp (t / 2 ^ (p * k)) < Real.exp (ρ / 2 ^ (M₀ + p * k)) := by
        rw [Real.exp_lt_exp, pow_add, ← div_div]; exact div_lt_div_of_pos_right htρ h2k
      have hnear : ∀ u, θ a < u → u ≤ θ a + x / 2 ^ (p * k) → ¬ SysAngle θ (2 ^ (M₀ + p * k) * u) := fun u hu1 hu2 hu => by
        obtain ⟨l, hl⟩ := hpow k
        have hv := h2 (θ a + 2 ^ (p * k) * (u - θ a)) (by nlinarith [mul_pos h2k (sub_pos.2 hu1)]) (by
          have : 2 ^ (p * k) * (u - θ a) ≤ x := by rw [← le_div_iff₀' h2k]; linarith
          linarith)
        refine hv ((G.angle_add_int hcW (2 ^ M₀ * l)).1 ?_)
        convert hu using 1
        push_cast
        rw [pow_add]; linear_combination -(2 : ℝ) ^ M₀ * hl
      exact ⟨_, _, by have : 0 < x / 2 ^ (p * k) := by positivity
                      linarith, hnear, hr1, hr2, mem_connectedComponentIn ((G.dynRay_mem_iff hcW hr1).2 ⟨hr2, hnear _ (by have : 0 < x / 2 ^ (p * k) := by positivity
                                                                                                                          linarith) le_rfl⟩)⟩
    have hystep : ∀ k, (fc c)^[p] (y (k + 1)) = y k := fun k => by
      show (fc c)^[p] (dynRay c _ _) = dynRay c _ _
      rw [iterate_dynRay c p _ _ (by rw [exp_green_zero_of_mem hc]; exact Real.one_lt_exp_iff.2 (by positivity)), ← Real.exp_nat_mul]
      have e1 : ((2 ^ p : ℕ) : ℝ) * (t / 2 ^ (p * (k + 1))) = t / 2 ^ (p * k) := by
        rw [mul_add, mul_one, pow_add]; push_cast; field_simp
      have e2 : (2 : ℝ) ^ p * (θ a + x / 2 ^ (p * (k + 1))) = θ a + x / 2 ^ (p * k) + j' := by
        rw [mul_add, hj', mul_add p, mul_one, pow_add]; field_simp; ring
      rw [e1, e2, dynRay_add_int c _ _ (Real.exp_pos _)]
    have hy0 : y 0 ∈ Q := by have := hyK 0; rw [mul_zero, add_zero, ← ha] at this; exact this
    have hyg : ∀ k, g^[k] (y 0) = y k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, ← hystep k]
        refine hg2 _ ?_
        have h5 := hKanti (show M₀ + p ≤ M₀ + p * (k + 1) by nlinarith) (hyK (k + 1))
        rwa [← ha] at h5
    obtain ⟨μ, hμ, r, hr, δ, hδ, hE⟩ := iterate_expansion (hrep a)
    have hE' : ∀ z, ‖z - A a‖ ≤ r → μ * ‖z - A a‖ ≤ ‖(fc c)^[p] z - A a‖ := fun z hz => by
      have := hE c (by simpa using hδ) z (A a) hz (by simpa using hr.le)
      rwa [hfix] at this
    intro z hz
    exact tendsto_backward_of_isPreconnected hμ hr hE' (hopen _ _) hQc hgkd hbd hstep hy0 (hlim.congr fun k => (hyg k).symm) hz
  obtain ⟨z, hz⟩ := hKne M₀ i
  exact tendsto_nhds_unique (key i (fun _ => rfl) z hz) (key j heq z hz)

end corners

end

end MLC.Quadratic

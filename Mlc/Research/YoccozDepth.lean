import Mlc.Research.YoccozStarWake
import Mlc.Research.OuterFibre

/-!
# The pieces of depth `0` of a star, inside `M` and outside

Let `f_c` have a star of the angles `2^i a` at `α`. `alphaGraph a p c` is the union of its rays with `α`, and `Star.base` is the puzzle base.

* `Star.no_bounded_region`: no bounded open set has its frontier in the graph. If it has a point of positive potential, an image of it contains a
  whole external ray.
* **`Star.exists_ray_point`**: every piece of depth `0` has a point above the critical level, if the critical level is below `ρ`.
* **`sector_dichotomy`**: two rays off the graph are in one sector, or they are in different pieces of depth `0` for every parameter with a star.

Part of `docs/plans/yoccoz_theorem.md`, steps Y2 and Y3. By hand: classical.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c α : ℂ} {a ρ : ℝ} {p : ℕ} {E : ℕ → ℝ → ℂ}

/-- The rays of the star, with `α`. -/
def starSet (E : ℕ → ℝ → ℂ) (α : ℂ) : Set ℂ := {z | z = α ∨ ∃ i s, 1 < s ∧ z = E i s}

/-- **The graph `Γ_c`** of the star of the angles `2^i a`. -/
def alphaGraph (a : ℝ) (p : ℕ) (c : ℂ) : Set ℂ := {z | ∃ E α, Star c a p E α ∧ z ∈ starSet E α}

/-- The angles of the star. -/
def StarAngle (a φ : ℝ) : Prop := ∃ (i : ℕ) (k : ℤ), φ = 2 ^ i * a + k

lemma StarAngle.add_int {φ : ℝ} (h : StarAngle a φ) (l : ℤ) : StarAngle a (φ + l) := by
  obtain ⟨i, k, rfl⟩ := h; exact ⟨i, k + l, by push_cast; ring⟩

lemma StarAngle.of_add_int {φ : ℝ} {l : ℤ} (h : StarAngle a (φ + l)) : StarAngle a φ := by
  simpa using h.add_int (-l)

lemma countable_starAngle (a : ℝ) : {φ | StarAngle a φ}.Countable := by
  refine (countable_iUnion fun i : ℕ => countable_range fun k : ℤ => (2 : ℝ) ^ i * a + k).mono ?_
  rintro φ ⟨i, k, rfl⟩
  exact mem_iUnion.2 ⟨i, k, rfl⟩

/-- The frontier of a component of an open set is off the set. -/
lemma frontier_component_disjoint {S : Set ℂ} (hS : IsOpen S) {x y : ℂ} (hx : x ∈ frontier (connectedComponentIn S y)) : x ∉ S := by
  intro hxS
  rw [hS.connectedComponentIn.frontier_eq] at hx
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hx.1 _ hS.connectedComponentIn (mem_connectedComponentIn hxS)
  refine hx.2 ?_
  rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
  exact mem_connectedComponentIn hxS

namespace Star

lemma graph_eq (h : Star c a p E α) : alphaGraph a p c = starSet E α := by
  refine Subset.antisymm ?_ fun z hz => ⟨E, α, h, hz⟩
  rintro z ⟨E', α', h', hz⟩
  obtain ⟨e1, e2⟩ := h'.unique h
  rcases hz with rfl | ⟨i, s, hs, rfl⟩
  · exact Or.inl e1
  · exact Or.inr ⟨i, s, hs, e2 i s hs⟩

lemma green_alpha (h : Star c a p E α) : green_function c α = 0 := by
  have := PuzzleBase.green_fc (c := c) α
  rw [h.fixed] at this; linarith

lemma isClosed_starSet (h : Star c a p E α) (hp : 1 ≤ p) : IsClosed (starSet E α) := by
  have e : starSet E α = ⋃ i ∈ Finset.range p, closeAt (E i) α '' Ici 1 := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro (rfl | ⟨i, s, hs, rfl⟩)
      · exact ⟨0, Finset.mem_range.2 hp, 1, self_mem_Ici, by simp [closeAt]⟩
      · exact ⟨i % p, Finset.mem_range.2 (Nat.mod_lt i hp), s, mem_Ici.2 hs.le, by rw [closeAt_of_ne hs.ne', ← h.mod i hs]⟩
    · rintro ⟨i, -, s, hs, rfl⟩
      rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs
      · exact Or.inl (by simp [closeAt])
      · exact Or.inr ⟨i, s, hs, closeAt_of_ne hs.ne'⟩
  rw [e]
  refine (Finset.range p).finite_toSet.isClosed_biUnion fun i _ => ?_
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hc := continuousOn_closeAt (h.cont i) (h.lands i)
  set B := green_function c x + 1 with hB
  have hK : IsCompact (closeAt (E i) α '' Icc 1 (max 1 (Real.exp B))) := isCompact_Icc.image_of_continuousOn (hc.mono Icc_subset_Ici_self)
  have hO : IsOpen {y : ℂ | green_function c y < B} := isOpen_lt (continuous_green_function c) continuous_const
  have h1 : x ∈ closure ({y : ℂ | green_function c y < B} ∩ closeAt (E i) α '' Ici 1) := hO.inter_closure ⟨by show green_function c x < B; linarith, hx⟩
  refine image_mono Icc_subset_Ici_self (closure_minimal ?_ hK.isClosed h1)
  rintro _ ⟨hy, s, hs, rfl⟩
  refine ⟨s, ⟨hs, ?_⟩, rfl⟩
  rcases (mem_Ici.1 hs).eq_or_lt with e | h2
  · rw [← e]; exact le_max_left _ _
  · have hy' : green_function c (closeAt (E i) α s) < B := hy
    rw [closeAt_of_ne h2.ne', h.green i h2] at hy'
    exact (((Real.log_lt_iff_lt_exp (by linarith)).1 hy').le).trans (le_max_right _ _)

lemma inv_starSet (h : Star c a p E α) : ∀ z ∈ starSet E α, fc c z ∈ starSet E α := by
  rintro z (rfl | ⟨i, s, hs, rfl⟩)
  · exact Or.inl h.fixed
  · exact Or.inr ⟨i + 1, s ^ 2, one_lt_pow₀ hs two_ne_zero, h.step i s hs⟩

/-- **The puzzle base of the star.** -/
def base (h : Star c a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) : PuzzleBase c where
  Γ := alphaGraph a p c
  ρ := ρ
  ρ_pos := hρ
  closed := by rw [h.graph_eq]; exact h.isClosed_starSet hp
  inv := by rw [h.graph_eq]; exact h.inv_starSet

/-- A ray above the critical level is in the graph exactly when its angle is an angle of the star. -/
lemma dynRay_mem_graph (h : Star c a p E α) {φ s : ℝ} (hs : eG c < s) : dynRay c φ s ∈ alphaGraph a p c ↔ StarAngle a φ := by
  have hs1 := (one_le_eG c).trans_lt hs
  rw [h.graph_eq]
  constructor
  · rintro (e | ⟨i, s', hs', e⟩)
    · have h1 := green_dynRay (c := c) (ξ := φ) hs
      rw [e, h.green_alpha] at h1
      exact absurd h1 (Real.log_pos hs1).ne
    · have h1 := green_dynRay (c := c) (ξ := φ) hs
      rw [e, h.green i hs'] at h1
      have h2 := Real.log_injOn_pos (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) h1
      subst h2
      rw [h.eq i s' hs] at e
      obtain ⟨-, k, hk⟩ := dynRay_eq hs hs e
      exact ⟨i, k, hk⟩
  · rintro ⟨i, k, rfl⟩
    exact Or.inr ⟨i, s, hs1, by rw [h.eq i s hs]; exact dynRay_add_int c _ _ (by linarith)⟩

/-- **No bounded region has its frontier in the graph.** -/
theorem no_bounded_region (h : Star c a p E α) {W : Set ℂ} (hW : IsOpen W) (hne : W.Nonempty) (hb : Bornology.IsBounded W)
    (hfr : frontier W ⊆ alphaGraph a p c) : False := by
  by_cases h0 : ∀ y ∈ W, green_function c y = 0
  · -- the frontier is `α`
    have hcl : ∀ y ∈ closure W, green_function c y = 0 := fun y hy =>
      closure_minimal (t := {y | green_function c y = 0}) h0 (isClosed_eq (continuous_green_function c) continuous_const) hy
    refine hne.ne_empty (eq_empty_of_finite_frontier hW hb ((finite_singleton α).subset fun y hy => ?_))
    have h1 := hfr hy
    rw [h.graph_eq] at h1
    rcases h1 with e | ⟨i, s, hs, e⟩
    · exact e
    · have h2 := h.green i hs
      rw [← e, hcl y hy.1] at h2
      exact absurd h2 (Real.log_pos hs).ne
  push Not at h0
  obtain ⟨y, hy, hy0⟩ := h0
  have hyp : 0 < green_function c y := lt_of_le_of_ne (green_function_nonneg c y) (Ne.symm hy0)
  -- an image of `W` has a point above the critical level
  obtain ⟨n, hn⟩ : ∃ n : ℕ, green_function c 0 < green_function c ((fc c)^[n] y) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (green_function c 0 / green_function c y) (one_lt_two (α := ℝ))
    refine ⟨n, ?_⟩
    rw [PuzzleBase.green_iterate]
    rwa [div_lt_iff₀ hyp] at hn
  set W' := (fc c)^[n] '' W with hW'
  have hWo : IsOpen W' := isOpenMap_iterate_fc c n _ hW
  have hKc : IsCompact ((fc c)^[n] '' closure W) := hb.isCompact_closure.image (continuous_iterate_fc c n)
  have hcl : closure W' ⊆ (fc c)^[n] '' closure W := closure_minimal (image_mono subset_closure) hKc.isClosed
  have hinv : ∀ m, ∀ z ∈ alphaGraph a p c, (fc c)^[m] z ∈ alphaGraph a p c := by
    rw [h.graph_eq]
    intro m
    induction m with
    | zero => exact fun z hz => hz
    | succ m ih => exact fun z hz => by rw [Function.iterate_succ_apply]; exact ih _ (h.inv_starSet z hz)
  have hfr' : ∀ x ∈ closure W', x ∉ W' → x ∈ alphaGraph a p c := by
    intro x hx hxW
    obtain ⟨z, hz, rfl⟩ := hcl hx
    refine hinv n z (hfr ?_)
    rw [hW.frontier_eq]
    exact ⟨hz, fun h' => hxW ⟨z, h', rfl⟩⟩
  obtain ⟨θ, hθ⟩ := exists_dynRay_eq hn
  set s := Real.exp (green_function c ((fc c)^[n] y)) with hs
  have hsG : eG c < s := Real.exp_lt_exp.2 hn
  -- a ray off the star
  obtain ⟨φ, hφW, hφ⟩ : ∃ φ, dynRay c φ s ∈ W' ∧ ¬ StarAngle a φ := by
    have hcont : Continuous fun φ : ℝ => dynRay c φ s :=
      (continuousOn_dynRay_snd c).comp_continuous (f := fun φ : ℝ => (φ, s)) (by fun_prop) fun φ => ⟨mem_univ _, hsG⟩
    have hO : IsOpen {φ : ℝ | dynRay c φ s ∈ W'} := hWo.preimage hcont
    obtain ⟨φ, h1, h2⟩ := ((countable_starAngle a).dense_compl ℝ).exists_mem_open hO ⟨θ, by show dynRay c θ s ∈ W'; rw [hθ]; exact ⟨y, hy, rfl⟩⟩
    exact ⟨φ, h2, h1⟩
  set L := dynRay c φ '' Ici s with hL
  have hLc : IsPreconnected L := isPreconnected_Ici.image _ ((continuousOn_dynRay_level c φ).mono fun t ht => hsG.trans_le ht)
  have hLW : L ⊆ W' := by
    refine hLc.subset_left_of_subset_union hWo isClosed_closure.isOpen_compl (disjoint_left.2 fun x h1 h2 => h2 (subset_closure h1)) ?_
      ⟨_, ⟨s, self_mem_Ici, rfl⟩, hφW⟩
    rintro _ ⟨t, ht, rfl⟩
    by_contra h'
    rw [mem_union, not_or, mem_compl_iff, not_not] at h'
    exact hφ ((h.dynRay_mem_graph (hsG.trans_le ht)).1 (hfr' _ h'.2 h'.1))
  refine not_isBounded_of_green (c := c) (S := L) (fun M => ⟨dynRay c φ (max s (Real.exp M)), ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩, ?_⟩)
    ((hKc.isBounded.subset (image_mono subset_closure)).subset hLW)
  rw [green_dynRay (hsG.trans_le (le_max_left _ _))]
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))).2 (le_max_right _ _)

/-- **Every piece of depth `0` has a point above the critical level.** -/
theorem exists_ray_point (h : Star c a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) (hG : green_function c 0 < ρ) {y : ℂ} (hy : y ∈ (h.base hp hρ).domain 0) :
    ∃ φ s, eG c < s ∧ s < Real.exp ρ ∧ ¬ StarAngle a φ ∧ dynRay c φ s ∈ (h.base hp hρ).piece 0 y := by
  set B := h.base hp hρ
  by_cases hex : ∃ z ∈ B.piece 0 y, green_function c 0 < green_function c z
  · obtain ⟨z, hz, hzG⟩ := hex
    obtain ⟨φ, hφ⟩ := exists_dynRay_eq hzG
    have hzD := B.piece_subset_domain 0 y hz
    rw [B.domain_zero] at hzD
    have hzρ : green_function c z < ρ := hzD.1
    have hs : eG c < Real.exp (green_function c z) := Real.exp_lt_exp.2 hzG
    refine ⟨φ, _, hs, Real.exp_lt_exp.2 hzρ, fun hS => hzD.2 ?_, by rw [hφ]; exact hz⟩
    have := (h.dynRay_mem_graph hs).2 hS
    rwa [hφ] at this
  · exfalso
    push Not at hex
    have hcl : ∀ z ∈ closure (B.piece 0 y), green_function c z ≤ green_function c 0 := fun z hz =>
      closure_minimal (t := {z | green_function c z ≤ green_function c 0}) hex (isClosed_le (continuous_green_function c) continuous_const) hz
    refine h.no_bounded_region (B.isOpen_piece 0 y) ⟨y, B.mem_piece_self hy⟩ ?_ fun x hx => ?_
    · exact (isBounded_closedBall (x := (0 : ℂ))).subset fun z hz => by
        rw [mem_closedBall, dist_zero_right]; exact norm_le_of_green_le c (hex z hz)
    · by_contra hxΓ
      refine frontier_component_disjoint (B.isOpen_domain 0) hx ?_
      rw [B.domain_zero]
      exact ⟨(hcl x hx.1).trans_lt hG, hxΓ⟩

/-- Two rays of one sector. -/
theorem sector_piece (h : Star c a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) {φ φ' s s' : ℝ} (hoff : ∀ x ∈ uIcc φ φ', ¬ StarAngle a x)
    (hs : eG c < s) (hsρ : s < Real.exp ρ) (hs' : eG c < s') (hsρ' : s' < Real.exp ρ) :
    dynRay c φ' s' ∈ (h.base hp hρ).piece 0 (dynRay c φ s) := by
  set A := (fun q : ℝ × ℝ => dynRay c q.1 q.2) '' (uIcc φ φ' ×ˢ Ioo (eG c) (Real.exp ρ)) with hA
  have hAc : IsPreconnected A := (((convex_uIcc φ φ').prod (convex_Ioo _ _)).isPreconnected).image _
    ((continuousOn_dynRay_snd c).mono (prod_mono (subset_univ _) fun t ht => ht.1))
  refine hAc.subset_connectedComponentIn ⟨(φ, s), ⟨left_mem_uIcc, hs, hsρ⟩, rfl⟩ ?_ ⟨(φ', s'), ⟨right_mem_uIcc, hs', hsρ'⟩, rfl⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht1, ht2⟩, rfl⟩
  rw [(h.base hp hρ).domain_zero]
  refine ⟨?_, fun hm => hoff x hx ((h.dynRay_mem_graph ht1).1 hm)⟩
  show green_function c (dynRay c x t) < ρ
  rw [green_dynRay ht1]
  exact (Real.log_lt_iff_lt_exp ((eG_pos c).trans ht1)).2 ht2

/-- Rays on the two sides of two rays of the star are in different pieces. -/
theorem not_mem_piece_of_between (h : Star c a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) {θ₁ θ₂ φ φ' s s' : ℝ} (h₁ : StarAngle a θ₁) (h₂ : StarAngle a θ₂)
    (h21 : θ₂ < θ₁ + 1) (hφ : θ₁ < φ ∧ φ < θ₂) (hφ' : θ₂ < φ' ∧ φ' < θ₁ + 1) (hs : eG c < s) (hs' : eG c < s') :
    dynRay c φ' s' ∉ (h.base hp hρ).piece 0 (dynRay c φ s) := by
  intro hmem
  set B := h.base hp hρ
  obtain ⟨i, k, rfl⟩ := h₁
  obtain ⟨j, l, rfl⟩ := h₂
  have hD : dynRay c φ s ∈ B.domain 0 := connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩
  have hpc : IsPathConnected (B.piece 0 (dynRay c φ s)) :=
    (B.isOpen_piece 0 _).isConnected_iff_isPathConnected.1 ⟨⟨_, hmem⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (B.mem_piece_self hD) _ hmem
  have hadd : ∀ (i : ℕ) (k : ℤ) (t : ℝ), Real.exp (green_function c 0) < t → E i t = dynRay c (2 ^ i * a + k) t := fun i k t ht => by
    rw [h.eq i t ht]; exact (dynRay_add_int c _ _ ((Real.exp_pos _).trans ht)).symm
  have hlog : ∀ {t}, eG c < t → green_function c 0 < Real.log t ∧ Real.exp (Real.log t) = t := fun {t} ht =>
    ⟨(Real.lt_log_iff_exp_lt ((eG_pos c).trans ht)).2 ht, Real.exp_log ((eG_pos c).trans ht)⟩
  refine continued_curves_noPath c (hφ.1.trans hφ.2) h21 (h.cont i) (h.cont j) (h.lands i) (h.lands j) (hadd i k) (hadd j l)
    (fun t ht => h.green i ht) (fun t ht => h.green j ht) hφ hφ' (hlog hs).1 (hlog hs').1 ⟨γ.toContinuousMap, ?_, ?_, fun t ht => ?_⟩
  · rw [extRay_eq_dynRay, (hlog hs).2]; exact γ.source
  · rw [extRay_eq_dynRay, (hlog hs').2]; exact γ.target
  · have h1 := B.piece_subset_domain 0 _ (hγ t)
    rw [B.domain_zero] at h1
    refine h1.2 ?_
    show γ t ∈ alphaGraph a p c
    rw [h.graph_eq]
    rcases ht with (ht | ⟨t', ht', e⟩) | ⟨t', ht', e⟩
    · exact Or.inl ht
    · exact Or.inr ⟨i, t', ht', e.symm⟩
    · exact Or.inr ⟨j, t', ht', e.symm⟩

end Star

/-- **One sector, or different pieces.** -/
theorem sector_dichotomy {φ φ' : ℝ} (hφ : ¬ StarAngle a φ) (hφ' : ¬ StarAngle a φ') :
    (∃ k : ℤ, ∀ x ∈ uIcc φ (φ' + k), ¬ StarAngle a x) ∨
      ∀ (c α : ℂ) (E : ℕ → ℝ → ℂ) (h : Star c a p E α) (hp : 1 ≤ p) (ρ : ℝ) (hρ : 0 < ρ) (s s' : ℝ), eG c < s → eG c < s' →
        dynRay c φ' s' ∉ (h.base hp hρ).piece 0 (dynRay c φ s) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1
  refine h2 fun c α E h hp ρ hρ s s' hs hs' => ?_
  obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, φ < φ' + k ∧ φ' + k ≤ φ + 1 := by
    refine ⟨⌊φ - φ'⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (φ - φ'), Int.floor_le (φ - φ')]
  obtain ⟨θ₂, h₂, hS₂⟩ := h1 k
  obtain ⟨θ₁, h₁, hS₁⟩ := h1 (k - 1)
  rw [uIcc_of_le k1.le] at h₂
  push_cast at h₁
  rw [uIcc_of_ge (by linarith)] at h₁
  have n1 : θ₂ ≠ φ := fun e => hφ (e ▸ hS₂)
  have n2 : θ₂ ≠ φ' + k := fun e => hφ' (StarAngle.of_add_int (e ▸ hS₂))
  have n3 : θ₁ ≠ φ := fun e => hφ (e ▸ hS₁)
  have n4 : θ₁ ≠ φ' + (k - 1) := fun e => hφ' (StarAngle.of_add_int (l := k - 1) (by push_cast; exact e ▸ hS₁))
  have m1 := lt_of_le_of_ne h₂.1 n1.symm
  have m2 := lt_of_le_of_ne h₂.2 n2
  have m3 := lt_of_le_of_ne h₁.2 n3
  have m4 := lt_of_le_of_ne h₁.1 n4.symm
  have := h.not_mem_piece_of_between hp hρ hS₁ hS₂ (φ := φ) (φ' := φ' + k) (by linarith) ⟨m3, m1⟩ ⟨m2, by linarith⟩ hs hs'
  rwa [dynRay_add_int c φ' k ((eG_pos c).trans hs')] at this

end

end MLC.Quadratic

import Mlc.Research.RaySystem
import Mlc.Research.YoccozDepth

/-!
# The pieces of depth `0` of a system of rays

`sysGraph σ θ c` is the union of the rays of a system (`RaySystem.lean`) with their landing points: finitely many disjoint stars. It is closed and
invariant, so it gives a puzzle (`RaySystem.base`).

* `RaySystem.eq_of_meet`: two rays of a system with a common point are equal.
* `RaySystem.exists_ray_point`: every piece of depth `0` has a point above the critical level, if the critical level is below `ρ`.
* **`RaySystem.mem_piece_iff`**: two rays off the graph are in one piece of depth `0` exactly when no two rays of the system that land together separate
  them (`Cut`). The graph is not connected, so a piece is not one sector. The proof uses Janiszewski's theorem: the stars, each one together with the
  level curve `{G = ρ}`, meet only in this curve.
* `RaySystem.mem_piece_congr`: so the pieces of the rays depend only on the angles and on the pattern of the landing points.

Step R2 of `docs/plans/finitely_renormalizable.md`. By hand: classical.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c c' : ℂ} {A A' : I → ℂ} {E E' : I → ℝ → ℂ} {ρ ρ' : ℝ}

/-- The rays of the system, with the landing points. -/
def sysSet (E : I → ℝ → ℂ) (A : I → ℂ) : Set ℂ := {z | ∃ i, z = A i ∨ ∃ s, 1 < s ∧ z = E i s}

/-- **The graph `Γ_c`** of a system. -/
def sysGraph (σ : I → I) (θ : I → ℝ) (c : ℂ) : Set ℂ := {z | ∃ E A, RaySystem c σ θ E A ∧ z ∈ sysSet E A}

/-- The angles of the system. -/
def SysAngle (θ : I → ℝ) (φ : ℝ) : Prop := ∃ (i : I) (k : ℤ), φ = θ i + k

lemma SysAngle.add_int {φ : ℝ} (h : SysAngle θ φ) (l : ℤ) : SysAngle θ (φ + l) := by
  obtain ⟨i, k, rfl⟩ := h; exact ⟨i, k + l, by push_cast; ring⟩

lemma SysAngle.of_add_int {φ : ℝ} {l : ℤ} (h : SysAngle θ (φ + l)) : SysAngle θ φ := by simpa using h.add_int (-l)

lemma countable_sysAngle [Finite I] (θ : I → ℝ) : {φ | SysAngle θ φ}.Countable := by
  refine (countable_iUnion fun i : I => countable_range fun k : ℤ => θ i + k).mono ?_
  rintro φ ⟨i, k, rfl⟩
  exact mem_iUnion.2 ⟨i, k, rfl⟩

/-- **The rays `i`, `j` separate the angles `φ`, `φ'`** on the circle. -/
def Cut (θ : I → ℝ) (i j : I) (φ φ' : ℝ) : Prop :=
  ∃ k l m : ℤ, θ i + k < φ ∧ φ < θ j + l ∧ θ j + l < φ' + m ∧ φ' + m < θ i + k + 1

/-- The rays with the indices in `P` up to the level `S`, closed. -/
def sysPart (E : I → ℝ → ℂ) (A : I → ℂ) (S : ℝ) (P : Set I) : Set ℂ := ⋃ i ∈ P, closeAt (E i) (A i) '' Icc 1 S

namespace RaySystem

lemma graph_eq (h : RaySystem c σ θ E A) : sysGraph σ θ c = sysSet E A := by
  refine Subset.antisymm ?_ fun z hz => ⟨E, A, h, hz⟩
  rintro z ⟨E', A', h', i, hz⟩
  obtain ⟨e1, e2⟩ := h'.unique h
  rcases hz with rfl | ⟨s, hs, rfl⟩
  · exact ⟨i, Or.inl (by rw [e1])⟩
  · exact ⟨i, Or.inr ⟨s, hs, e2 i s hs⟩⟩

lemma isClosed_sysSet [Finite I] (h : RaySystem c σ θ E A) : IsClosed (sysSet E A) := by
  have e : sysSet E A = ⋃ i, closeAt (E i) (A i) '' Ici 1 := by
    ext z
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨1, self_mem_Ici, by simp [closeAt]⟩
      · exact ⟨s, mem_Ici.2 hs.le, closeAt_of_ne hs.ne'⟩
    · rintro ⟨s, hs, rfl⟩
      rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs
      · exact Or.inl (by simp [closeAt])
      · exact Or.inr ⟨s, hs, closeAt_of_ne hs.ne'⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun i => ?_
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hc := continuousOn_closeAt (h.cont i) (h.lands i)
  set B := green_function c x + 1 with hB
  have hK : IsCompact (closeAt (E i) (A i) '' Icc 1 (max 1 (Real.exp B))) := isCompact_Icc.image_of_continuousOn (hc.mono Icc_subset_Ici_self)
  have hO : IsOpen {y : ℂ | green_function c y < B} := isOpen_lt (continuous_green_function c) continuous_const
  have h1 : x ∈ closure ({y : ℂ | green_function c y < B} ∩ closeAt (E i) (A i) '' Ici 1) :=
    hO.inter_closure ⟨by show green_function c x < B; linarith, hx⟩
  refine image_mono Icc_subset_Ici_self (closure_minimal ?_ hK.isClosed h1)
  rintro _ ⟨hy, s, hs, rfl⟩
  refine ⟨s, ⟨hs, ?_⟩, rfl⟩
  rcases (mem_Ici.1 hs).eq_or_lt with e | h2
  · rw [← e]; exact le_max_left _ _
  · have hy' : green_function c (closeAt (E i) (A i) s) < B := hy
    rw [closeAt_of_ne h2.ne', h.green i h2] at hy'
    exact (((Real.log_lt_iff_lt_exp (by linarith)).1 hy').le).trans (le_max_right _ _)

lemma inv_sysSet (h : RaySystem c σ θ E A) : ∀ z ∈ sysSet E A, fc c z ∈ sysSet E A := by
  rintro z ⟨i, rfl | ⟨s, hs, rfl⟩⟩
  · exact ⟨σ i, Or.inl (h.fixed i)⟩
  · exact ⟨σ i, Or.inr ⟨s ^ 2, one_lt_pow₀ hs two_ne_zero, h.step i s hs⟩⟩

/-- **The puzzle base of a system of rays.** -/
def base [Finite I] (h : RaySystem c σ θ E A) (hρ : 0 < ρ) : PuzzleBase c where
  Γ := sysGraph σ θ c
  ρ := ρ
  ρ_pos := hρ
  closed := by rw [h.graph_eq]; exact h.isClosed_sysSet
  inv := by rw [h.graph_eq]; exact h.inv_sysSet

/-- A ray above the critical level is in the graph exactly when its angle is an angle of the system. -/
lemma dynRay_mem_graph (h : RaySystem c σ θ E A) {φ s : ℝ} (hs : eG c < s) : dynRay c φ s ∈ sysGraph σ θ c ↔ SysAngle θ φ := by
  have hs1 := (one_le_eG c).trans_lt hs
  rw [h.graph_eq]
  constructor
  · rintro ⟨i, e | ⟨s', hs', e⟩⟩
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
    exact ⟨i, Or.inr ⟨s, hs1, by rw [h.eq i s hs]; exact dynRay_add_int c _ _ (by linarith)⟩⟩

/-! ## The rays are disjoint -/

/-- **Two rays of a system with a common point are equal**, and they land together. -/
theorem eq_of_meet (h : RaySystem c σ θ E A) {i j : I} {s s' : ℝ} (hs : 1 < s) (hs' : 1 < s') (e : E i s = E j s') :
    (∀ t, 1 < t → E i t = E j t) ∧ A i = A j := by
  have hss : s = s' := by
    have h1 := h.green i hs
    rw [e, h.green j hs'] at h1
    exact (Real.log_injOn_pos (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) h1).symm
  subst hss
  have hG := one_le_eG c
  have key : ∀ n i j s, 1 < s → eG c < s ^ 2 ^ n → E i s = E j s → ∀ t, 1 < t → eG c < t ^ 2 ^ n → E i t = E j t := by
    intro n
    induction n with
    | zero =>
      intro i j s h1 h2 e t h3 h4
      rw [pow_zero, pow_one] at h2 h4
      rw [h.eq i s h2, h.eq j s h2] at e
      obtain ⟨-, k, hk⟩ := dynRay_eq h2 h2 e
      rw [h.eq i t h4, h.eq j t h4, hk]
      exact dynRay_add_int c _ _ (by linarith)
    | succ n ih =>
      intro i j s h1 h2 e t h3 h4
      set J : Set ℝ := {t | 1 < t ∧ eG c < t ^ 2 ^ (n + 1)} with hJ
      have hJc : IsPreconnected J := by
        refine OrdConnected.isPreconnected ⟨fun x hx y _ z hz => ⟨hx.1.trans_le hz.1, hx.2.trans_le ?_⟩⟩
        exact pow_le_pow_left₀ (by linarith [hx.1]) hz.1 _
      refine hJc.eq_of_sq_eq (f := E i) (g := E j) ((h.cont i).mono fun t ht => ht.1) ((h.cont j).mono fun t ht => ht.1)
        (fun t ht => ?_) (fun {t} ht => h.ne j t ht.1) ⟨h1, h2⟩ e ⟨h3, h4⟩
      have q0 := h.step i s h1
      have q0' := h.step j s h1
      rw [e, q0'] at q0
      have q3 := ih (σ i) (σ j) (s ^ 2) (one_lt_pow₀ h1 two_ne_zero) (by rwa [pow_succ', pow_mul] at h2) q0.symm (t ^ 2)
        (one_lt_pow₀ ht.1 two_ne_zero) (by have := ht.2; rwa [pow_succ', pow_mul] at this)
      have q1 := h.step i t ht.1
      have q2 := h.step j t ht.1
      rw [q3, ← q2, fc_eq, fc_eq] at q1
      show E i t ^ 2 = E j t ^ 2
      linear_combination q1
  have hall : ∀ t, 1 < t → E i t = E j t := fun t ht => by
    obtain ⟨n, hn⟩ := exists_pow_gt hs (eG c)
    obtain ⟨m, hm⟩ := exists_pow_gt ht (eG c)
    refine key (max n m) i j s hs (hn.trans_le ?_) e t ht (hm.trans_le ?_)
    · exact pow_le_pow_right₀ hs.le (Nat.pow_le_pow_right two_pos (le_max_left _ _))
    · exact pow_le_pow_right₀ ht.le (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  refine ⟨hall, tendsto_nhds_unique (h.lands i) ((h.lands j).congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with t ht using (hall t ht).symm

/-- Closed rays that land at different points are disjoint. -/
lemma closeAt_ne (h : RaySystem c σ θ E A) {i j : I} (hij : A i ≠ A j) {s s' : ℝ} (hs : 1 ≤ s) (hs' : 1 ≤ s') :
    closeAt (E i) (A i) s ≠ closeAt (E j) (A j) s' := by
  intro e
  rcases hs.eq_or_lt with rfl | h1 <;> rcases hs'.eq_or_lt with rfl | h2
  · exact hij (by simpa [closeAt] using e)
  · rw [closeAt_of_ne h2.ne', show closeAt (E i) (A i) 1 = A i by simp [closeAt]] at e
    have := h.green j h2
    rw [← e, h.green_alpha] at this
    exact (Real.log_pos h2).ne this
  · rw [closeAt_of_ne h1.ne', show closeAt (E j) (A j) 1 = A j by simp [closeAt]] at e
    have := h.green i h1
    rw [e, h.green_alpha] at this
    exact (Real.log_pos h1).ne this
  · rw [closeAt_of_ne h1.ne', closeAt_of_ne h2.ne'] at e
    exact hij (h.eq_of_meet h1 h2 e).2

/-! ## No bounded region -/

/-- **No bounded region has its frontier in the graph.** -/
theorem no_bounded_region [Finite I] (h : RaySystem c σ θ E A) {W : Set ℂ} (hW : IsOpen W) (hne : W.Nonempty) (hb : Bornology.IsBounded W)
    (hfr : frontier W ⊆ sysGraph σ θ c) : False := by
  by_cases h0 : ∀ y ∈ W, green_function c y = 0
  · have hcl : ∀ y ∈ closure W, green_function c y = 0 := fun y hy =>
      closure_minimal (t := {y | green_function c y = 0}) h0 (isClosed_eq (continuous_green_function c) continuous_const) hy
    refine hne.ne_empty (eq_empty_of_finite_frontier hW hb ((finite_range A).subset fun y hy => ?_))
    have h1 := hfr hy
    rw [h.graph_eq] at h1
    obtain ⟨i, e | ⟨s, hs, e⟩⟩ := h1
    · exact ⟨i, e.symm⟩
    · have h2 := h.green i hs
      rw [← e, hcl y hy.1] at h2
      exact absurd h2 (Real.log_pos hs).ne
  push Not at h0
  obtain ⟨y, hy, hy0⟩ := h0
  have hyp : 0 < green_function c y := lt_of_le_of_ne (green_function_nonneg c y) (Ne.symm hy0)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, green_function c 0 < green_function c ((fc c)^[n] y) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (green_function c 0 / green_function c y) (one_lt_two (α := ℝ))
    refine ⟨n, ?_⟩
    rw [PuzzleBase.green_iterate]
    rwa [div_lt_iff₀ hyp] at hn
  set W' := (fc c)^[n] '' W with hW'
  have hWo : IsOpen W' := isOpenMap_iterate_fc c n _ hW
  have hKc : IsCompact ((fc c)^[n] '' closure W) := hb.isCompact_closure.image (continuous_iterate_fc c n)
  have hcl : closure W' ⊆ (fc c)^[n] '' closure W := closure_minimal (image_mono subset_closure) hKc.isClosed
  have hinv : ∀ m, ∀ z ∈ sysGraph σ θ c, (fc c)^[m] z ∈ sysGraph σ θ c := by
    rw [h.graph_eq]
    intro m
    induction m with
    | zero => exact fun z hz => hz
    | succ m ih => exact fun z hz => by rw [Function.iterate_succ_apply]; exact ih _ (h.inv_sysSet z hz)
  have hfr' : ∀ x ∈ closure W', x ∉ W' → x ∈ sysGraph σ θ c := by
    intro x hx hxW
    obtain ⟨z, hz, rfl⟩ := hcl hx
    refine hinv n z (hfr ?_)
    rw [hW.frontier_eq]
    exact ⟨hz, fun h' => hxW ⟨z, h', rfl⟩⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_dynRay_eq hn
  set s := Real.exp (green_function c ((fc c)^[n] y)) with hs
  have hsG : eG c < s := Real.exp_lt_exp.2 hn
  obtain ⟨φ, hφW, hφ⟩ : ∃ φ, dynRay c φ s ∈ W' ∧ ¬ SysAngle θ φ := by
    have hcont : Continuous fun φ : ℝ => dynRay c φ s :=
      (continuousOn_dynRay_snd c).comp_continuous (f := fun φ : ℝ => (φ, s)) (by fun_prop) fun φ => ⟨mem_univ _, hsG⟩
    have hO : IsOpen {φ : ℝ | dynRay c φ s ∈ W'} := hWo.preimage hcont
    obtain ⟨φ, h1, h2⟩ := ((countable_sysAngle θ).dense_compl ℝ).exists_mem_open hO
      ⟨φ₀, by show dynRay c φ₀ s ∈ W'; rw [hφ₀]; exact ⟨y, hy, rfl⟩⟩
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
theorem exists_ray_point [Finite I] (h : RaySystem c σ θ E A) (hρ : 0 < ρ) (hG : green_function c 0 < ρ) {y : ℂ} (hy : y ∈ (h.base hρ).domain 0) :
    ∃ φ s, eG c < s ∧ s < Real.exp ρ ∧ ¬ SysAngle θ φ ∧ dynRay c φ s ∈ (h.base hρ).piece 0 y := by
  set B := h.base hρ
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

/-! ## Separated rays -/

/-- Rays on the two sides of two rays of the system that land together are in different pieces. -/
theorem not_mem_piece_of_cut [Finite I] (h : RaySystem c σ θ E A) (hρ : 0 < ρ) {i j : I} (hij : A i = A j) {φ φ' s s' : ℝ} (hcut : Cut θ i j φ φ')
    (hs : eG c < s) (hs' : eG c < s') : dynRay c φ' s' ∉ (h.base hρ).piece 0 (dynRay c φ s) := by
  intro hmem
  obtain ⟨k, l, m, h1, h2, h3, h4⟩ := hcut
  rw [← dynRay_add_int c φ' m ((eG_pos c).trans hs')] at hmem
  set B := h.base hρ
  have hD : dynRay c φ s ∈ B.domain 0 := connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩
  have hpc : IsPathConnected (B.piece 0 (dynRay c φ s)) :=
    (B.isOpen_piece 0 _).isConnected_iff_isPathConnected.1 ⟨⟨_, hmem⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (B.mem_piece_self hD) _ hmem
  have hadd : ∀ (i : I) (k : ℤ) (t : ℝ), Real.exp (green_function c 0) < t → E i t = dynRay c (θ i + k) t := fun i k t ht => by
    rw [h.eq i t ht]; exact (dynRay_add_int c _ _ ((Real.exp_pos _).trans ht)).symm
  have hlog : ∀ {t}, eG c < t → green_function c 0 < Real.log t ∧ Real.exp (Real.log t) = t := fun {t} ht =>
    ⟨(Real.lt_log_iff_exp_lt ((eG_pos c).trans ht)).2 ht, Real.exp_log ((eG_pos c).trans ht)⟩
  refine continued_curves_noPath c (h1.trans h2) (h3.trans h4) (h.cont i) (h.cont j) (h.lands i) (hij ▸ h.lands j) (hadd i k) (hadd j l)
    (fun t ht => h.green i ht) (fun t ht => h.green j ht) ⟨h1, h2⟩ ⟨h3, h4⟩ (hlog hs).1 (hlog hs').1 ⟨γ.toContinuousMap, ?_, ?_, fun t ht => ?_⟩
  · rw [extRay_eq_dynRay, (hlog hs).2]; exact γ.source
  · rw [extRay_eq_dynRay, (hlog hs').2]; exact γ.target
  · have h1 := B.piece_subset_domain 0 _ (hγ t)
    rw [B.domain_zero] at h1
    refine h1.2 ?_
    show γ t ∈ sysGraph σ θ c
    rw [h.graph_eq]
    rcases ht with (ht | ⟨t', ht', e⟩) | ⟨t', ht', e⟩
    · exact ⟨i, Or.inl ht⟩
    · exact ⟨i, Or.inr ⟨t', ht', e.symm⟩⟩
    · exact ⟨j, Or.inr ⟨t', ht', e.symm⟩⟩

/-! ## Rays that no star separates -/

/-- If no two rays of the system at the point `a` separate `φ`, `φ'`, there is an arc between them off the rays at `a`. -/
lemma exists_arc {a : ℂ} {φ φ' : ℝ} (hφ : ¬ SysAngle θ φ) (hφ' : ¬ SysAngle θ φ') (hno : ∀ i j, A i = a → A j = a → ¬ Cut θ i j φ φ') :
    ∃ k : ℤ, ∀ x ∈ uIcc φ (φ' + k), ∀ i, A i = a → ∀ l : ℤ, x ≠ θ i + l := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, φ < φ' + k ∧ φ' + k ≤ φ + 1 := by
    refine ⟨⌊φ - φ'⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (φ - φ'), Int.floor_le (φ - φ')]
  obtain ⟨_, h₂, j, hj, l, rfl⟩ := hcon k
  obtain ⟨_, h₁, i, hi, n, rfl⟩ := hcon (k - 1)
  rw [uIcc_of_le k1.le] at h₂
  push_cast at h₁
  rw [uIcc_of_ge (by linarith)] at h₁
  have n1 : θ j + l ≠ φ := fun e => hφ ⟨j, l, e.symm⟩
  have n2 : θ j + l ≠ φ' + k := fun e => hφ' (SysAngle.of_add_int (l := k) ⟨j, l, e.symm⟩)
  have n3 : θ i + n ≠ φ := fun e => hφ ⟨i, n, e.symm⟩
  have n4 : θ i + n ≠ φ' + (k - 1) := fun e => hφ' (SysAngle.of_add_int (l := k - 1) ⟨i, n, by push_cast; exact e.symm⟩)
  refine hno i j hi hj ⟨n, l, k, lt_of_le_of_ne h₁.2 n3, lt_of_le_of_ne h₂.1 n1.symm, lt_of_le_of_ne h₂.2 n2, ?_⟩
  linarith [lt_of_le_of_ne h₁.1 n4.symm]

lemma isCompact_part [Finite I] (h : RaySystem c σ θ E A) (S : ℝ) (P : Set I) : IsCompact (sysPart E A S P) :=
  P.toFinite.isCompact_biUnion fun i _ => isCompact_Icc.image_of_continuousOn ((continuousOn_closeAt (h.cont i) (h.lands i)).mono Icc_subset_Ici_self)

/-- A ray is off the rays of other angles. -/
lemma dynRay_not_mem_part (h : RaySystem c σ θ E A) {S : ℝ} {P : Set I} {φ s : ℝ} (hs : eG c < s) (hφ : ∀ i ∈ P, ∀ l : ℤ, φ ≠ θ i + l) :
    dynRay c φ s ∉ sysPart E A S P := by
  intro hm
  simp only [sysPart, mem_iUnion] at hm
  obtain ⟨i, hi, t, ht, e⟩ := hm
  have hs1 := (one_le_eG c).trans_lt hs
  have h1 := green_dynRay (c := c) (ξ := φ) hs
  rcases ht.1.eq_or_lt with rfl | h2
  · rw [← e, show closeAt (E i) (A i) 1 = A i by simp [closeAt], h.green_alpha] at h1
    exact (Real.log_pos hs1).ne h1
  · rw [closeAt_of_ne h2.ne'] at e
    rw [← e, h.green i h2] at h1
    have h3 := Real.log_injOn_pos (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) h1
    subst h3
    rw [h.eq i t hs] at e
    obtain ⟨-, k, hk⟩ := dynRay_eq hs hs e.symm
    exact hφ i hi k hk

/-- Two rays with an arc between them are joined in the ring between the critical level and `ρ`. -/
lemma joined_of_arc (h : RaySystem c σ θ E A) {P : Set I} {φ φ' s s' : ℝ} {k : ℤ} (harc : ∀ x ∈ uIcc φ (φ' + k), ∀ i ∈ P, ∀ l : ℤ, x ≠ θ i + l)
    (hs : eG c < s) (hsρ : s < Real.exp ρ) (hs' : eG c < s') (hsρ' : s' < Real.exp ρ) :
    dynRay c φ' s' ∈ connectedComponentIn ({z | green_function c z = ρ} ∪ sysPart E A (Real.exp ρ) P)ᶜ (dynRay c φ s) := by
  set R := (fun q : ℝ × ℝ => dynRay c q.1 q.2) '' (uIcc φ (φ' + k) ×ˢ Ioo (eG c) (Real.exp ρ)) with hR
  have hRc : IsPreconnected R := (((convex_uIcc φ (φ' + k)).prod (convex_Ioo _ _)).isPreconnected).image _
    ((continuousOn_dynRay_snd c).mono (prod_mono (subset_univ _) fun t ht => ht.1))
  refine hRc.subset_connectedComponentIn ⟨(φ, s), ⟨left_mem_uIcc, hs, hsρ⟩, rfl⟩ ?_
    ⟨(φ' + k, s'), ⟨right_mem_uIcc, hs', hsρ'⟩, dynRay_add_int c φ' k ((eG_pos c).trans hs')⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht1, ht2⟩, rfl⟩ hm
  rcases hm with hm | hm
  · have hm : green_function c (dynRay c x t) = ρ := hm
    rw [green_dynRay ht1] at hm
    rw [← hm, Real.exp_log ((eG_pos c).trans ht1)] at ht2
    exact lt_irrefl _ ht2
  · exact h.dynRay_not_mem_part ht1 (harc x hx) hm

/-- The level curve above the critical level is connected and compact. -/
lemma level_curve (hG : green_function c 0 < ρ) : IsCompact {z | green_function c z = ρ} ∧ IsPreconnected {z | green_function c z = ρ} := by
  have hs : eG c < Real.exp ρ := Real.exp_lt_exp.2 hG
  have hcont : ContinuousOn (fun φ : ℝ => dynRay c φ (Real.exp ρ)) (Icc 0 1) :=
    ((continuousOn_dynRay_snd c).comp_continuous (f := fun φ : ℝ => (φ, Real.exp ρ)) (by fun_prop) fun φ => ⟨mem_univ _, hs⟩).continuousOn
  have e : {z | green_function c z = ρ} = (fun φ : ℝ => dynRay c φ (Real.exp ρ)) '' Icc 0 1 := by
    ext z
    constructor
    · intro hz
      have hz : green_function c z = ρ := hz
      obtain ⟨φ, hφ⟩ := exists_dynRay_eq (c := c) (z := z) (by rw [hz]; exact hG)
      rw [hz] at hφ
      refine ⟨Int.fract φ, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      show dynRay c (Int.fract φ) (Real.exp ρ) = z
      rw [← hφ, ← dynRay_add_int c (Int.fract φ) ⌊φ⌋ (Real.exp_pos _), Int.fract_add_floor]
    · rintro ⟨φ, -, rfl⟩
      show green_function c (dynRay c φ (Real.exp ρ)) = ρ
      rw [green_dynRay hs, Real.log_exp]
  rw [e]
  exact ⟨isCompact_Icc.image_of_continuousOn hcont, isPreconnected_Icc.image _ hcont⟩

/-- **Rays that no star separates are in one piece of depth `0`.** -/
theorem mem_piece_of_not_cut [Finite I] (h : RaySystem c σ θ E A) (hρ : 0 < ρ) {φ φ' s s' : ℝ} (hφ : ¬ SysAngle θ φ) (hφ' : ¬ SysAngle θ φ')
    (hno : ∀ i j, A i = A j → ¬ Cut θ i j φ φ') (hs : eG c < s) (hsρ : s < Real.exp ρ) (hs' : eG c < s') (hsρ' : s' < Real.exp ρ) :
    dynRay c φ' s' ∈ (h.base hρ).piece 0 (dynRay c φ s) := by
  classical
  have hG : green_function c 0 < ρ := Real.exp_lt_exp.1 (hs.trans hsρ)
  obtain ⟨hCc, hCp⟩ := level_curve hG
  set C : Set ℂ := {z | green_function c z = ρ} with hC
  set x := dynRay c φ s with hx
  set y := dynRay c φ' s' with hy
  have hoffx : ∀ P : Set I, x ∉ C ∪ sysPart E A (Real.exp ρ) P := fun P => by
    refine connectedComponentIn_nonempty_iff.1 ⟨_, h.joined_of_arc (φ' := φ) (s' := s) (k := 0) (P := P) (fun z hz i _ l e => ?_) hs hsρ hs hsρ⟩
    simp only [Int.cast_zero, add_zero, uIcc_self, mem_singleton_iff] at hz
    exact hφ ⟨i, l, by rw [← hz, e]⟩
  have hoffy : ∀ P : Set I, y ∉ C ∪ sysPart E A (Real.exp ρ) P := fun P => by
    refine connectedComponentIn_nonempty_iff.1 ⟨_, h.joined_of_arc (φ' := φ') (s' := s') (k := 0) (P := P) (fun z hz i _ l e => ?_) hs' hsρ' hs' hsρ'⟩
    simp only [Int.cast_zero, add_zero, uIcc_self, mem_singleton_iff] at hz
    exact hφ' ⟨i, l, by rw [← hz, e]⟩
  -- one star after the other
  have key : ∀ F : Finset ℂ, y ∈ connectedComponentIn (C ∪ sysPart E A (Real.exp ρ) {i | A i ∈ F})ᶜ x := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact h.joined_of_arc (k := 0) (fun z _ i hi => absurd hi (by simp)) hs hsρ hs' hsρ'
    | insert a F ha ih =>
      obtain ⟨k, hk⟩ := exists_arc (A := A) (a := a) hφ hφ' fun i j hi hj => hno i j (hi.trans hj.symm)
      have h1 := h.joined_of_arc (P := {i | A i = a}) (fun z hz i hi => hk z hz i hi) hs hsρ hs' hsρ'
      have e1 : C ∪ sysPart E A (Real.exp ρ) {i | A i ∈ insert a F} =
          (C ∪ sysPart E A (Real.exp ρ) {i | A i = a}) ∪ (C ∪ sysPart E A (Real.exp ρ) {i | A i ∈ F}) := by
        ext z
        simp only [sysPart, mem_union, mem_iUnion, mem_ofPred_eq, Finset.mem_insert, exists_prop]
        constructor
        · rintro (h | ⟨i, hi | hi, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr ⟨i, hi, h⟩)
          · exact Or.inr (Or.inr ⟨i, hi, h⟩)
        · rintro ((h | ⟨i, hi, h⟩) | (h | ⟨i, hi, h⟩))
          · exact Or.inl h
          · exact Or.inr ⟨i, Or.inl hi, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨i, Or.inr hi, h⟩
      have e2 : (C ∪ sysPart E A (Real.exp ρ) {i | A i = a}) ∩ (C ∪ sysPart E A (Real.exp ρ) {i | A i ∈ F}) = C := by
        refine Subset.antisymm ?_ fun z hz => ⟨Or.inl hz, Or.inl hz⟩
        rintro z ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact h2
        · exfalso
          simp only [sysPart, mem_iUnion] at h1 h2
          obtain ⟨i, hi, t, ht, rfl⟩ := h1
          obtain ⟨j, hj, t', ht', e⟩ := h2
          refine h.closeAt_ne (i := j) (j := i) (fun e' => ha ?_) ht'.1 ht.1 e
          have hi : A i = a := hi
          have hj : A j ∈ F := hj
          rwa [e', hi] at hj
      rw [e1]
      exact MLC.Foundations.Wind.janiszewski (hCc.union (h.isCompact_part _ _)) (hCc.union (h.isCompact_part _ _)) (by rw [e2]; exact hCp)
        (hoffx _) (hoffx _) (hoffy _) (hoffy _) h1 ih
  have hfin := key (finite_range A).toFinset
  have hall : {i | A i ∈ (finite_range A).toFinset} = univ := by ext i; simp
  rw [hall] at hfin
  set V := connectedComponentIn (C ∪ sysPart E A (Real.exp ρ) univ)ᶜ x with hV
  have hVs : V ⊆ (C ∪ sysPart E A (Real.exp ρ) univ)ᶜ := connectedComponentIn_subset _ _
  have hxV : x ∈ V := mem_connectedComponentIn (hoffx _)
  have hVG : ∀ z ∈ V, green_function c z < ρ := by
    intro z hz
    by_contra hge
    push Not at hge
    have hgx : green_function c x < ρ := by
      rw [hx, green_dynRay hs]; exact (Real.log_lt_iff_lt_exp ((eG_pos c).trans hs)).2 hsρ
    obtain ⟨w, hw, e⟩ := isPreconnected_connectedComponentIn.intermediate_value hxV hz (continuous_green_function c).continuousOn ⟨hgx.le, hge⟩
    exact hVs hw (Or.inl e)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hxV (fun z hz => ?_) hfin
  rw [(h.base hρ).domain_zero]
  refine ⟨hVG z hz, fun hm => ?_⟩
  have hm : z ∈ sysGraph σ θ c := hm
  rw [h.graph_eq] at hm
  refine hVs hz (Or.inr ?_)
  simp only [sysPart, mem_iUnion]
  obtain ⟨i, rfl | ⟨t, ht, rfl⟩⟩ := hm
  · exact ⟨i, mem_univ _, 1, ⟨le_rfl, Real.one_le_exp hρ.le⟩, by simp [closeAt]⟩
  · refine ⟨i, mem_univ _, t, ⟨ht.le, ?_⟩, closeAt_of_ne ht.ne'⟩
    have := hVG _ hz
    rw [h.green i ht] at this
    exact ((Real.log_lt_iff_lt_exp (by linarith)).1 this).le

/-- **The pieces of depth `0`, by angles**: two rays off the graph are in one piece exactly when no two rays of the system that land together separate
them. -/
theorem mem_piece_iff [Finite I] (h : RaySystem c σ θ E A) (hρ : 0 < ρ) {φ φ' s s' : ℝ} (hφ : ¬ SysAngle θ φ) (hφ' : ¬ SysAngle θ φ')
    (hs : eG c < s) (hsρ : s < Real.exp ρ) (hs' : eG c < s') (hsρ' : s' < Real.exp ρ) :
    dynRay c φ' s' ∈ (h.base hρ).piece 0 (dynRay c φ s) ↔ ∀ i j, A i = A j → ¬ Cut θ i j φ φ' :=
  ⟨fun hm _ _ hij hcut => h.not_mem_piece_of_cut hρ hij hcut hs hs' hm, fun hno => h.mem_piece_of_not_cut hρ hφ hφ' hno hs hsρ hs' hsρ'⟩

/-- **The pieces of the rays depend only on the pattern** of the landing points, not on the parameter. -/
theorem mem_piece_congr [Finite I] (h : RaySystem c σ θ E A) (h' : RaySystem c' σ θ E' A') (hpat : ∀ i j, A i = A j ↔ A' i = A' j) (hρ : 0 < ρ)
    (hρ' : 0 < ρ') {φ φ' s s' t t' : ℝ} (hφ : ¬ SysAngle θ φ) (hφ' : ¬ SysAngle θ φ')
    (hs : eG c < s) (hsρ : s < Real.exp ρ) (hs' : eG c < s') (hsρ' : s' < Real.exp ρ)
    (ht : eG c' < t) (htρ : t < Real.exp ρ') (ht' : eG c' < t') (htρ' : t' < Real.exp ρ') :
    dynRay c φ' s' ∈ (h.base hρ).piece 0 (dynRay c φ s) ↔ dynRay c' φ' t' ∈ (h'.base hρ').piece 0 (dynRay c' φ t) := by
  rw [h.mem_piece_iff hρ hφ hφ' hs hsρ hs' hsρ', h'.mem_piece_iff hρ' hφ hφ' ht htρ ht' htρ']
  exact forall₂_congr fun i j => by rw [hpat]

end RaySystem

end

end MLC.Quadratic

import Mlc.Research.RaySystemFamily
import Mlc.Research.GraphFamilyInner

/-!
# Inner pieces of depth `1` stay inner, for the rays at finitely many repelling cycles

The graph `Γ` of a system of rays is not connected, so in a piece of depth `0` several pieces of depth `1` can touch it. But at most one of them touches a
given star `S` of `Γ`: this is `component_unique_of_touch` for `S` and the rest of `f^{-1}(Γ)`.

* `RaySystem.odd`, `RaySystem.neg_not_mem`: `f^{-1}(Γ) ⊆ Γ ∪ -Γ` and `Γ ∩ -Γ = ∅`. Two rays or two points with one image are equal, because the system is
  periodic.
* **`RaySystem.near`**: a piece of depth `1` of a ray that touches `Γ` is the piece of a ray next to `Γ`. Take the star that it touches, and the ray of this
  star next to the given ray.
* **`raySystemInner`**: the systems of one pattern over an open set are an `InnerFamily`. So inner pieces of depth `1` stay inner over a parameter piece
  (`InnerFamily.not_touch_of_not_touch`).

Step R5 of `docs/plans/finitely_renormalizable.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c : ℂ} {A A₀ : I → ℂ} {E : I → ℝ → ℂ} {ρ : ℝ} {p : ℕ}

/-- The angles of a system are finitely many in a bounded interval. -/
lemma finite_sysAngle [Finite I] (P : Set I) (x z : ℝ) : {φ | (∃ i ∈ P, ∃ k : ℤ, φ = θ i + k) ∧ x ≤ φ ∧ φ ≤ z}.Finite := by
  refine (P.toFinite.biUnion (t := fun i => (fun k : ℤ => θ i + k) '' Icc ⌈x - θ i⌉ ⌊z - θ i⌋) fun i _ => (finite_Icc _ _).image _).subset ?_
  rintro φ ⟨⟨i, hi, k, rfl⟩, h1, h2⟩
  exact mem_biUnion hi ⟨k, ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩, rfl⟩

namespace RaySystem

/-- `f^{-1}(Γ) ⊆ Γ ∪ -Γ`. -/
lemma odd (h : RaySystem c σ θ E A) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) {v : ℂ} (hv : fc c v ∈ sysGraph σ θ c) :
    v ∈ sysGraph σ θ c ∨ -v ∈ sysGraph σ θ c := by
  rw [h.graph_eq] at hv ⊢
  have key : ∀ w ∈ sysSet E A, fc c w = fc c v → v ∈ sysSet E A ∨ -v ∈ sysSet E A := fun w hw e => by
    rcases fc_eq_fc_iff.1 e with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ : ∃ j, σ j = i := ⟨σ^[p - 1] i, by rw [← Function.iterate_succ_apply' σ (p - 1) i, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]⟩
  rcases hi with e | ⟨s, hs, e⟩
  · exact key (A j) ⟨j, Or.inl rfl⟩ (by rw [h.fixed, hj, e])
  · have hs' : 1 < Real.sqrt s := by rw [Real.lt_sqrt zero_le_one]; simpa using hs
    exact key (E j (Real.sqrt s)) ⟨j, Or.inr ⟨_, hs', rfl⟩⟩ (by rw [h.step _ _ hs', Real.sq_sqrt (by linarith), hj, e])

/-- Two landing points with one image are equal. -/
lemma point_inj (h : RaySystem c σ θ E A) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) {i j : I} (e : A (σ i) = A (σ j)) : A i = A j := by
  have key : ∀ n, A (σ^[n + 1] i) = A (σ^[n + 1] j) := fun n => by
    induction n with
    | zero => simpa using e
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply' σ (n + 1) j, ← h.fixed, ← h.fixed, ih]
  have := key (p - 1)
  rwa [Nat.sub_add_cancel hp, hper, hper] at this

/-- Two rays with one image are equal. -/
lemma ray_inj (h : RaySystem c σ θ E A) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) {i j : I} (e : ∀ t, 1 < t → E (σ i) t = E (σ j) t) {t : ℝ} (ht : 1 < t) :
    E i t = E j t := by
  have key : ∀ n, ∀ t, 1 < t → E (σ^[n + 1] i) t = E (σ^[n + 1] j) t := fun n => by
    induction n with
    | zero => simpa using e
    | succ n ih =>
      intro t ht
      have ht' : 1 < Real.sqrt t := by rw [Real.lt_sqrt zero_le_one]; simpa using ht
      have h1 := h.step (σ^[n + 1] i) _ ht'
      have h2 := h.step (σ^[n + 1] j) _ ht'
      rw [Real.sq_sqrt (by linarith)] at h1 h2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' σ (n + 1) j, ← h1, ← h2, ih _ ht']
  have := key (p - 1) t ht
  rwa [Nat.sub_add_cancel hp, hper, hper] at this

/-- `Γ ∩ -Γ = ∅`. -/
lemma neg_not_mem (h : RaySystem c σ θ E A) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) {v : ℂ} (hv : v ∈ sysGraph σ θ c) : -v ∉ sysGraph σ θ c := by
  rw [h.graph_eq] at hv ⊢
  have hG : ∀ w : ℂ, green_function c (-w) = green_function c w := fun w => by
    have h1 := PuzzleBase.green_fc (c := c) (-w)
    rw [fc_neg, PuzzleBase.green_fc] at h1; linarith
  obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hv <;> rintro ⟨j, e' | ⟨t, ht, e'⟩⟩ <;> rw [e] at e'
  · have h1 : A i = A j := h.point_inj hp hper (by rw [← h.fixed, ← h.fixed, ← e', fc_neg])
    rw [← h1] at e'; exact h.alpha_ne i (self_eq_neg.1 e'.symm)
  · have h1 := hG (A i)
    rw [e', h.green j ht, h.green_alpha] at h1
    exact (Real.log_pos ht).ne' h1
  · have h1 := hG (E i s)
    rw [e', h.green i hs, h.green_alpha] at h1
    exact (Real.log_pos hs).ne h1
  · have h1 := hG (E i s)
    rw [e', h.green i hs, h.green j ht] at h1
    have h2 := Real.log_injOn_pos (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) h1
    subst h2
    have hs2 : 1 < t ^ 2 := one_lt_pow₀ ht two_ne_zero
    have h3 : E (σ i) (t ^ 2) = E (σ j) (t ^ 2) := by rw [← h.step i t ht, ← h.step j t ht, ← e', fc_neg]
    have h4 := h.ray_inj hp hper (h.eq_of_meet hs2 hs2 h3).1 ht
    rw [← h4] at e'; exact h.ne i t ht (self_eq_neg.1 e'.symm)

/-- The points of the graph move with the parameter. -/
lemma lower [Finite I] (h : RaySystem c σ θ E A) {g : ℂ} (hg : g ∈ sysGraph σ θ c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 c, ∃ g' ∈ sysGraph σ θ x, dist g' g < δ := by
  rw [h.graph_eq] at hg
  obtain ⟨i, rfl | ⟨s, hs, rfl⟩⟩ := hg
  · filter_upwards [h.stable hδ 1] with x hx
    obtain ⟨E', A', h', q1, -⟩ := hx
    exact ⟨A' i, by rw [h'.graph_eq]; exact ⟨i, Or.inl rfl⟩, by rw [dist_eq_norm]; exact q1 i⟩
  · filter_upwards [h.stable hδ s] with x hx
    obtain ⟨E', A', h', -, q2⟩ := hx
    exact ⟨E' i s, by rw [h'.graph_eq]; exact ⟨i, Or.inr ⟨s, hs, rfl⟩⟩, by rw [dist_eq_norm]; exact q2 i s hs le_rfl⟩

/-- Below the level `ρ/2` the graph is the union of a part and the other part. -/
lemma mem_graph_iff_part (h : RaySystem c σ θ E A) (P : Set I) (hρ : 0 < ρ) {z : ℂ} (hz : green_function c z < ρ / 2) :
    z ∈ sysGraph σ θ c ↔ z ∈ sysPart E A (Real.exp ρ) P ∨ z ∈ sysPart E A (Real.exp ρ) Pᶜ := by
  have h1ρ : 1 ≤ Real.exp ρ := Real.one_le_exp hρ.le
  have key : ∀ i, (z = A i ∨ ∃ s, 1 < s ∧ z = E i s) ↔ z ∈ closeAt (E i) (A i) '' Icc 1 (Real.exp ρ) := fun i => by
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨1, ⟨le_rfl, h1ρ⟩, by simp [closeAt]⟩
      · rw [h.green i hs] at hz
        exact ⟨s, ⟨hs.le, ((Real.log_lt_iff_lt_exp (by linarith)).1 (by linarith : Real.log s < ρ)).le⟩, closeAt_of_ne hs.ne'⟩
    · rintro ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | hs1
      · exact Or.inl (by simp [closeAt])
      · exact Or.inr ⟨s, hs1, closeAt_of_ne hs1.ne'⟩
  rw [h.graph_eq]
  simp only [sysPart, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hP : i ∈ P
    · exact Or.inl ⟨i, hP, (key i).1 hi⟩
    · exact Or.inr ⟨i, hP, (key i).1 hi⟩
  · rintro (⟨i, -, hi⟩ | ⟨i, -, hi⟩) <;> exact ⟨i, (key i).2 hi⟩

/-- **One star at a time.** A piece of depth `1` of a ray that touches the graph is the piece of a ray next to the graph. -/
theorem near [Finite I] {W : Set ℂ} (F : GraphFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (h : RaySystem c σ θ E A) (hp : 1 ≤ p)
    (hper : ∀ i, σ^[p] i = i) (hρ : 0 < ρ) (hG : green_function c 0 < ρ / 2) {x s : ℝ} (hx : ¬ SysAngle θ (2 * x)) (hs : eG c < s)
    (hsρ : s < Real.exp (ρ / 2)) (ht : FamTouch (sysGraph σ θ) ρ c (dynRay c x s)) :
    ∃ θ₀ η, SysAngle θ θ₀ ∧ θ₀ < η ∧ (∀ u, θ₀ < u → u ≤ η → ¬ SysAngle θ (2 * u)) ∧ dynRay c η s ∈ famPiece (sysGraph σ θ) ρ 1 c (dynRay c x s) := by
  obtain ⟨g, hg, hgΓ, hgρ⟩ := ht
  -- the star that the piece touches
  obtain ⟨i, hi⟩ : ∃ i, g ∈ closeAt (E i) (A i) '' Icc 1 (Real.exp ρ) := by
    rcases (h.mem_graph_iff_part univ hρ hgρ).1 hgΓ with h1 | h1 <;> simp only [sysPart, mem_iUnion] at h1 <;> obtain ⟨i, -, hi⟩ := h1 <;> exact ⟨i, hi⟩
  set P : Set I := {j | A j = A i} with hP
  set S := sysPart E A (Real.exp ρ) P with hS
  set R := sysPart E A (Real.exp ρ) Pᶜ ∪ {z | -z ∈ sysGraph σ θ c} with hR
  have hiP : i ∈ P := rfl
  have hgS : g ∈ S := mem_biUnion hiP hi
  have h1ρ : 1 ≤ Real.exp ρ := Real.one_le_exp hρ.le
  have hSc : IsClosed S := (h.isCompact_part _ P).isClosed
  have hRc : IsClosed R := (h.isCompact_part _ Pᶜ).isClosed.union ((F.closed c hcW).preimage continuous_neg)
  have hΓS : ∀ z ∈ S, z ∈ sysGraph σ θ c := fun z hz => by
    simp only [hS, sysPart, mem_iUnion] at hz
    obtain ⟨j, -, t, ht, rfl⟩ := hz
    rw [h.graph_eq]
    rcases ht.1.eq_or_lt with rfl | ht1
    · exact ⟨j, Or.inl (by simp [closeAt])⟩
    · exact ⟨j, Or.inr ⟨t, ht1, closeAt_of_ne ht1.ne'⟩⟩
  have hSR : ∀ z ∈ S, z ∉ R := by
    rintro z hz (h1 | h1)
    · simp only [hS, sysPart, mem_iUnion] at hz h1
      obtain ⟨j, hj, t, ht, rfl⟩ := hz
      obtain ⟨k, hk, t', ht', e⟩ := h1
      exact h.closeAt_ne (i := k) (j := j) (fun e' => hk (e'.trans hj)) ht'.1 ht.1 e
    · exact h.neg_not_mem hp hper (hΓS z hz) h1
  -- the domain of depth `1`
  have hdom : {z | (c, z) ∈ famDom (sysGraph σ θ) ρ 1} = {z | green_function c z < ρ / 2 ∧ z ∉ S ∧ z ∉ R} := by
    ext z
    refine (mem_famDom_one_iff (F.inv c hcW) fun v => h.odd hp hper).trans (and_congr_right fun hz => ?_)
    rw [h.mem_graph_iff_part P hρ hz]
    simp only [hR, mem_union, mem_ofPred_eq, not_or, and_assoc]
    exact Iff.rfl
  -- the star is connected below the level
  have hAS : A i ∈ S ∩ {z | green_function c z < ρ / 2} := ⟨mem_biUnion hiP ⟨1, ⟨le_rfl, h1ρ⟩, by simp [closeAt]⟩, by
    show green_function c (A i) < ρ / 2; rw [h.green_alpha]; linarith⟩
  have hconn : IsPreconnected (S ∩ {z | green_function c z < ρ / 2}) := by
    refine isPreconnected_of_forall (A i) fun z hz => ?_
    obtain ⟨hzS, hzG⟩ := hz
    simp only [hS, sysPart, mem_iUnion] at hzS
    obtain ⟨j, hj, t, ht, rfl⟩ := hzS
    have hjA : A j = A i := hj
    refine ⟨closeAt (E j) (A j) '' Icc 1 t, ?_, ⟨1, ⟨le_rfl, ht.1⟩, by simp [closeAt, hjA]⟩, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩,
      isPreconnected_Icc.image _ ((continuousOn_closeAt (h.cont j) (h.lands j)).mono Icc_subset_Ici_self)⟩
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨mem_biUnion hj ⟨u, ⟨hu.1, hu.2.trans ht.2⟩, rfl⟩, ?_⟩
    show green_function c (closeAt (E j) (A j) u) < ρ / 2
    rcases hu.1.eq_or_lt with rfl | hu1
    · rw [show closeAt (E j) (A j) 1 = A j by simp [closeAt], h.green_alpha]; linarith
    · have ht1 := hu1.trans_le hu.2
      have hzG : green_function c (closeAt (E j) (A j) t) < ρ / 2 := hzG
      rw [closeAt_of_ne ht1.ne', h.green j ht1] at hzG
      rw [closeAt_of_ne hu1.ne', h.green j hu1]
      exact (Real.log_le_log (by linarith) hu.2).trans_lt hzG
  -- the angle of the star next to `x`
  set Ψ : ℝ → Prop := fun φ => ∃ j ∈ P, ∃ k : ℤ, φ = θ j + k with hΨ
  have hxΨ : ¬ Ψ x := by
    rintro ⟨j, -, k, rfl⟩
    obtain ⟨l, hl⟩ := h.angle j
    exact hx ⟨σ j, 2 * k - l, by rw [hl]; push_cast; ring⟩
  obtain ⟨θ₀, η, a0, a1, a2, a3, a4⟩ := exists_near_angle_of_finite (Ψ := Ψ) (Θ := SysAngle θ) (finite_sysAngle P)
    (fun x z => (finite_sysAngle univ x z).subset fun φ ⟨⟨j, k, e⟩, h1⟩ => ⟨⟨j, mem_univ _, k, e⟩, h1⟩)
    (fun φ ⟨j, hj, k, e⟩ l => ⟨j, hj, k + l, by rw [e]; push_cast; ring⟩) ⟨θ i, i, hiP, 0, by simp⟩ hxΨ
  have a0' : SysAngle θ θ₀ := by obtain ⟨j, -, k, e⟩ := a0; exact ⟨j, k, e⟩
  refine ⟨θ₀, η, a0', a1, a4, ?_⟩
  have hs1 := (one_le_eG c).trans_lt hs
  have hlog : Real.log s < ρ / 2 := (Real.log_lt_iff_lt_exp (by linarith)).2 hsρ
  have hcl := F.mem_closure_of_near (ρ := ρ) hcW a1 a4 hs hsρ
  -- the ray `θ₀` is in the star
  have hθS : dynRay c θ₀ s ∈ S := by
    obtain ⟨j, hj, k, e⟩ := a0
    refine mem_biUnion hj ⟨s, ⟨hs1.le, hsρ.le.trans (Real.exp_le_exp.2 (by linarith))⟩, ?_⟩
    rw [closeAt_of_ne hs1.ne', h.eq j s hs, e, dynRay_add_int c _ _ (by linarith)]
  unfold famPiece at hg hcl ⊢
  rw [hdom] at hg hcl ⊢
  refine component_unique_of_touch hρ hG hSc hRc hSR hconn ⟨g, hg, hgS, hgρ⟩ ⟨_, hcl, hθS, by rw [green_dynRay hs]; exact hlog⟩ ?_
  have hcont : Continuous fun φ : ℝ => dynRay c φ s :=
    (continuousOn_dynRay_snd c).comp_continuous (f := fun φ : ℝ => (φ, s)) (by fun_prop) fun φ => ⟨mem_univ _, hs⟩
  refine (isPreconnected_Icc.image _ hcont.continuousOn).subset_connectedComponentIn ⟨x, ⟨a2, le_rfl⟩, rfl⟩ ?_ ⟨η, ⟨le_rfl, a2⟩, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨by show green_function c (dynRay c u s) < ρ / 2; rw [green_dynRay hs]; exact hlog,
    h.dynRay_not_mem_part hs fun j hj l e => a3 u (a1.trans_le hu.1) hu.2 ⟨j, hj, l, e⟩⟩

end RaySystem

/-- **The systems of rays of one pattern are an inner family.** -/
theorem raySystemInner [Finite I] {W : Set ℂ} (hW : IsOpen W) (h : ∀ c ∈ W, ∃ E A, RaySystem c σ θ E A ∧ ∀ i j, A i = A j ↔ A₀ i = A₀ j)
    (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) : InnerFamily W (sysGraph σ θ) (SysAngle θ) where
  toGraphFamily := raySystemFamily hW h
  sat := fun _ hc _ hg => (raySystemFamily hW h).sat_of_odd (fun c hc _ hv => by obtain ⟨_, _, h, -⟩ := h c hc; exact h.odd hp hper hv)
    (fun c hc _ hv => by obtain ⟨_, _, h, -⟩ := h c hc; exact h.neg_not_mem hp hper hv) hc hg
  lower := fun c hc _ hg _ hδ => by obtain ⟨_, _, h, -⟩ := h c hc; exact h.lower hg hδ
  near := fun c hc _ hρ hG _ _ hx hs hsρ ht => by
    obtain ⟨_, _, h', -⟩ := h c hc
    exact h'.near (raySystemFamily hW h) hc hp hper hρ hG hx hs hsρ ht

end

end MLC.Quadratic

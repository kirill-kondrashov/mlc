import Mlc.Research.RaySystemFamily
import Mlc.Research.GraphFamilyInner

/-!
# Inner pieces of depth `1` stay inner, for the rays at finitely many repelling cycles

The graph `Γ` of a system of rays is not connected, so in a piece of depth `0` several pieces of depth `1` can touch it. But at most one of them touches a
given star `S` of `Γ`: this is `component_unique_of_touch` for `S` and the rest of `f^{-1}(Γ)`.

The rays can be preperiodic. Then `Γ` can meet `-Γ`, and what is needed is that the system is *saturated*: with a ray at `f(a)` it has the preimage of this
ray at every landing point `a`.

* `Saturated`, `RaySystem.saturated_of_periodic`: the condition, and that a periodic system satisfies it.
* `RaySystem.neg_not_mem_star`: a star does not meet its negative. `RaySystem.mem_star_or_neg`: the preimage of the star at `f(a)` is in the star at `a` and
  its negative, if the system is saturated.
* **`RaySystem.sat`**: near a point of the graph of a saturated system the preimage of the graph is only the graph, also for nearby parameters.
* **`RaySystem.near`**: a piece of depth `1` of a ray that touches `Γ` is the piece of a ray next to `Γ`. Take the star that it touches, and the ray of this
  star next to the given ray.
* **`raySystemInner`**: the saturated systems of one pattern over an open set are an `InnerFamily`. So inner pieces of depth `1` stay inner over a parameter
  piece (`InnerFamily.not_touch_of_not_touch`).
* `RaySystem.neg_not_mem`: for a periodic system `Γ ∩ -Γ = ∅`.

Step R5 of `docs/plans/finitely_renormalizable.md`; step P3 of `docs/plans/preperiodic_rays.md`.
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

/-- **A saturated system.** With a ray `j` at the point `f(A i)` the system has the preimage of this ray at `A i`. The condition depends only on the angles
modulo `1` and on the pattern of the landing points. -/
def Saturated (σ : I → I) (θ : I → ℝ) (A : I → ℂ) : Prop := ∀ i j, A j = A (σ i) → ∃ i', A i' = A i ∧ ∃ k : ℤ, θ (σ i') = θ j + k

lemma Saturated.congr (h : Saturated σ θ A₀) (hA : ∀ i j, A i = A j ↔ A₀ i = A₀ j) : Saturated σ θ A := fun i j e => by
  obtain ⟨i', h1, h2⟩ := h i j ((hA _ _).1 e)
  exact ⟨i', (hA _ _).2 h1, h2⟩

namespace RaySystem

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

/-- **Periodic systems are saturated.** -/
theorem saturated_of_periodic (h : RaySystem c σ θ E A) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) : Saturated σ θ A := fun i j e => by
  have hj : σ (σ^[p - 1] j) = j := by rw [← Function.iterate_succ_apply' σ (p - 1) j, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]
  exact ⟨σ^[p - 1] j, h.point_inj hp hper (by rw [hj, e]), 0, by rw [hj]; simp⟩

/-- Two rays with one angle are equal. -/
lemma ray_eq_of_angle (h : RaySystem c σ θ E A) {i j : I} {k : ℤ} (e : θ i = θ j + k) {t : ℝ} (ht : 1 < t) : E i t = E j t := by
  have h1 := one_le_eG c
  have h2 : eG c < eG c + 1 := lt_add_one _
  refine (h.eq_of_meet (s := eG c + 1) (s' := eG c + 1) (by linarith) (by linarith) ?_).1 t ht
  rw [h.eq _ _ h2, h.eq _ _ h2, e, dynRay_add_int c _ _ (by linarith)]

/-- **A star does not meet its negative.** Two rays `E j`, `-E k` with one image that meet are equal, so `A j = -A k`. -/
theorem neg_not_mem_star (h : RaySystem c σ θ E A) {i : I} {v : ℂ} (hv : v ∈ sysSub E A {j | A j = A i}) : -v ∉ sysSub E A {j | A j = A i} := by
  have hG : ∀ w : ℂ, green_function c (-w) = green_function c w := fun w => by
    have h1 := PuzzleBase.green_fc (c := c) (-w)
    rw [fc_neg, PuzzleBase.green_fc] at h1; linarith
  have h0 : A i ≠ -A i := fun e => h.alpha_ne i (self_eq_neg.1 e)
  obtain ⟨j, hj, e | ⟨s, hs, e⟩⟩ := hv <;> rintro ⟨k, hk, e' | ⟨t, ht, e'⟩⟩ <;> rw [e] at e' <;> have hj : A j = A i := hj <;> have hk : A k = A i := hk
  · exact h0 (by rw [hj, hk] at e'; exact e'.symm)
  · have h1 := hG (A j)
    rw [e', h.green k ht, h.green_alpha] at h1
    exact (Real.log_pos ht).ne' h1
  · have h1 := hG (E j s)
    rw [e', h.green j hs, h.green_alpha] at h1
    exact (Real.log_pos hs).ne h1
  · have h1 := hG (E j s)
    rw [e', h.green j hs, h.green k ht] at h1
    have h2 := Real.log_injOn_pos (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) h1
    subst h2
    have hs2 : 1 < t ^ 2 := one_lt_pow₀ ht two_ne_zero
    have h3 : E (σ j) (t ^ 2) = E (σ k) (t ^ 2) := by rw [← h.step j t ht, ← h.step k t ht, ← e', fc_neg]
    have h4 := (h.eq_of_meet hs2 hs2 h3).1
    have h5 : EqOn (E j) (fun u => -E k u) (Ioi 1) := by
      refine isPreconnected_Ioi.eq_of_sq_eq (h.cont j) (h.cont k).neg (fun u hu => ?_) (fun {u} hu => neg_ne_zero.2 (h.ne k u hu)) ht
        (by rw [← e', neg_neg])
      have q1 := h.step j u hu
      have q2 := h.step k u hu
      rw [h4 _ (one_lt_pow₀ hu two_ne_zero), ← q2, fc_eq, fc_eq] at q1
      show E j u ^ 2 = (-E k u) ^ 2
      linear_combination q1
    have h6 : A j = -A k := tendsto_nhds_unique (h.lands j) ((h.lands k).neg.congr' (by
      filter_upwards [self_mem_nhdsWithin] with u hu using (h5 hu).symm))
    exact h0 (by rw [hj, hk] at h6; exact h6)

/-- **The preimage of a star.** In a saturated system the preimage of the star at `f(A i)` is in the star at `A i` and its negative. -/
theorem mem_star_or_neg (h : RaySystem c σ θ E A) (hsat : Saturated σ θ A) {i : I} {v : ℂ} (hv : fc c v ∈ sysSub E A {j | A j = A (σ i)}) :
    v ∈ sysSub E A {j | A j = A i} ∨ -v ∈ sysSub E A {j | A j = A i} := by
  have key : ∀ w ∈ sysSub E A {j | A j = A i}, fc c w = fc c v → v ∈ sysSub E A {j | A j = A i} ∨ -v ∈ sysSub E A {j | A j = A i} := fun w hw e => by
    rcases fc_eq_fc_iff.1 e with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw
  obtain ⟨j, hj, e | ⟨s, hs, e⟩⟩ := hv
  · exact key (A i) ⟨i, rfl, Or.inl rfl⟩ (by rw [h.fixed, e]; exact Eq.symm hj)
  · obtain ⟨i', h1, k, h2⟩ := hsat i j hj
    have hs' : 1 < Real.sqrt s := by rw [Real.lt_sqrt zero_le_one]; simpa using hs
    exact key (E i' (Real.sqrt s)) ⟨i', h1, Or.inr ⟨_, hs', rfl⟩⟩ (by rw [h.step _ _ hs', Real.sq_sqrt (by linarith), h.ray_eq_of_angle h2 hs, e])

/-- Different stars do not meet. -/
lemma sub_eq_of_mem (h : RaySystem c σ θ E A) {P : Set I} {i : I} {v : ℂ} (hv : v ∈ sysSub E A {j | A j = A i}) (hv' : v ∈ sysSub E A P) :
    ∃ j ∈ P, A j = A i := by
  have key : ∀ {j}, (v = A j ∨ ∃ s, 1 < s ∧ v = E j s) → ∃ t, 1 ≤ t ∧ v = closeAt (E j) (A j) t := by
    rintro j (e | ⟨s, hs, e⟩)
    · exact ⟨1, le_rfl, by simpa [closeAt] using e⟩
    · exact ⟨s, hs.le, by rw [closeAt_of_ne hs.ne']; exact e⟩
  obtain ⟨j, hj, h1⟩ := hv
  obtain ⟨k, hk, h2⟩ := hv'
  obtain ⟨s, hs, e⟩ := key h1
  obtain ⟨t, ht, e'⟩ := key h2
  refine ⟨k, hk, ?_⟩
  by_contra hne
  exact h.closeAt_ne (i := k) (j := j) (fun e' => hne (e'.trans hj)) ht hs (e'.symm.trans e)

/-- **The preimage of the graph near the graph is the graph**, for a saturated system, also for nearby parameters with the same pattern. Near `f(g)` the graph
is one star, and its preimage near `g` is in the star of `g`, because the negative of this star is not near `g`. -/
theorem sat [Finite I] (h : RaySystem c σ θ E A) (hsat : Saturated σ θ A) {W : Set ℂ} (hW : W ∈ 𝓝 c)
    (hsys : ∀ x ∈ W, ∃ E' A', RaySystem x σ θ E' A' ∧ ∀ i j, A' i = A' j ↔ A i = A j) {g : ℂ} (hg : g ∈ sysGraph σ θ c) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c, g), fc q.1 q.2 ∈ sysGraph σ θ q.1 → q.2 ∈ sysGraph σ θ q.1 := by
  rw [h.graph_eq] at hg
  obtain ⟨i, hi⟩ := hg
  have hgS : g ∈ sysSub E A {j | A j = A i} := ⟨i, rfl, hi⟩
  have hfg : fc c g ∈ sysSub E A {j | A j = A (σ i)} := by
    rcases hi with rfl | ⟨s, hs, rfl⟩
    · exact ⟨σ i, rfl, Or.inl (h.fixed i)⟩
    · exact ⟨σ i, rfl, Or.inr ⟨s ^ 2, one_lt_pow₀ hs two_ne_zero, h.step i s hs⟩⟩
  have h1 : fc c g ∉ sysSub E A {j | A j = A (σ i)}ᶜ := fun hm => by
    obtain ⟨j, hj, e⟩ := h.sub_eq_of_mem hfg hm
    exact hj e
  have t1 : Tendsto (fun q : ℂ × ℂ => (q.1, fc q.1 q.2)) (𝓝 (c, g)) (𝓝 (c, fc c g)) := by
    have : Continuous fun q : ℂ × ℂ => (q.1, fc q.1 q.2) := by simp only [fc_eq]; fun_prop
    exact this.tendsto (c, g)
  have t2 : Tendsto (fun q : ℂ × ℂ => (q.1, -q.2)) (𝓝 (c, g)) (𝓝 (c, -g)) :=
    (by fun_prop : Continuous fun q : ℂ × ℂ => (q.1, -q.2)).tendsto (c, g)
  filter_upwards [t1.eventually (h.eventually_not_mem_sub _ h1), t2.eventually (h.eventually_not_mem_sub _ (h.neg_not_mem_star hgS)),
    (continuous_fst.tendsto (c, g)).eventually hW] with q q1 q2 q3 hq
  obtain ⟨E', A', h', hA⟩ := hsys q.1 q3
  rw [h'.graph_eq] at hq ⊢
  have e1 : ∀ k, {j | A' j = A' k} = {j | A j = A k} := fun k => ext fun j => hA j k
  have h2 : fc q.1 q.2 ∈ sysSub E' A' {j | A' j = A' (σ i)} := by
    obtain ⟨j, hj⟩ := hq
    rw [e1]
    by_contra hcon
    exact q1 E' A' h' ⟨j, fun hj' => hcon ⟨j, hj', hj⟩, hj⟩
  rcases h'.mem_star_or_neg (hsat.congr hA) h2 with ⟨j, -, hj⟩ | h3
  · exact ⟨j, hj⟩
  · rw [e1] at h3
    exact absurd h3 (q2 E' A' h')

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

/-- Below the level `ρ` the graph is the union of a part and the other part. -/
lemma mem_graph_iff_part (h : RaySystem c σ θ E A) (P : Set I) (hρ : 0 < ρ) {z : ℂ} (hz : green_function c z < ρ) :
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
theorem near [Finite I] {W : Set ℂ} (F : GraphFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (h : RaySystem c σ θ E A)
    (hsat : ∀ g ∈ sysGraph σ θ c, ∀ᶠ z in 𝓝 g, fc c z ∈ sysGraph σ θ c → z ∈ sysGraph σ θ c) (hρ : 0 < ρ) (hG : green_function c 0 < ρ / 2) {x s : ℝ} (hx : ¬ SysAngle θ (2 * x)) (hs : eG c < s)
    (hsρ : s < Real.exp (ρ / 2)) (ht : FamTouch (sysGraph σ θ) ρ c (dynRay c x s)) :
    ∃ θ₀ η, SysAngle θ θ₀ ∧ θ₀ < η ∧ (∀ u, θ₀ < u → u ≤ η → ¬ SysAngle θ (2 * u)) ∧ dynRay c η s ∈ famPiece (sysGraph σ θ) ρ 1 c (dynRay c x s) := by
  obtain ⟨g, hg, hgΓ, hgρ⟩ := ht
  -- the star that the piece touches
  obtain ⟨i, hi⟩ : ∃ i, g ∈ closeAt (E i) (A i) '' Icc 1 (Real.exp ρ) := by
    rcases (h.mem_graph_iff_part univ hρ (by linarith)).1 hgΓ with h1 | h1 <;> simp only [sysPart, mem_iUnion] at h1 <;> obtain ⟨i, -, hi⟩ := h1 <;> exact ⟨i, hi⟩
  set P : Set I := {j | A j = A i} with hP
  set S := sysPart E A (Real.exp ρ) P with hS
  set R := {z | green_function c z ≤ ρ / 2 ∧ fc c z ∈ sysGraph σ θ c} \ S with hR
  have hiP : i ∈ P := rfl
  have hgS : g ∈ S := mem_biUnion hiP hi
  have h1ρ : 1 ≤ Real.exp ρ := Real.one_le_exp hρ.le
  have hSc : IsClosed S := (h.isCompact_part _ P).isClosed
  have hΓS : ∀ z ∈ S, z ∈ sysGraph σ θ c := fun z hz => by
    simp only [hS, sysPart, mem_iUnion] at hz
    obtain ⟨j, -, t, ht, rfl⟩ := hz
    rw [h.graph_eq]
    rcases ht.1.eq_or_lt with rfl | ht1
    · exact ⟨j, Or.inl (by simp [closeAt])⟩
    · exact ⟨j, Or.inr ⟨t, ht1, closeAt_of_ne ht1.ne'⟩⟩
  have hSR : ∀ z ∈ S, z ∉ R := fun z hz h1 => h1.2 hz
  -- near the star the preimage of the graph is the star, so the rest is closed
  have hRc : IsClosed R := by
    have hT : IsClosed {z | green_function c z ≤ ρ / 2 ∧ fc c z ∈ sysGraph σ θ c} :=
      (isClosed_le (continuous_green_function c) continuous_const).inter ((F.closed c hcW).preimage (continuous_fc c))
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    by_cases hzS : z ∈ S
    · have h1 : z ∉ sysPart E A (Real.exp ρ) Pᶜ := fun h1 => by
        simp only [hS, sysPart, mem_iUnion] at hzS h1
        obtain ⟨j, hj, t, ht, rfl⟩ := hzS
        obtain ⟨k, hk, t', ht', e⟩ := h1
        exact h.closeAt_ne (i := k) (j := j) (fun e' => hk (e'.trans hj)) ht'.1 ht.1 e
      filter_upwards [hsat z (hΓS z hzS), (h.isCompact_part _ Pᶜ).isClosed.isOpen_compl.mem_nhds h1] with w h2 h3 h4
      exact ((h.mem_graph_iff_part P hρ (by linarith [h4.1.1])).1 (h2 h4.1.2)).elim h4.2 h3
    · filter_upwards [hT.isOpen_compl.mem_nhds fun h1 => hz ⟨h1, hzS⟩] with w h2 h3 using h2 h3.1
  -- the domain of depth `1`
  have hdom : {z | (c, z) ∈ famDom (sysGraph σ θ) ρ 1} = {z | green_function c z < ρ / 2 ∧ z ∉ S ∧ z ∉ R} := by
    ext z
    refine mem_famDom_one.trans (and_congr_right fun hz => ⟨fun h1 => ⟨fun h2 => h1 (F.inv c hcW z (hΓS z h2)), fun h2 => h1 h2.1.2⟩, fun h1 h2 => ?_⟩)
    exact h1.2 ⟨⟨hz.le, h2⟩, h1.1⟩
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

/-- **The saturated systems of rays of one pattern are an inner family.** The rays can be preperiodic. -/
theorem raySystemInner [Finite I] {W : Set ℂ} (hW : IsOpen W) (h : ∀ c ∈ W, ∃ E A, RaySystem c σ θ E A ∧ ∀ i j, A i = A j ↔ A₀ i = A₀ j)
    (hsat : Saturated σ θ A₀) : InnerFamily W (sysGraph σ θ) (SysAngle θ) := by
  have hs : ∀ c ∈ W, ∀ g ∈ sysGraph σ θ c, ∀ᶠ q : ℂ × ℂ in 𝓝 (c, g), fc q.1 q.2 ∈ sysGraph σ θ q.1 → q.2 ∈ sysGraph σ θ q.1 := fun c hc g hg => by
    obtain ⟨E, A, h', hA⟩ := h c hc
    refine h'.sat (hsat.congr hA) (hW.mem_nhds hc) (fun x hx => ?_) hg
    obtain ⟨E₁, A₁, h₁, hA₁⟩ := h x hx
    exact ⟨E₁, A₁, h₁, fun i j => (hA₁ i j).trans (hA i j).symm⟩
  exact
  { toGraphFamily := raySystemFamily hW h
    sat := hs
    lower := fun c hc _ hg _ hδ => by obtain ⟨_, _, h, -⟩ := h c hc; exact h.lower hg hδ
    near := fun c hc _ hρ hG _ _ hx hs' hsρ ht => by
      obtain ⟨_, _, h', -⟩ := h c hc
      refine h'.near (raySystemFamily hW h) hc (fun g hg => ?_) hρ hG hx hs' hsρ ht
      have : Tendsto (fun z : ℂ => (c, z)) (𝓝 g) (𝓝 (c, g)) := (by fun_prop : Continuous fun z : ℂ => (c, z)).tendsto g
      exact this.eventually (hs c hc g hg) }

end

end MLC.Quadratic

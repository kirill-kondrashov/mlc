import Mlc.Research.RaySystemTheorem

/-!
# The domain of parameters for a system of preperiodic rays

Let finitely many rays `θ i` of `f_{c₀}`, `c₀ ∈ M`, be mapped into themselves by doubling (`σ`), so that every ray is periodic after `l` steps. Let the
periodic ones land at repelling points, at least two at every point, and let the critical orbit not fall on these points in the first `l` steps.

* `RaySystem.restrict`: the periodic rays are a system. `RaySystem.repelling_tail`: every landing point falls on a repelling cycle after `l` steps.
* `exists_pow_repelling`, `exists_pow_repelling_of_lands`: some power of `f` expands at all the landing points, the preperiodic ones included.
* `exists_raySystem_of_orbit`: if `f_c^n(c)`, `n ≤ l`, is not in the graph of the periodic rays, all the rays of `f_c` are a system, for `c` in `M` or not.
* **`exists_domain_of_preperiodic`**: there is a domain `𝒲 ∋ c₀` over which all the rays are a system, with one pattern. In `M` finitely many points bound
  it, and off `M` it consists of whole parameter rays.

Step P4 of `docs/plans/preperiodic_rays.md`, section 3.3. By hand: classical (the landing points move holomorphically as long as the critical orbit does not
meet them). The proof here has no independent reader.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c c₀ : ℂ} {A : I → ℂ} {E : I → ℝ → ℂ} {p l : ℕ}

/-! ## The periodic rays -/

/-- The indices of the periodic rays. -/
abbrev PerIdx (σ : I → I) (p : ℕ) : Type _ := {i : I // σ^[p] i = i}

/-- The map of the periodic indices. -/
def perMap (σ : I → I) (p : ℕ) (i : PerIdx σ p) : PerIdx σ p :=
  ⟨σ i.1, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', i.2]⟩

/-- The angles of the periodic rays. -/
def perAngle (σ : I → I) (θ : I → ℝ) (p : ℕ) (i : PerIdx σ p) : ℝ := θ i.1

lemma perMap_iterate (n : ℕ) (i : PerIdx σ p) : ((perMap σ p)^[n] i).1 = σ^[n] i.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

lemma perMap_periodic (i : PerIdx σ p) : (perMap σ p)^[p] i = i := Subtype.ext ((perMap_iterate p i).trans i.2)

/-- **The periodic rays of a system are a system.** -/
theorem RaySystem.restrict (h : RaySystem c σ θ E A) :
    RaySystem c (perMap σ p) (perAngle σ θ p) (fun i => E i.1) (fun i => A i.1) where
  cont i := h.cont i.1
  lands i := h.lands i.1
  eq i := h.eq i.1
  step i := h.step i.1
  ne i := h.ne i.1
  rep := by obtain ⟨w, h0, h1⟩ := h.rep; exact ⟨fun i => w i.1, fun i => h0 i.1, fun i => h1 i.1⟩

/-- **The landing points of a system of preperiodic rays fall on repelling cycles.** -/
theorem RaySystem.repelling_tail (h : RaySystem c σ θ E A) (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (i : I) :
    (fc c)^[p] ((fc c)^[l] (A i)) = (fc c)^[l] (A i) ∧ 1 < ‖deriv ((fc c)^[p]) ((fc c)^[l] (A i))‖ := by
  have hit : ∀ n, (fc c)^[n] (A i) = A (σ^[n] i) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h.fixed, Function.iterate_succ_apply']
  rw [hit l]
  exact (h.restrict (p := p)).repelling hp perMap_periodic ⟨σ^[l] i, hpre i⟩

/-- The angle after `n` steps. -/
lemma angle_iterate (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (n : ℕ) (i : I) : ∃ k : ℤ, θ (σ^[n] i) = 2 ^ n * θ i + k := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := hθ (σ^[n] i)
    exact ⟨2 * k + k', by rw [Function.iterate_succ_apply', hk', hk]; push_cast; ring⟩

/-! ## The expansion at the preperiodic landing points -/

/-- **One power of `f` expands at finitely many points that fall on repelling cycles** without meeting the critical point. -/
theorem exists_pow_repelling [Finite I] (hfix : ∀ i, (fc c)^[p] ((fc c)^[l] (A i)) = (fc c)^[l] (A i))
    (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) ((fc c)^[l] (A i))‖) (h0 : ∀ i, ∀ n < l, (fc c)^[n] (A i) ≠ 0) :
    ∃ P, 1 ≤ P ∧ ∀ i, 1 < ‖deriv ((fc c)^[P]) (A i)‖ := by
  have hd : ∀ i N, deriv ((fc c)^[p * N + l]) (A i) = deriv ((fc c)^[p]) ((fc c)^[l] (A i)) ^ N * deriv ((fc c)^[l]) (A i) := fun i N => by
    have h1 : HasDerivAt ((fc c)^[p]) (deriv ((fc c)^[p]) ((fc c)^[l] (A i))) ((fc c)^[l] (A i)) := ((differentiable_fc c).iterate p _).hasDerivAt
    have h2 : HasDerivAt ((fc c)^[l]) (deriv ((fc c)^[l]) (A i)) (A i) := ((differentiable_fc c).iterate l _).hasDerivAt
    rw [Function.iterate_add, Function.iterate_mul]
    exact (HasDerivAt.comp (A i) (HasDerivAt.iterate (hf := h1) (hx := hfix i) (n := N)) h2).deriv
  have hev : ∀ᶠ N : ℕ in atTop, ∀ i, 1 < ‖deriv ((fc c)^[p * N + l]) (A i)‖ := by
    refine eventually_all.2 fun i => ?_
    have hne : 0 < ‖deriv ((fc c)^[l]) (A i)‖ := norm_pos_iff.2 fun e => by
      obtain ⟨n, hn, h⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 e
      exact h0 i n hn h
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (hrep i)).atTop_mul_const hne).eventually_gt_atTop 1] with N hN
    rwa [hd, norm_mul, norm_pow]
  obtain ⟨N, hN, hN1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  rcases Nat.eq_zero_or_pos (p * N + l) with e | e
  · rw [e] at hN
    exact ⟨1, le_rfl, fun i => absurd (hN i) (by simp)⟩
  · exact ⟨_, e, hN⟩

/-- For preperiodic rays of a parameter of `M` one power of `f` expands at all the landing points, if the periodic rays land at repelling points and no
landing point is critical. So `exists_raySystem` applies. -/
theorem exists_pow_repelling_of_lands [Finite I] (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k)
    (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c (θ i) (A i)) (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c)^[p]) (A i)‖)
    (h0 : ∀ i, A i ≠ 0) : ∃ P, 1 ≤ P ∧ ∀ i, 1 < ‖deriv ((fc c)^[P]) (A i)‖ := by
  have hit : ∀ n i, (fc c)^[n] (A i) = A (σ^[n] i) := fun n i => by
    obtain ⟨k, hk⟩ := angle_iterate hθ n i
    exact tendsto_nhds_unique (((hl i).iterate hc n).add_int k) (hk ▸ hl (σ^[n] i))
  exact exists_pow_repelling (p := p) (l := l) (fun i => by rw [hit, hit, hpre]) (fun i => by rw [hit]; exact hrep _ (hpre i))
    fun i n _ => by rw [hit]; exact h0 _

/-! ## The system over a parameter whose critical orbit misses the periodic rays -/

/-- **All the rays are a system** if the periodic ones are, and the critical value does not fall on them in the first `l` steps. -/
theorem exists_raySystem_of_orbit [Finite I] (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i)
    (h : ∃ E' A', RaySystem c (perMap σ p) (perAngle σ θ p) E' A') (hc : ∀ n ≤ l, (fc c)^[n] c ∉ sysGraph (perMap σ p) (perAngle σ θ p) c) :
    ∃ E A, RaySystem c σ θ E A := by
  obtain ⟨E', A', H⟩ := h
  by_cases hcM : c ∈ MandelbrotSet
  · have hG : eG c = 1 := exp_green_zero_of_mem hcM
    have hland : ∀ i, Lands c (θ i) (lp c (θ i)) := fun i => by
      obtain ⟨k, hk⟩ := angle_iterate hθ l i
      obtain ⟨k', hk'⟩ := angle_iterate hθ p (σ^[l] i)
      rw [hpre] at hk'
      refine exists_lands_of_per (N := l) hcM hp ⟨k - 2 ^ p * k - k', ?_⟩
      push_cast
      linear_combination -(2 ^ p - 1 : ℝ) * hk - hk'
    -- the periodic rays land at the points of the system
    have hA' : ∀ j : PerIdx σ p, lp c (θ j.1) = A' j := fun j => by
      refine tendsto_nhds_unique (hland j.1) ((H.lands j).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs using H.eq j s (by rw [hG]; exact hs)
    have hit : ∀ n i, (fc c)^[n] (lp c (θ i)) = lp c (θ (σ^[n] i)) := fun n i => by
      obtain ⟨k, hk⟩ := angle_iterate hθ n i
      exact tendsto_nhds_unique (((hland i).iterate hcM n).add_int k) (hk ▸ hland (σ^[n] i))
    have h0 : ∀ i, lp c (θ i) ≠ 0 := fun i e => by
      have h1 := hit (l + 1) i
      rw [e, Function.iterate_succ_apply, fc_zero_eq, Function.iterate_succ_apply'] at h1
      refine hc l le_rfl ?_
      rw [h1, H.graph_eq]
      exact ⟨perMap σ p ⟨σ^[l] i, hpre i⟩, Or.inl (hA' (perMap σ p ⟨σ^[l] i, hpre i⟩))⟩
    obtain ⟨P, hP, hP'⟩ := exists_pow_repelling_of_lands hcM hθ hpre hland (fun i hi => by
      rw [hA' ⟨i, hi⟩]; exact (H.repelling hp perMap_periodic ⟨i, hi⟩).2) h0
    exact ⟨_, _, exists_raySystem hcM hθ hland hP hP'⟩
  · obtain ⟨ξ, r, hr, e⟩ := exists_paraRay_of_not_mem hcM
    obtain ⟨-, -, her, hcray, -⟩ := exterior_levels hr e
    refine exists_raySystem_of_exterior hr e hθ fun i k hk => hc l le_rfl ?_
    obtain ⟨k', hk'⟩ := angle_iterate hθ l i
    have h1 := iterate_dynRay c l ξ r her
    rw [hcray] at h1
    rw [h1, H.dynRay_mem_graph (her.trans_le (le_self_pow₀ hr.le (by positivity)))]
    refine ⟨⟨σ^[l] i, hpre i⟩, -(2 ^ l * k + k'), ?_⟩
    show _ = θ (σ^[l] i) + _
    rw [hk', hk]; push_cast; ring

/-! ## The domain -/

lemma continuous_iterate_value (n : ℕ) : Continuous fun x : ℂ => (fc x)^[n] x := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    simp only [Function.iterate_succ_apply', fc_eq]
    exact (ih.pow 2).add continuous_id

/-- **The system of preperiodic rays over a domain of parameters.** Let `c₀ ∈ M`, and let the rays `θ i` of `f_{c₀}` land at `A i`, with `σ^l(i)` periodic
for every `i`. Let the periodic ones land at repelling points, at least two at every point, and let `f^n(c₀)`, `n ≤ l`, be none of these points. Then there
are an open connected set `𝒲 ∋ c₀` and a finite set `Y` with:

* `M ∩ cl 𝒲 ⊆ 𝒲 ∪ Y`;
* if a point of a parameter ray is in `𝒲`, the whole parameter ray is in `𝒲`;
* for every `c ∈ 𝒲`, in `M` or not, `f_c` has the system of the rays `θ i`, and the same rays land together as for `c₀`. -/
theorem exists_domain_of_preperiodic [Finite I] (hc : c₀ ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p)
    (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c₀ (θ i) (A i)) (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c₀)^[p]) (A i)‖)
    (hcA : ∀ i, σ^[p] i = i → ∀ n ≤ l, (fc c₀)^[n] c₀ ≠ A i)
    (htwo : ∀ i, σ^[p] i = i → ∃ j, σ^[p] j = j ∧ A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) :
    ∃ (W Y : Set ℂ), IsOpen W ∧ IsPreconnected W ∧ c₀ ∈ W ∧ Y.Finite ∧ closure W ∩ MandelbrotSet ⊆ W ∪ Y ∧
      (∀ y ∈ Y, y ∈ MandelbrotSet ∧ y ∉ W) ∧ (Nonempty I → Y.Nonempty) ∧ (∀ ξ r r' : ℝ, 1 < r → 1 < r' → paraRay ξ r ∈ W → paraRay ξ r' ∈ W) ∧
      ∀ c ∈ W, ∃ E A', RaySystem c σ θ E A' ∧ ∀ i j, A' i = A' j ↔ A i = A j := by
  set τ := perMap σ p with hτ
  set η := perAngle σ θ p with hη
  have hθ' : ∀ i, ∃ k : ℤ, η (τ i) = 2 * η i + k := fun i => hθ i.1
  have hl' : ∀ i : PerIdx σ p, Lands c₀ (η i) (A i.1) := fun i => hl i.1
  have hrep' : ∀ i : PerIdx σ p, 1 < ‖deriv ((fc c₀)^[p]) (A i.1)‖ := fun i => hrep i.1 i.2
  have H₀ := exists_raySystem hc hθ' hl' hp hrep'
  -- the domain of the periodic rays
  obtain ⟨W₀, Y₀, hWo, -, hcW₀, hY₀, hcl₀, hYM₀, hYn₀, hWr₀, hsys₀⟩ := exists_domain_of_raySystem hc hθ' hp perMap_periodic hl' hrep'
    (fun i e => hcA i.1 i.2 0 (Nat.zero_le _) e.symm) fun i => by
      obtain ⟨j, hj, h1, h2⟩ := htwo i.1 i.2
      exact ⟨⟨j, hj⟩, h1, h2⟩
  set V : Set ℂ := {x | x ∈ W₀ ∧ ∀ n ≤ l, (fc x)^[n] x ∉ sysGraph τ η x} with hV
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨E', A', H, -⟩ := hsys₀ x hx.1
    have h1 : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range (l + 1), (fc y)^[n] y ∉ sysGraph τ η y := by
      refine (Finset.eventually_all _).2 fun n hn => ?_
      have h2 : Tendsto (fun y : ℂ => (y, (fc y)^[n] y)) (𝓝 x) (𝓝 (x, (fc x)^[n] x)) :=
        (continuous_id.prodMk (continuous_iterate_value n)).tendsto x
      exact h2.eventually (H.eventually_not_mem_sysGraph (hx.2 n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))))
    filter_upwards [hWo.mem_nhds hx.1, h1] with y hy hy'
    exact ⟨hy, fun n hn => hy' n (Finset.mem_range.2 (Nat.lt_succ_iff.2 hn))⟩
  -- a point of the critical orbit in the graph is a landing point, for a parameter of `M`
  have hpt : ∀ {x : ℂ} {E' A'}, x ∈ MandelbrotSet → RaySystem x τ η E' A' → ∀ n, (fc x)^[n] x ∈ sysGraph τ η x → ∃ i, (fc x)^[n] x = A' i :=
    fun {x E' A'} hxM H n hn => by
      rw [H.graph_eq] at hn
      obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hn
      · exact ⟨i, e⟩
      · have h1 : x ∈ K x := by
          have := iterate_mem_K (n := 1) (zero_mem_K hxM)
          rwa [Function.iterate_one, fc_zero_eq] at this
        have h2 := (green_function_eq_zero_iff_mem_K x _).2 (iterate_mem_K (n := n) h1)
        rw [e, H.green i hs] at h2
        exact absurd h2 (Real.log_pos hs).ne'
  have hcV : c₀ ∈ V := ⟨hcW₀, fun n hn hmem => by
    obtain ⟨i, e⟩ := hpt hc H₀ n hmem
    exact hcA i.1 i.2 n hn e⟩
  have hex : ∀ c ∈ V, ∃ E A', RaySystem c σ θ E A' := fun c hcV => by
    obtain ⟨E', A', H, -⟩ := hsys₀ c hcV.1
    exact exists_raySystem_of_orbit hθ hp hpre ⟨E', A', H⟩ hcV.2
  set W := connectedComponentIn V c₀ with hW
  have hWV : W ⊆ V := connectedComponentIn_subset _ _
  have hcW : c₀ ∈ W := mem_connectedComponentIn hcV
  have h₀ : ∃ E, RaySystem c₀ σ θ E A := by
    obtain ⟨E, A', H⟩ := hex c₀ hcV
    have : A' = A := funext fun i => by
      refine tendsto_nhds_unique (H.lands i) ((hl i).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (H.eq i s (by rw [show eG c₀ = 1 from exp_green_zero_of_mem hc]; exact hs)).symm
    exact ⟨E, this ▸ H⟩
  obtain ⟨E₀, h₀⟩ := h₀
  refine ⟨W, Y₀ ∪ (tailP l p ∩ (MandelbrotSet \ W)), hVo.connectedComponentIn, isPreconnected_connectedComponentIn, hcW,
    hY₀.union ((finite_tailP l hp).inter_of_left _), ?_, ?_, fun ⟨i⟩ => (hYn₀ ⟨⟨σ^[l] i, hpre i⟩⟩).mono subset_union_left, ?_,
    RaySystem.pattern_of_isPreconnected isPreconnected_connectedComponentIn (fun c hc => hex c (hWV hc)) hcW h₀⟩
  · rintro x ⟨hx, hxM⟩
    by_cases hxW : x ∈ W
    · exact Or.inl hxW
    rcases hcl₀ ⟨closure_mono (fun y hy => (hWV hy).1) hx, hxM⟩ with hx₀ | hx₀
    · have hxV : x ∉ V := frontier_component_disjoint hVo ⟨hx, by rwa [hVo.connectedComponentIn.interior_eq]⟩
      obtain ⟨n, hn, hmem⟩ : ∃ n ≤ l, (fc x)^[n] x ∈ sysGraph τ η x := by
        by_contra h
        push Not at h
        exact hxV ⟨hx₀, h⟩
      obtain ⟨E', A', H, -⟩ := hsys₀ x hx₀
      obtain ⟨i, e⟩ := hpt hxM H n hmem
      exact Or.inr (Or.inr ⟨tailP_mono hn p (mem_tailP (H.repelling hp perMap_periodic i).1 e), hxM, hxW⟩)
    · exact Or.inr (Or.inl hx₀)
  · rintro y (hy | hy)
    · exact ⟨(hYM₀ y hy).1, fun h => (hYM₀ y hy).2 (hWV h).1⟩
    · exact hy.2
  · intro ξ r r' hr hr' hmem
    have hray : IsPreconnected (paraRay ξ '' Ioi 1) := isPreconnected_Ioi.image _
      (continuousOn_paraRay_joint.comp (f := fun s : ℝ => (ξ, s)) (by fun_prop) fun s hs => hs)
    -- on a parameter ray the condition depends only on the angle
    have hang : ∀ s, 1 < s → paraRay ξ s ∈ W₀ → ∀ n, ((fc (paraRay ξ s))^[n] (paraRay ξ s) ∈ sysGraph τ η (paraRay ξ s) ↔ SysAngle η (2 ^ n * ξ)) :=
      fun s hs hsW n => by
        obtain ⟨E', A', H, -⟩ := hsys₀ _ hsW
        obtain ⟨-, -, her, hcray, -⟩ := exterior_levels hs rfl
        have h1 := iterate_dynRay (paraRay ξ s) n ξ s her
        rw [hcray] at h1
        rw [h1, H.dynRay_mem_graph (her.trans_le (le_self_pow₀ hs.le (by positivity)))]
    have hsub : paraRay ξ '' Ioi 1 ⊆ V := by
      rintro _ ⟨s, hs, rfl⟩
      have hsW := hWr₀ ξ r s hr hs (hWV hmem).1
      exact ⟨hsW, fun n hn h => (hWV hmem).2 n hn ((hang r hr (hWV hmem).1 n).2 ((hang s hs hsW n).1 h))⟩
    have h1 := hray.subset_connectedComponentIn ⟨r, hr, rfl⟩ hsub ⟨r', hr', rfl⟩
    rwa [← connectedComponentIn_eq hmem] at h1

end

end MLC.Quadratic

import MlcUnconditional.TwoGraphs
import MlcUnconditional.RayDomain
import Mlc.Research.RenormalizationTower
import Mlc.Research.RayPeriod

/-!
# Two graphs at a parameter where the puzzle does not shrink

Let `c ∈ M` be a limit of parameters off `M`, with all cycles repelling, let the critical orbit not fall on a cycle, and let `c` not be ray-separable. A **frame** at `c` (`Frame c`) is:

* a graph `G` of periodic rays whose critical pieces have a first return `q > 1`;
* a larger graph `J`, over the same domain `W` of parameters. The set `P` of its rays consists of those that land at the landing points of `G`;
* from some depth on the critical pieces of `J` are not corners at rays of `P` (`inner`), and no piece of `J` is a corner at a ray of `P` and at another ray (`apart`).

**`exists_frame`**: a frame exists. For `J` add to `G` finitely many rays that separate `0` from `f^p(0)`, where `p` is the period of the rays of `G` (`RayGraph.exists_separating`). If the critical pieces
of all depths are corners at a ray of `P`, then `f^p(0)` is in all of them, since all periodic rays at one point have one period (`fixed_of_lands`). The return `q` can be larger than any given number (`exists_frame_gt`). Nothing of the external project is imported.

This replaces the renormalization domains `X`, `V` of two levels in Dudko's proof of the decoration theorem (arXiv:1004.0633, Lemma 4.4).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Necklace

open Quadratic

noncomputable section

section sub
variable {I I' : Type*} {σ : I → I} {σ' : I' → I'} {θ : I → ℝ} {A A₀ : I → ℂ} {E : I → ℝ → ℂ} {x : ℂ}

/-- A part of a system of rays. -/
lemma _root_.MLC.Quadratic.RaySystem.comp (h : RaySystem x σ θ E A) (ι : I' → I) (hι : ∀ i, σ (ι i) = ι (σ' i)) : RaySystem x σ' (fun i => θ (ι i)) (fun i => E (ι i)) (fun i => A (ι i)) where
  cont i := h.cont _
  lands i := h.lands _
  eq i := h.eq _
  step i s hs := by rw [h.step _ _ hs, hι]
  ne i := h.ne _
  rep := by
    obtain ⟨w, h1, h2⟩ := h.rep
    exact ⟨fun i => w (ι i), fun i => h1 _, fun i => by have := h2 (ι i); rw [hι] at this; exact this⟩

lemma sysSet_comp (ι : I' → I) : sysSet (fun i => E (ι i)) (fun i => A (ι i)) ⊆ sysSet E A := by
  rintro z ⟨i, hi⟩; exact ⟨ι i, hi⟩

lemma iterate_comp {ι : I' → I} (hι : ∀ i, σ (ι i) = ι (σ' i)) (n : ℕ) (i : I') : σ^[n] (ι i) = ι (σ'^[n] i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hι, Function.iterate_succ_apply']

/-- Two parts of a system with different landing points are disjoint. -/
lemma disjoint_sysSet {I₁ I₂ : Type*} (h : RaySystem x σ θ E A) (ι₁ : I₁ → I) (ι₂ : I₂ → I) (hne : ∀ i j, A (ι₁ i) ≠ A (ι₂ j)) :
    Disjoint (sysSet (fun i => E (ι₁ i)) (fun i => A (ι₁ i))) (sysSet (fun i => E (ι₂ i)) (fun i => A (ι₂ i))) := by
  refine disjoint_left.2 ?_
  rintro z ⟨i, h1⟩ ⟨j, h2⟩
  have hG := fun i => h.green_alpha i
  rcases h1 with e₁ | ⟨s, hs, e₁⟩ <;> rcases h2 with e | ⟨s', hs', e⟩ <;> rw [e₁] at e
  · exact hne i j e
  · have := hG (ι₁ i)
    rw [show A (ι₁ i) = E (ι₂ j) s' from e, h.green _ hs'] at this; exact (Real.log_pos hs').ne' this
  · have := hG (ι₂ j)
    rw [show A (ι₂ j) = E (ι₁ i) s from e.symm, h.green _ hs] at this; exact (Real.log_pos hs).ne' this
  · exact hne i j (h.eq_of_meet hs hs' e).2

end sub

/-- **A frame**: two graphs of rays over one domain of parameters, see the head of the file. -/
structure Frame (c : ℂ) where
  W : Set ℂ
  Y : Set ℂ
  n : ℕ
  σ : Fin n → Fin n
  θ : Fin n → ℝ
  p : ℕ
  J : Type
  fin : Finite J
  τ : J → J
  η : J → ℝ
  r : ℕ
  P : Set J
  q : ℕ
  hcM : c ∈ MandelbrotSet
  hWo : IsOpen W
  hcW : c ∈ W
  hY : Y.Finite
  hcl : closure W ∩ MandelbrotSet ⊆ W ∪ Y
  conv : RayConvex W r
  hWr : ∀ ξ r r' : ℝ, 1 < r → 1 < r' → paraRay ξ r ∈ W → paraRay ξ r' ∈ W
  hn : 1 ≤ n
  hp : 1 ≤ p
  hr : 1 ≤ r
  hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k
  hper : ∀ i, σ^[p] i = i
  hη : ∀ i, ∃ k : ℤ, η (τ i) = 2 * η i + k
  hτ : ∀ i, τ^[r] i = i
  sysG : ∀ x ∈ W, ∃ E A, RaySystem x σ θ E A ∧ ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k
  sysJ : ∀ x ∈ W, ∃ E A, RaySystem x τ η E A
  FG : InnerFamily W (sysGraph σ θ) (SysAngle θ)
  FJ : InnerFamily W (sysGraph τ η) (SysAngle η)
  sub : ∀ x ∈ W, sysGraph σ θ x ⊆ sysGraph τ η x
  mapP : ∀ j ∈ P, τ j ∈ P
  nearG : ∀ w ∈ W, w ∈ MandelbrotSet → ∀ u ∈ sysGraph σ θ w, green_function w u = 0 → ∀ m, ∀ᶠ q : ℂ × ℂ in 𝓝 (w, u), q.1 ∈ MandelbrotSet → q ∈ famDom (sysGraph τ η) 1 m →
    ∃ j ∈ P, q.2 ∈ corner (sysGraph τ η) (SysAngle η) 1 m q.1 (η j)
  nearJ : ∀ w ∈ W, w ∈ MandelbrotSet → ∀ u ∈ sysGraph τ η w, green_function w u = 0 → ∀ m,
    (∀ᶠ q : ℂ × ℂ in 𝓝 (w, u), q.1 ∈ MandelbrotSet → q ∈ famDom (sysGraph τ η) 1 m → ∃ j ∈ P, q.2 ∈ corner (sysGraph τ η) (SysAngle η) 1 m q.1 (η j)) ∨
    ∀ᶠ q : ℂ × ℂ in 𝓝 (w, u), q.1 ∈ MandelbrotSet → q ∈ famDom (sysGraph τ η) 1 m → ∃ j ∉ P, q.2 ∈ corner (sysGraph τ η) (SysAngle η) 1 m q.1 (η j)
  inner : ∃ M, ∀ j ∈ P, (0 : ℂ) ∉ corner (sysGraph τ η) (SysAngle η) 1 M c (η j)
  apart : ∃ M, ∀ j ∈ P, ∀ k ∉ P, Disjoint (corner (sysGraph τ η) (SysAngle η) 1 M c (η j)) (corner (sysGraph τ η) (SysAngle η) 1 M c (η k))
  one_lt : 1 < q
  ret : ∀ N, (fc c)^[q] 0 ∈ famPiece (sysGraph σ θ) 1 N c 0
  sep : ∀ j, 0 < j → j < q → ∃ N, (fc c)^[j] 0 ∉ famPiece (sysGraph σ θ) 1 N c 0

/-- **The root of unity of a given periodic ray** at a repelling point. -/
lemma exists_root_of_ray {c : ℂ} (hc : c ∈ MandelbrotSet) {n : ℕ} {z : ℂ} (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) (hmin : Function.minimalPeriod (fc c) z = n) {θ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hj : ∃ j : ℤ, (2 : ℝ) ^ k * θ = θ + j) (hl : Lands c θ z) :
    ∃ (m : ℕ) (w : ℂ), 1 ≤ m ∧ n * m ∣ k ∧ (∃ j : ℤ, (2 : ℝ) ^ (n * m) * θ = θ + j) ∧ (∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n * m ∣ i) ∧ RayTurn c z θ (((n * m : ℕ) : ℝ) * Real.log 2) w ∧
      CycleRoot c z n (deriv ((fc c)^[n]) z * Complex.exp (-(w / m))) := by
  obtain ⟨Q, hQ, hper, hex⟩ := exists_exact_period hk hj
  obtain ⟨m, rfl⟩ : n ∣ Q := by
    obtain ⟨j, hj⟩ := hper
    rw [← hmin]
    exact Function.IsPeriodicPt.minimalPeriod_dvd (iterate_fixed_of_landing hc hj hl)
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h => by simp [h] at hQ
  obtain ⟨w, hw, -⟩ := exists_rayTurn hc hm hz hrep hper hex hl
  exact ⟨m, w, hm, hex k hj, hper, hex, hw, θ, m, w, hm, hper, hex, hl, hw, rfl⟩

/-- All periodic rays at a repelling point have the period of one of them. -/
lemma fixed_of_lands {c : ℂ} (hc : c ∈ MandelbrotSet) (hrep : ∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) {t x : ℝ} {z : ℂ}
    (ht : ∃ m : ℤ, (2 : ℝ) ^ n * t = t + m) (hx : ∃ m : ℤ, (2 : ℝ) ^ r * x = x + m) (h1 : Lands c t z) (h2 : Lands c x z) :
    ∃ m : ℤ, (2 : ℝ) ^ n * x = x + m := by
  have hfix : (fc c)^[n] z = z := by obtain ⟨m, hm⟩ := ht; exact iterate_fixed_of_landing hc hm h1
  set n₀ := Function.minimalPeriod (fc c) z with hn₀
  have hn1 : 1 ≤ n₀ := Function.minimalPeriod_pos_of_mem_periodicPts ⟨n, hn, hfix⟩
  have hz : (fc c)^[n₀] z = z := Function.iterate_minimalPeriod
  have hr' := hrep n₀ hn1 z hz
  obtain ⟨m, w, hm, hd, hper, hex, hw, hR⟩ := exists_root_of_ray hc hz hr' rfl hn ht h1
  obtain ⟨m', w', hm', -, hper', hex', hw', hR'⟩ := exists_root_of_ray hc hz hr' rfl hr hx h2
  have h3 := (rayTurn_spec hc hz hr' hm hper hex h1 hw).1
  rw [hR.unique hc hz hr' hR'] at h3
  obtain ⟨d, hd⟩ := hd
  rw [hd]
  exact exists_period_mul (ray_period_of_pow_eq_one hc hz hr' hm' hper' hex' h2 hw' h3) d

/-- **A frame exists** at every parameter that is regular and not ray-separable; its return time is as large as we like. -/
theorem exists_frame_gt {c : ℂ} (hc : c ∈ MandelbrotSet) (hcl : c ∈ closure (MandelbrotSet : Set ℂ)ᶜ) (h0 : Reg c 0)
    (hrep : ∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖) (hns : ¬ RaySeparable c) (D : ℕ) : ∃ F : Frame c, D < F.q := by
  classical
  obtain ⟨G, hG⟩ := RayGraph.exists_separating hc hrep hcl h0 (D + 1)
  obtain ⟨H, hH⟩ := RayGraph.exists_separating hc hrep hcl h0 G.p
  -- the union
  let J := Fin G.n ⊕ Fin H.n
  let τ : J → J := Sum.map G.σ H.σ
  let η : J → ℝ := Sum.elim G.θ H.θ
  let A : J → ℂ := Sum.elim G.A H.A
  set r := G.p * H.p with hrdef
  have hr : 1 ≤ r := Nat.mul_pos G.hp H.hp
  have hη : ∀ i, ∃ k : ℤ, η (τ i) = 2 * η i + k := by rintro (i | i); exacts [G.hθ i, H.hθ i]
  have hl : ∀ i, Lands c (η i) (A i) := by rintro (i | i); exacts [G.hl i, H.hl i]
  have hinl : ∀ i, τ (Sum.inl i) = Sum.inl (G.σ i) := fun _ => rfl
  have hinr : ∀ i, τ (Sum.inr i) = Sum.inr (H.σ i) := fun _ => rfl
  have hτ : ∀ i, τ^[r] i = i := by
    rintro (i | i)
    · rw [iterate_comp hinl, hrdef, Function.iterate_mul, Function.iterate_fixed (G.hper i)]
    · rw [iterate_comp hinr, hrdef, mul_comm, Function.iterate_mul, Function.iterate_fixed (H.hper i)]
  have htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, η j ≠ η i + k := by
    rintro (i | i)
    · obtain ⟨j, h1, h2⟩ := G.htwo i; exact ⟨Sum.inl j, h1, h2⟩
    · obtain ⟨j, h1, h2⟩ := H.htwo i; exact ⟨Sum.inr j, h1, h2⟩
  have hland : ∀ n i, (fc c)^[n] (A i) = A (τ^[n] i) := iterate_land_of_lands hc hη hl
  have hfixA : ∀ i, (fc c)^[r] (A i) = A i := fun i => by rw [hland, hτ]
  have hrepA : ∀ i, 1 < ‖deriv ((fc c)^[r]) (A i)‖ := fun i => hrep r hr _ (hfixA i)
  have h₀ := exists_raySystem hc hη hl hr hrepA
  have hcA : ∀ i, τ^[r] i = i → ∀ n ≤ 0, (fc c)^[n] c ≠ A i := fun i _ n hn e => by
    obtain rfl : n = 0 := by omega
    have e : c = A i := e
    have e1 : (fc c)^[1] 0 = A i := by rw [← e]; exact fc_zero_eq c
    exact h0.2 1 r hr (by rw [e1, hfixA]) (by rw [e1]; exact hrepA i)
  obtain ⟨W, Y, hWo, hcW, hYf, hWcl, -, -, hWr, hsys, hconv⟩ := exists_convex_domain hc hη hr hτ hl hrepA (fun i e => hcA i (hτ i) 0 le_rfl e.symm) htwo
  have FJ : InnerFamily W (sysGraph τ η) (SysAngle η) := raySystemInner hWo hsys (h₀.saturated_of_periodic hr hτ)
  -- the smaller graph
  have hsysG : ∀ x ∈ W, ∃ E A', RaySystem x G.σ G.θ E A' ∧ ∀ i j, A' i = A' j ↔ G.A i = G.A j := fun x hx => by
    obtain ⟨E, A', h1, h2⟩ := hsys x hx
    exact ⟨_, _, h1.comp (σ' := G.σ) Sum.inl hinl, fun i j => h2 (Sum.inl i) (Sum.inl j)⟩
  have FG : InnerFamily W (sysGraph G.σ G.θ) (SysAngle G.θ) := raySystemInner hWo hsysG ((G.system hc hrep).saturated_of_periodic G.hp G.hper)
  have hsub : ∀ x ∈ W, sysGraph G.σ G.θ x ⊆ sysGraph τ η x := fun x hx => by
    obtain ⟨E, A', h1, h2⟩ := hsys x hx
    have h3 : RaySystem x G.σ G.θ (fun i => E (Sum.inl i)) (fun i => A' (Sum.inl i)) := h1.comp Sum.inl hinl
    rw [h1.graph_eq, h3.graph_eq]
    exact sysSet_comp _
  -- the rays at the landing points of `G`
  let P : Set J := {j | ∃ i, A j = G.A i}
  have hP : ∀ j ∈ P, τ j ∈ P := fun j ⟨i, hi⟩ => ⟨G.σ i, by
    have h1 := hland 1 j; have h2 := iterate_land_of_lands hc G.hθ G.hl 1 i
    simp only [Function.iterate_one] at h1 h2
    rw [← h1, hi, h2]⟩
  have hPit : ∀ n, ∀ j ∈ P, τ^[n] j ∈ P := fun n => by
    induction n with
    | zero => exact fun j hj => hj
    | succ n ih => intro j hj; rw [Function.iterate_succ_apply']; exact hP _ (ih j hj)
  have hPc : ∀ j ∈ Pᶜ, τ j ∈ Pᶜ := fun j hj h => hj (by
    have h1 := hPit (r - 1) _ h
    rwa [← Function.iterate_succ_apply, show (r - 1).succ = r by omega, hτ] at h1)
  let τ₁ : P → P := fun j => ⟨τ j, hP j j.2⟩
  let τ₂ : (Pᶜ : Set J) → (Pᶜ : Set J) := fun j => ⟨τ j, hPc j j.2⟩
  have hv₁ : ∀ j : P, τ j = ((τ₁ j : P) : J) := fun _ => rfl
  have hv₂ : ∀ j : (Pᶜ : Set J), τ j = ((τ₂ j : (Pᶜ : Set J)) : J) := fun _ => rfl
  let η₁ : P → ℝ := fun j => η j
  let η₂ : (Pᶜ : Set J) → ℝ := fun j => η j
  have F₁ : InnerFamily W (sysGraph τ₁ η₁) (SysAngle η₁) := raySystemInner (A₀ := fun j : P => A j) hWo (fun x hx => by
    obtain ⟨E, A', h1, h2⟩ := hsys x hx
    exact ⟨_, _, h1.comp (σ' := τ₁) Subtype.val hv₁, fun i j => h2 _ _⟩) ((h₀.comp (σ' := τ₁) Subtype.val hv₁).saturated_of_periodic hr fun j => Subtype.ext (by rw [← iterate_comp hv₁, hτ]))
  have F₂ : InnerFamily W (sysGraph τ₂ η₂) (SysAngle η₂) := raySystemInner (A₀ := fun j : (Pᶜ : Set J) => A j) hWo (fun x hx => by
    obtain ⟨E, A', h1, h2⟩ := hsys x hx
    exact ⟨_, _, h1.comp (σ' := τ₂) Subtype.val hv₂, fun i j => h2 _ _⟩) ((h₀.comp (σ' := τ₂) Subtype.val hv₂).saturated_of_periodic hr fun j => Subtype.ext (by rw [← iterate_comp hv₂, hτ]))
  have hun : ∀ x ∈ W, sysGraph τ η x = sysGraph τ₁ η₁ x ∪ sysGraph τ₂ η₂ x := fun x hx => by
    obtain ⟨E, A', h1, h2⟩ := hsys x hx
    rw [h1.graph_eq, (h1.comp (σ' := τ₁) Subtype.val hv₁).graph_eq, (h1.comp (σ' := τ₂) Subtype.val hv₂).graph_eq]
    refine Subset.antisymm ?_ (union_subset (sysSet_comp _) (sysSet_comp _))
    rintro z ⟨j, hj⟩
    by_cases h : j ∈ P
    · exact Or.inl ⟨⟨j, h⟩, hj⟩
    · exact Or.inr ⟨⟨j, h⟩, hj⟩
  have hdis : ∀ x ∈ W, Disjoint (sysGraph τ₁ η₁ x) (sysGraph τ₂ η₂ x) := fun x hx => by
    obtain ⟨E, A', h1, h2⟩ := hsys x hx
    rw [(h1.comp (σ' := τ₁) Subtype.val hv₁).graph_eq, (h1.comp (σ' := τ₂) Subtype.val hv₂).graph_eq]
    refine disjoint_sysSet h1 _ _ fun i j e => j.2 ?_
    obtain ⟨l, hl⟩ := i.2
    exact ⟨l, by rw [← (h2 _ _).1 e, hl]⟩
  have near₁ : ∀ w ∈ W, ∀ u ∈ sysGraph τ₁ η₁ w, green_function w u = 0 → ∀ m, ∀ᶠ q : ℂ × ℂ in 𝓝 (w, u), q.1 ∈ MandelbrotSet → q ∈ famDom (sysGraph τ η) 1 m →
      ∃ j ∈ P, q.2 ∈ corner (sysGraph τ η) (SysAngle η) 1 m q.1 (η j) := fun w hw u hu hu0 m => by
    filter_upwards [corner_eventually FJ F₁ F₂.toGraphFamily hun hdis hw one_pos (m := m) hu (by rw [hu0]; positivity), (continuous_fst.tendsto (w, u)).eventually (hWo.mem_nhds hw)] with q h1 h2 h3 h4
    obtain ⟨θ₀, ⟨j, k, e⟩, h5⟩ := h1 h3 h4
    exact ⟨j, j.2, by rwa [FJ.toGraphFamily.corner_congr h2 (θ₀ := η j) e] at h5⟩
  have near₂ : ∀ w ∈ W, ∀ u ∈ sysGraph τ₂ η₂ w, green_function w u = 0 → ∀ m, ∀ᶠ q : ℂ × ℂ in 𝓝 (w, u), q.1 ∈ MandelbrotSet → q ∈ famDom (sysGraph τ η) 1 m →
      ∃ j ∉ P, q.2 ∈ corner (sysGraph τ η) (SysAngle η) 1 m q.1 (η j) := fun w hw u hu hu0 m => by
    filter_upwards [corner_eventually FJ F₂ F₁.toGraphFamily (fun x hx => by rw [hun x hx, union_comm]) (fun x hx => (hdis x hx).symm) hw one_pos (m := m) hu (by rw [hu0]; positivity),
      (continuous_fst.tendsto (w, u)).eventually (hWo.mem_nhds hw)] with q h1 h2 h3 h4
    obtain ⟨θ₀, ⟨j, k, e⟩, h5⟩ := h1 h3 h4
    exact ⟨j, j.2, by rwa [FJ.toGraphFamily.corner_congr h2 (θ₀ := η j) e] at h5⟩
  -- the critical orbit is in all the domains
  have hoff : ∀ N, (fc c)^[N] 0 ∉ sysGraph τ η c := fun N hN => by
    have hG0 : green_function c ((fc c)^[N] 0) = 0 := by rw [PuzzleBase.green_iterate, (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc), mul_zero]
    rw [h₀.graph_eq] at hN
    obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hN
    · exact h0.2 N r hr (by rw [e, hfixA]) (by rw [e]; exact hrepA i)
    · rw [e] at hG0
      have h1 := h₀.green i hs
      exact (Real.log_pos hs).ne' (h1.symm.trans hG0)
  have hdom0 : ∀ N, (c, (0 : ℂ)) ∈ famDom (sysGraph τ η) 1 N := fun N => mem_famDom_iff.2 ⟨by rw [(green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)]; positivity, hoff N⟩
  have hdomc : ∀ N, (c, c) ∈ famDom (sysGraph τ η) 1 N := fun N => by
    have h1 := hdom0 (N + 1)
    unfold famDom at h1 ⊢
    simp only [mem_ofPred_eq, Function.iterate_succ_apply] at h1 ⊢
    rwa [show fc c 0 = c from fc_zero_eq c] at h1
  have GF := FJ.toGraphFamily
  have hKanti : ∀ {m n : ℕ} (i : J), m ≤ n → corner (sysGraph τ η) (SysAngle η) 1 n c (η i) ⊆ corner (sysGraph τ η) (SysAngle η) 1 m c (η i) := fun {m n} i h =>
    antitone_nat_of_succ_le (f := fun m => corner (sysGraph τ η) (SysAngle η) 1 m c (η i)) (fun m => GF.corner_succ_subset hcW one_pos) h
  have hKne : ∀ m i, (corner (sysGraph τ η) (SysAngle η) 1 m c (η i)).Nonempty := fun m i => GF.corner_nonempty hcW FJ.finite hc one_pos m (η i)
  -- the critical pieces are not corners at the rays of `P`
  have hinner : ∃ M, ∀ j ∈ P, (0 : ℂ) ∉ corner (sysGraph τ η) (SysAngle η) 1 M c (η j) := by
    have h1 : ∀ j : J, ∃ M, j ∈ P → (0 : ℂ) ∉ corner (sysGraph τ η) (SysAngle η) 1 M c (η j) := fun j => by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := (hcon 0).1
      have hall := fun M => (hcon M).2
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (2 : ℝ) ^ G.p * η j = η j + m := fixed_of_lands hc hrep G.hp hr (t := G.θ i) (z := G.A i) (by
        obtain ⟨k, hk⟩ := angle_iterate G.hθ G.p i
        exact ⟨-k, by rw [G.hper] at hk; push_cast; linarith⟩) (by
        obtain ⟨k, hk⟩ := angle_iterate hη r j
        exact ⟨-k, by rw [hτ] at hk; push_cast; linarith⟩) (G.hl i) (hi ▸ hl j)
      have key : ∀ n M, (fc c)^[n] 0 ∈ corner (sysGraph τ η) (SysAngle η) 1 M c (2 ^ n * η j) := fun n => by
        induction n with
        | zero => intro M; simpa using hall M
        | succ n ih =>
          intro M
          have h1 := mem_image_of_mem (fc c) (ih (M + 1))
          rwa [GF.image_corner hcW one_pos ⟨_, ih (M + 1)⟩, ← Function.iterate_succ_apply' (fc c) n 0, ← mul_assoc, ← pow_succ'] at h1
      obtain ⟨N, hN⟩ := hH G.p G.hp le_rfl
      refine hN ?_
      have h2 := key G.p N
      rw [GF.corner_congr hcW hm, GF.corner_eq hcW (hall N)] at h2
      have h3 : sysGraph H.σ H.θ c ⊆ sysGraph τ η c := by
        have h4 : RaySystem c H.σ H.θ (fun i s => dynRay c (η (Sum.inr i)) s) (fun i => A (Sum.inr i)) := h₀.comp Sum.inr hinr
        rw [h₀.graph_eq, h4.graph_eq]
        exact sysSet_comp (E := fun i s => dynRay c (η i) s) (A := A) Sum.inr
      have h5 : {w | (c, w) ∈ famDom (sysGraph τ η) 1 N} ⊆ {w | (c, w) ∈ famDom (sysGraph H.σ H.θ) 1 N} := fun w hw => ⟨hw.1, fun h => hw.2 (h3 h)⟩
      exact connectedComponentIn_mono 0 h5 h2
    choose f hf using h1
    obtain ⟨M, hM⟩ := (finite_range f).bddAbove
    exact ⟨M, fun j hj h => hf j hj (hKanti j (hM (mem_range_self j)) h)⟩
  -- the corners at the rays of `P` are not corners at other rays
  have hapart : ∃ M, ∀ j ∈ P, ∀ k ∉ P, Disjoint (corner (sysGraph τ η) (SysAngle η) 1 M c (η j)) (corner (sysGraph τ η) (SysAngle η) 1 M c (η k)) := by
    obtain ⟨M₀, hM₀⟩ := hinner
    have h1 : ∀ q : J × J, ∃ M, q.1 ∈ P → q.2 ∉ P → Disjoint (corner (sysGraph τ η) (SysAngle η) 1 M c (η q.1)) (corner (sysGraph τ η) (SysAngle η) 1 M c (η q.2)) := fun ⟨j, k⟩ => by
      by_contra hcon
      push Not at hcon
      have hj := (hcon 0).1
      refine (hcon 0).2.1 ?_
      have h2 := landing_eq_of_corners (i := j) (j := k) FJ hcW hc one_pos hr hη hτ hl hrepA hdomc (M₀ := M₀) (fun l => hM₀ _ (hPit l j hj)) fun m => by
        obtain ⟨z, h3, h4⟩ := not_disjoint_iff.1 (hcon m).2.2
        rw [GF.corner_eq hcW h3, GF.corner_eq hcW h4]
      obtain ⟨i, hi⟩ := hj
      exact ⟨i, by rw [← h2, hi]⟩
    choose f hf using h1
    obtain ⟨M, hM⟩ := (finite_range f).bddAbove
    exact ⟨M, fun j hj k hk => (hf (j, k) hj hk).mono (hKanti j (hM (mem_range_self _))) (hKanti k (hM (mem_range_self _)))⟩
  -- the first return for `G`
  have hcon : ∃ j, 1 ≤ j ∧ ∀ N, (fc c)^[j] 0 ∈ G.piece N 0 := by
    by_contra hno
    push Not at hno
    exact hns ⟨G.n, G.σ, G.θ, G.A, G.p, 1, G.hn, G.hp, one_pos, G.hθ, G.hper, G.hl, G.htwo, hno⟩
  obtain ⟨q, ⟨hq, hall⟩, hmin⟩ : ∃ q, (1 ≤ q ∧ ∀ N, (fc c)^[q] 0 ∈ G.piece N 0) ∧ ∀ j, j < q → ¬ (1 ≤ j ∧ ∀ N, (fc c)^[j] 0 ∈ G.piece N 0) :=
    ⟨Nat.find hcon, Nat.find_spec hcon, fun j hj => Nat.find_min hcon hj⟩
  have hDq : D + 1 < q := by
    by_contra hle
    obtain ⟨N, hN⟩ := hG q hq (not_lt.1 hle)
    exact hN (hall N)
  refine ⟨{ W := W, Y := Y, n := G.n, σ := G.σ, θ := G.θ, p := G.p, J := J, fin := inferInstance, τ := τ, η := η, r := r, P := P, q := q, hcM := hc, hWo := hWo, hcW := hcW, hY := hYf, hcl := hWcl,
            hWr := hWr, conv := hconv, hn := G.hn, hp := G.hp, hr := hr, hθ := G.hθ, hper := G.hper, hη := hη, hτ := hτ, sysG := fun x hx => ?_, sysJ := fun x hx => ?_, FG := FG, FJ := FJ, sub := hsub, mapP := hP,
            nearG := fun w hw _ u hu hu0 => near₁ w hw u ?_ hu0, nearJ := fun w hw _ u hu hu0 m => ?_, inner := hinner, apart := hapart, one_lt := by omega, ret := hall, sep := fun j h1 h2 => ?_ }, (by omega : D < q)⟩
  · obtain ⟨E, A', h1, h2⟩ := hsysG x hx
    exact ⟨E, A', h1, fun i => by obtain ⟨j, h3, h4⟩ := G.htwo i; exact ⟨j, (h2 _ _).2 h3, h4⟩⟩
  · obtain ⟨E, A', h1, -⟩ := hsys x hx
    exact ⟨E, A', h1⟩
  · obtain ⟨E, A', h1, h2⟩ := hsys w hw
    have h3 : RaySystem w G.σ G.θ (fun i => E (Sum.inl i)) (fun i => A' (Sum.inl i)) := h1.comp Sum.inl hinl
    rw [h3.graph_eq] at hu
    rw [(h1.comp (σ' := τ₁) Subtype.val hv₁).graph_eq]
    obtain ⟨i, hi⟩ := hu
    exact ⟨⟨Sum.inl i, i, rfl⟩, hi⟩
  · rw [hun w hw] at hu
    rcases hu with hu | hu
    · exact Or.inl (near₁ w hw u hu hu0 m)
    · exact Or.inr (near₂ w hw u hu hu0 m)
  · by_contra h
    push Not at h
    exact hmin j h2 ⟨h1, h⟩

/-- **A frame exists.** -/
theorem exists_frame {c : ℂ} (hc : c ∈ MandelbrotSet) (hcl : c ∈ closure (MandelbrotSet : Set ℂ)ᶜ) (h0 : Reg c 0)
    (hrep : ∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖) (hns : ¬ RaySeparable c) : Nonempty (Frame c) := by
  obtain ⟨F, -⟩ := exists_frame_gt hc hcl h0 hrep hns 1
  exact ⟨F⟩

end

end MLC.Necklace

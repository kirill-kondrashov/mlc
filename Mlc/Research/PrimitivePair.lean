import Mlc.Research.OuterFibre

/-!
# The parameter rays in a nest of wakes land together

Let `(a_k, b_k)` be the pull-backs of a pair of angles by `n` doublings (`PairPull`), with the limits `θ < θ'`, and let the pair `0` have its data over its
wake (`PullBase`). **The parameter rays `θ`, `θ'` land at one point** (`PullBase.limitRays_land_together`).

Proof. Let them land at `y ≠ y'`. The plane without the two rays, `y`, `y'` and the finite set `F` of the parabolic parameters is connected
(`isPreconnected_diff_two_paraRays`). It is the union of two open sets. The first one contains the `c ∈ M` where the dynamical rays `θ`, `θ'` land together,
and the sector `(θ, θ')` of the exterior of `M`; the second one contains the other points of `M` and the opposite sector. The first set is open, as the rays
land together in a stable way and `c` is inside the pair (`sideIn_of_lands_together`). The second set is open: if `c ∈ M` is a limit of points of the sector
`(θ, θ')`, then `c` is in all the wakes, and the rays land together (`WakeNest.periodic_land_together`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c x₀ : ℂ} {n r q : ℕ} {a b : ℕ → ℝ} {θ θ' : ℝ} {m : ℤ}

/-- The data of the pair `0` over its wake. -/
structure PullBase (r q : ℕ) (a b : ℕ → ℝ) (x₀ : ℂ) : Prop where
  land_left : Tendsto (paraRay (a 0)) (𝓝[>] 1) (𝓝 x₀)
  land_right : Tendsto (paraRay (b 0)) (𝓝[>] 1) (𝓝 x₀)
  tail : ∀ c ∈ MandelbrotSet, c ∈ closure (wake (a 0) (b 0) x₀) → TailLands c (a 0) (b 0) r q
  side : ∀ c ∈ MandelbrotSet, c ∈ wake (a 0) (b 0) x₀ → SideIn (a 0) (b 0) (a 0) (b 0) c ∧ SideData (a 0) (b 0) c
  nonper : ∀ c ∈ MandelbrotSet, c ∈ wake (a 0) (b 0) x₀ → ∀ w, Lands c (a 0) w → ∀ p, 1 ≤ p → (fc c)^[p] w ≠ w

/-- `θ`, `θ'` are the limits of the angles `a_k`, `b_k`. -/
structure PullLimit (n : ℕ) (a b : ℕ → ℝ) (θ θ' : ℝ) (m : ℤ) : Prop where
  per : (2 : ℝ) ^ n * θ = θ + m
  per' : (2 : ℝ) ^ n * θ' = θ' + (m + 1 : ℤ)
  left : a 0 < θ
  lt : θ < θ'
  right : θ' < b 0

namespace PullLimit

variable (T : PullLimit n a b θ θ' m) (P : PairPull n r q a b m)
include T P

lemma left_k (k : ℕ) : a k < θ := by
  induction k with
  | zero => exact T.left
  | succ k ih =>
    have h1 := P.rec_left k
    have h2 := T.per
    have h3 : (0 : ℝ) < 2 ^ n := by positivity
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) h3.le]

lemma right_k (k : ℕ) : θ' < b k := by
  induction k with
  | zero => exact T.right
  | succ k ih =>
    have h1 := P.rec_right k
    have h2 := T.per'
    have h3 : (0 : ℝ) < 2 ^ n := by positivity
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) h3.le]

lemma len : θ' < θ + 1 := by linarith [T.left, T.right, P.len]

end PullLimit

namespace PullBase

variable (B : PullBase r q a b x₀) (P : PairPull n r q a b m) (T : PullLimit n a b θ θ' m)
include B P

lemma exists_nest : ∃ x : ℕ → ℂ, x 0 = x₀ ∧ WakeNest n a b x := P.exists_wakeNest B.land_left B.land_right B.tail B.side

include T

/-- In the intersection of the wakes `θ`, `θ'` land together, if they land at repelling points. -/
lemma land_together {x : ℕ → ℂ} (h0 : x 0 = x₀) (W : WakeNest n a b x) (hc : c ∈ MandelbrotSet) (hcW : ∀ k, c ∈ wake (a k) (b k) (x k)) :
    ∀ w w', Lands c θ w → Lands c θ' w' → 1 < ‖deriv ((fc c)^[n]) w‖ → 1 < ‖deriv ((fc c)^[n]) w'‖ → w = w' := fun _ _ hw hw' hrep hrep' =>
  W.periodic_land_together P T.per T.per' T.left T.lt.le T.right hc hcW (B.nonper c hc (h0 ▸ hcW 0)) hw hw' hrep hrep'

/-- **The parameter rays `θ`, `θ'` land at one point.** -/
theorem limitRays_land_together : ∃ c₀, Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀) ∧ Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀) := by
  obtain ⟨x, h0, W⟩ := B.exists_nest P
  have hn := P.hn
  have h12 := T.lt
  have h21 := T.len P
  obtain ⟨y, hy⟩ := exists_paraRay_landing_of_per (N := 0) hn (θ := θ) ⟨m, by simpa using T.per⟩
  obtain ⟨y', hy'⟩ := exists_paraRay_landing_of_per (N := 0) hn (θ := θ') ⟨m + 1, by simpa using T.per'⟩
  suffices h : y = y' from ⟨y, hy, h ▸ hy'⟩
  by_contra hne
  set F : Set ℂ := {c | ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = 1} with hF
  have hFf : F.Finite := finite_parabolic hn
  -- angles
  have hoff : ∀ {u v : ℝ}, u < v → v < u + 1 → ∀ k : ℤ, v ≠ u + k := fun {u v} h1 h2 k e => by
    have h3 : (0 : ℝ) < k := by linarith
    have h4 : (k : ℝ) < 1 := by linarith
    have h3 : 0 < k := by exact_mod_cast h3
    have h4 : k < 1 := by exact_mod_cast h4
    omega
  have hoff' : ∀ {u v : ℝ}, u < v → v < u + 1 → ∀ k : ℤ, u ≠ v + k := fun {u v} h1 h2 k e => hoff h1 h2 (-k) (by push_cast; linarith)
  set φ := (θ + θ') / 2 with hφ
  set φ' := (θ' + (θ + 1)) / 2 with hφ'
  obtain ⟨s, hs, hsF⟩ := exists_paraRay_not_mem_finite φ hFf
  obtain ⟨s', hs', hsF'⟩ := exists_paraRay_not_mem_finite φ' hFf
  have hconn := isPreconnected_diff_two_paraRays isOpen_univ isPreconnected_univ hy hy' (hoff' h12 h21) hne (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (mem_univ _) (mem_univ _) ⟨φ, s, hs, mem_univ _, hoff (by linarith) (by linarith), hoff' (by linarith) (by linarith)⟩ hFf
  set V := univ \ (rayWithLanding (paraRay θ) y ∪ rayWithLanding (paraRay θ') y' ∪ F) with hV
  have hVo : IsOpen V := isOpen_univ.sdiff (((rayToInfty_paraRay hy).isClosed_rayWithLanding.union
    (rayToInfty_paraRay hy').isClosed_rayWithLanding).union hFf.isClosed)
  -- the landing points at a parameter that is not parabolic
  have rep : ∀ {d : ℂ}, d ∈ MandelbrotSet → d ∈ V → ∃ z z', Lands d θ z ∧ Lands d θ' z' ∧ 1 < ‖deriv ((fc d)^[n]) z‖ ∧ 1 < ‖deriv ((fc d)^[n]) z'‖ := by
    intro d hd hdV
    have hdF : d ∉ F := fun h => hdV.2 (Or.inr h)
    obtain ⟨z, hz, -, hr⟩ := landing_repelling_of_not_parabolic hd hn T.per hdF
    obtain ⟨z', hz', -, hr'⟩ := landing_repelling_of_not_parabolic hd hn T.per' hdF
    exact ⟨z, z', hz, hz', hr, hr'⟩
  have hcov : ∀ d ∈ V, d ∉ MandelbrotSet → SideOn θ θ' θ θ' d ∨ SideOn θ θ' θ' (θ + 1) d := fun d hdV hdM => by
    refine sideOn_cover_of_not_mem h12 h21 hdM fun ξ ρ hρ e k => ⟨fun e' => hdV.2 (Or.inl (Or.inl (Or.inl ⟨ρ, hρ, ?_⟩))),
      fun e' => hdV.2 (Or.inl (Or.inr (Or.inl ⟨ρ, hρ, ?_⟩)))⟩
    · rw [← e, e']; exact (paraRay_add_int θ k hρ).symm
    · rw [← e, e']; exact (paraRay_add_int θ' k hρ).symm
  set A : Set ℂ := {d | d ∈ V ∧ SideOn θ θ' θ θ' d} with hA
  set A' : Set ℂ := {d | d ∈ V ∧ ((d ∈ MandelbrotSet ∧ ¬ ∃ w, Lands d θ w ∧ Lands d θ' w) ∨ (d ∉ MandelbrotSet ∧ SideOut θ' (θ + 1) d))} with hA'
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun d ⟨hdV, hS⟩ => by
    by_cases hdM : d ∈ MandelbrotSet
    · obtain ⟨z, z', hz, hz', hr, -⟩ := rep hdM hdV
      obtain ⟨w, -, -, hw, hw', -⟩ := (hS.resolve_right fun h => h.1 hdM).2
      rw [tendsto_nhds_unique hz hw] at hr
      obtain ⟨-, hD⟩ := sideIn_of_lands_together hdM hn h12 h21 T.per T.per' hw hw' hr
      filter_upwards [sideOn_eventually_of_mem h12 h21 (Or.inl ⟨rfl, rfl⟩) hdM hD hS, hVo.mem_nhds hdV] with e h1 h2 using ⟨h2, h1⟩
    · filter_upwards [sideOn_eventually_of_not_mem hdM hS, hVo.mem_nhds hdV] with e h1 h2 using ⟨h2, h1⟩
  have hAo' : IsOpen A' := isOpen_iff_mem_nhds.2 fun d ⟨hdV, hS⟩ => by
    by_cases hdM : d ∈ MandelbrotSet
    · have hno := (hS.resolve_right fun h => h.1 hdM).2
      obtain ⟨z, z', hz, hz', hr, hr'⟩ := rep hdM hdV
      have hzz : z ≠ z' := fun e => hno ⟨z, hz, e ▸ hz'⟩
      obtain ⟨δ, hδ, H⟩ := landing_together_locally_constant hdM hn T.per T.per' hz hz' hr hr'
      -- `d` is not a limit of points of the sector
      obtain ⟨k, hk⟩ : ∃ k, d ∉ closure (wake (a k) (b k) (x k)) := by
        by_contra h
        push Not at h
        exact hzz (B.land_together P T h0 W hdM (W.mem_of_mem_closure hdM h) z z' hz hz' hr hr')
      filter_upwards [hVo.mem_nhds hdV, isClosed_closure.isOpen_compl.mem_nhds hk, ball_mem_nhds d hδ] with e h1 h2 h3
      by_cases heM : e ∈ MandelbrotSet
      · refine ⟨h1, Or.inl ⟨heM, fun ⟨w, hw, hw'⟩ => hzz ?_⟩⟩
        exact (H e heM (by rwa [mem_ball, dist_eq_norm] at h3) w w hw hw').1 rfl
      · rcases hcov e h1 heM with h | h
        · obtain ⟨ξ, ρ, hρ, rfl, l, hl1, hl2⟩ := (h.resolve_left fun h => heM h.1).2
          refine (h2 (subset_closure (paraSector_subset_wake (P.lt_k k) (P.len_k k) (mem_mandelbrot_of_tendsto (W.land_left k))
            ⟨(ξ + l, ρ), ⟨⟨(T.left_k P k).trans hl1, hl2.trans (T.right_k P k)⟩, hρ⟩, ?_⟩))).elim
          exact paraRay_add_int ξ l hρ
        · exact ⟨h1, Or.inr ⟨heM, (h.resolve_left fun h => heM h.1).2⟩⟩
    · have h1 : SideOn θ θ' θ' (θ + 1) d := Or.inr ⟨hdM, (hS.resolve_left fun h => hdM h.1).2⟩
      filter_upwards [sideOn_eventually_of_not_mem hdM h1, hVo.mem_nhds hdV, isClosed_mandelbrot.isOpen_compl.mem_nhds hdM] with e h1 h2 h3
      exact ⟨h2, Or.inr ⟨h3, (h1.resolve_left fun h => h3 h.1).2⟩⟩
  have hsub : V ⊆ A ∪ A' := fun d hdV => by
    by_cases hdM : d ∈ MandelbrotSet
    · by_cases h : ∃ w, Lands d θ w ∧ Lands d θ' w
      · obtain ⟨w, hw, hw'⟩ := h
        obtain ⟨z, -, hz, -, hr, -⟩ := rep hdM hdV
        rw [tendsto_nhds_unique hz hw] at hr
        exact Or.inl ⟨hdV, Or.inl ⟨hdM, (sideIn_of_lands_together hdM hn h12 h21 T.per T.per' hw hw' hr).1⟩⟩
      · exact Or.inr ⟨hdV, Or.inl ⟨hdM, h⟩⟩
    · rcases hcov d hdV hdM with h | h
      · exact Or.inl ⟨hdV, h⟩
      · exact Or.inr ⟨hdV, Or.inr ⟨hdM, (h.resolve_left fun h => hdM h.1).2⟩⟩
  have hdisj : Disjoint A A' := Set.disjoint_left.2 fun d hd hd' => by
    rcases hd'.2 with ⟨hdM, h⟩ | ⟨hdM, h⟩
    · obtain ⟨w, -, -, hw, hw', -⟩ := (hd.2.resolve_right fun h => h.1 hdM).2
      exact h ⟨w, hw, hw'⟩
    · exact sideOn_disjoint h12 h21 hd.2 (Or.inr ⟨hdM, h⟩)
  have hptV : ∀ {ψ ρ : ℝ}, 1 < ρ → paraRay ψ ρ ∉ F → (∀ k : ℤ, ψ ≠ θ + k) → (∀ k : ℤ, ψ ≠ θ' + k) → paraRay ψ ρ ∈ V := by
    rintro ψ ρ hρ hρF e1 e2
    refine ⟨mem_univ _, ?_⟩
    rintro (((⟨r', hr', hrr⟩ | hz) | (⟨r', hr', hrr⟩ | hz)) | hz)
    · exact paraRay_ne_of_angle hρ hr' e1 hrr.symm
    · exact paraRay_mem hρ (by rw [hz]; exact mem_mandelbrot_of_tendsto hy)
    · exact paraRay_ne_of_angle hρ hr' e2 hrr.symm
    · exact paraRay_mem hρ (by rw [hz]; exact mem_mandelbrot_of_tendsto hy')
    · exact hρF hz
  have hp := hptV hs hsF (hoff (by linarith) (by linarith)) (hoff' (by linarith) (by linarith))
  have hp' := hptV hs' hsF' (hoff (by linarith) (by linarith)) (hoff (by linarith) (by linarith))
  have h1 : V ⊆ A := hconn.subset_left_of_subset_union hAo hAo' hdisj hsub
    ⟨_, hp, hp, Or.inr ⟨paraRay_mem hs, φ, s, hs, rfl, 0, by push_cast; linarith, by push_cast; linarith⟩⟩
  exact Set.disjoint_left.1 hdisj (h1 hp')
    ⟨hp', Or.inr ⟨paraRay_mem hs', φ', s', hs', rfl, 0, by push_cast; linarith, by push_cast; linarith⟩⟩

end PullBase

end

end MLC.Quadratic

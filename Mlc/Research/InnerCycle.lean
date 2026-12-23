import Mlc.Research.PeriodThree
import Mlc.Research.OuterFibre
import Mlc.Research.SatelliteRoot
import Mlc.Research.TipFamily

/-!
# The inner part of `M` at `-7/4`

Let `W` be the wake of the parameter rays `3/7`, `4/7`, which land at `c₀ = -7/4`. **`M ∩ cl W` has arbitrarily small connected neighbourhoods at `c₀`**
(`airplane_inner_nhd`).

Proof. For `c ∈ M ∩ W` near `c₀` the dynamical rays `3/7`, `4/7` land together at a repelling point `w` of the exact period `3` (`InnerPt`): a fixed
point is the landing point of the ray `0` or of the rays `1/3`, `2/3`, so no ray of period `3` lands there. Let `y` be a point of the other cycle of
period `3` (`OtherPt`), and `μ(c)` its multiplier (`innerMul`). Then `μ` is continuous, `μ(c) → 1` for `c → c₀`, `μ ≠ 1`, and locally `μ` is an open
holomorphic map. **The other cycle is not repelling with the root of unity `1`** (`InnerPt.not_cycleRoot_one`): otherwise a ray `j/7` would land at `y`,
but all these rays land on the cycle of `w`, or are the ray `0`. Let `τ = μ` where `|μ| ≤ 1`, `τ` the root of unity of the rays at `y` elsewhere, and
`τ = 1` off `W` (`innerMap`). Then `τ` is continuous, `τ = 1` on `M ∩ cl W` only at `c₀`, and the set `{|τ - 1| < δ}` is connected
(`isPreconnected_of_localOpen`). No parameter `√(c - c₀)` is necessary, because the multiplier is not used as a function near `c₀` in the plane.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c z w y : ℂ}

/-! ## A connected set of parameters -/

/-- **The set `N = {|τ - l| < δ}` in a closed set `K` of parameters is connected**, if `N` is a neighbourhood in `M` of each of its points except `c₀`, and
if `τ` is locally constant on `N` off a closed set `D`, and at the points of `D ∩ N` an open map to the disc `{|x| ≤ 1}`. Here `K` need not be a
neighbourhood of `c₀`. -/
theorem isPreconnected_of_localOpen {τ : MandelbrotSet → ℂ} {N K D : Set MandelbrotSet} {c₀ : MandelbrotSet} {l : ℂ} {δ : ℝ} (hK : IsClosed K)
    (hNK : N ⊆ K) (hc₀ : c₀ ∈ N) (hτ : ContinuousOn τ K) (hNδ : ∀ c ∈ K, c ∈ N ↔ dist (τ c) l < δ) (hl : ‖l‖ ≤ 1) (hδ : 0 < δ)
    (hNo : ∀ c ∈ N, c ≠ c₀ → N ∈ 𝓝 c) (hfib : ∀ c ∈ K, τ c = l → c = c₀) (hD : IsClosed D) (hDK : D ⊆ K) (hD1 : ∀ c ∈ D, ‖τ c‖ ≤ 1)
    (hloc : ∀ c ∈ N, c ∉ D → ∀ᶠ c' in 𝓝 c, τ c' = τ c)
    (hop : ∀ c ∈ N, c ∈ D → c ≠ c₀ → ∀ s ∈ 𝓝 c, τ '' (s ∩ D) ∈ 𝓝[closedBall 0 1] τ c) : IsPreconnected N := by
  have : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.1 isCompact_mandelbrot
  have : PreconnectedSpace MandelbrotSet := isPreconnected_iff_preconnectedSpace.1 isConnected_mandelbrot_set.isPreconnected
  have key : ∀ u v : Set MandelbrotSet, IsOpen u → IsOpen v → N ⊆ u ∪ v → N ∩ (u ∩ v) = ∅ → c₀ ∈ u → N ⊆ u := by
    intro u v hu hv huv hd hcu a haN
    by_contra hau
    -- the part `A = N \ u` is open in `M`
    have hA : ∀ x ∈ N, x ∉ u → N \ u ∈ 𝓝 x := fun x hx hxu => by
      filter_upwards [hNo x hx fun e => hxu (e ▸ hcu), hv.mem_nhds ((huv hx).resolve_left hxu)] with y h1 h2
      exact ⟨h1, fun h3 => (hd ▸ (⟨h1, h3, h2⟩ : y ∈ N ∩ (u ∩ v)) : y ∈ (∅ : Set MandelbrotSet))⟩
    have hτD : ContinuousOn τ D := hτ.mono hDK
    -- it does not meet `D`
    have hAD : ∀ b ∈ N, b ∉ u → b ∉ D := by
      intro b hbN hbu hbD
      set P : Set ℂ := τ '' ((N \ u) ∩ D) with hP
      set J : Set ℂ := τ '' (D ∩ uᶜ) with hJ
      have hPJ : P ⊆ J := image_mono fun x hx => ⟨hx.2, hx.1.2⟩
      have hJc : IsClosed J := ((hD.inter hu.isClosed_compl).isCompact.image_of_continuousOn (hτD.mono inter_subset_left)).isClosed
      have hV : IsPreconnected (ball l δ ∩ closedBall 0 1) := ((convex_ball _ _).inter (convex_closedBall _ _)).isPreconnected
      have hO : IsOpen {y | ∀ᶠ y' in 𝓝 y, y' ∈ closedBall (0 : ℂ) 1 → y' ∈ P} := isOpen_setOfPred_eventually_nhds
      rcases isPreconnected_iff_subset_of_disjoint.1 hV _ Jᶜ hO hJc.isOpen_compl (fun y hy => by
          by_cases hyJ : y ∈ J
          · obtain ⟨x, ⟨hxD, hxu⟩, rfl⟩ := hyJ
            have hxN := (hNδ x (hDK hxD)).2 hy.1
            exact Or.inl (mem_nhdsWithin_iff_eventually.1 (hop x hxN hxD (fun e => hxu (e ▸ hcu)) _ (hA x hxN hxu)))
          · exact Or.inr hyJ)
          (eq_empty_of_forall_notMem fun y ⟨hy, hyO, hyJ⟩ => hyJ (hPJ (hyO.self_of_nhds hy.2))) with h | h
      · obtain ⟨x, ⟨⟨hxN, hxu⟩, hxD⟩, e⟩ := (h ⟨mem_ball_self hδ, by simpa using hl⟩).self_of_nhds (by simpa using hl)
        exact hxu (hfib x (hDK hxD) e ▸ hcu)
      · exact h ⟨(hNδ b (hDK hbD)).1 hbN, by simpa using hD1 b hbD⟩ ⟨b, ⟨hbD, hbu⟩, rfl⟩
    -- a fibre in it is clopen in `M`
    have hT : IsClopen {x | x ∈ K ∧ τ x = τ a ∧ x ∉ u} := by
      refine ⟨?_, isOpen_iff_mem_nhds.2 fun x ⟨hxK, e, hxu⟩ => ?_⟩
      · have h2 : {x | x ∈ K ∧ τ x = τ a ∧ x ∉ u} = K ∩ τ ⁻¹' {τ a} ∩ uᶜ := by
          ext x; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
        rw [h2]; exact (hτ.preimage_isClosed_of_isClosed hK isClosed_singleton).inter hu.isClosed_compl
      · have hxN : x ∈ N := (hNδ x hxK).2 (by rw [e]; exact (hNδ a (hNK haN)).1 haN)
        filter_upwards [hloc x hxN (hAD x hxN hxu), hA x hxN hxu] with y h1 h2 using ⟨hNK h2.1, h1.trans e, h2.2⟩
    rcases isClopen_iff.1 hT with h | h
    · exact (h ▸ (⟨hNK haN, rfl, hau⟩ : a ∈ {x | x ∈ K ∧ τ x = τ a ∧ x ∉ u}) : a ∈ (∅ : Set MandelbrotSet))
    · exact (h ▸ mem_univ c₀ : c₀ ∈ {x | x ∈ K ∧ τ x = τ a ∧ x ∉ u}).2.2 hcu
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  rcases huv hc₀ with h | h
  · exact Or.inl (key u v hu hv huv hd h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

/-! ## Rays at a fixed point -/

/-- If a ray fixed by one doubling lands at a repelling fixed point, all periodic rays there are fixed by one doubling. -/
lemma fixed_ray_of_fixed_ray (hc : c ∈ MandelbrotSet) (hz : fc c z = z) (hrep : 1 < ‖deriv ((fc c)^[1]) z‖) {φ θ : ℝ}
    (hφ : ∃ j : ℤ, (2 : ℝ) ^ 1 * φ = φ + j) (hlφ : Lands c φ z) {q : ℕ} (hq : 1 ≤ q) (hθ : ∃ j : ℤ, (2 : ℝ) ^ q * θ = θ + j) (hlθ : Lands c θ z) :
    ∃ j : ℤ, (2 : ℝ) ^ 1 * θ = θ + j := by
  have hz1 : (fc c)^[1] z = z := hz
  obtain ⟨Q, hQ, hper, hex⟩ := exists_exact_period hq hθ
  obtain ⟨u, hu, -⟩ := exists_rayTurn hc (q := 1) (m := Q) hQ hz1 hrep (by rwa [one_mul]) (by rwa [one_mul]) hlθ
  obtain ⟨v, hv, -⟩ := exists_rayTurn hc (q := 1) (m := 1) le_rfl hz1 hrep (by simpa using hφ) (fun i _ => one_dvd _) hlφ
  have h1 : CycleRoot c z 1 _ := ⟨θ, Q, u, hQ, by rwa [one_mul], by rwa [one_mul], hlθ, hu, rfl⟩
  have h2 : CycleRoot c z 1 _ := ⟨φ, 1, v, le_rfl, by simpa using hφ, fun i _ => one_dvd _, hlφ, hv, rfl⟩
  have h3 := (rayTurn_spec hc hz1 hrep le_rfl (by simpa using hφ) (fun i _ => one_dvd _) hlφ hv).1
  rw [← h1.unique hc hz1 hrep h2] at h3
  simpa using ray_period_of_pow_eq_one hc hz1 hrep hQ (by rwa [one_mul]) (by rwa [one_mul]) hlθ hu h3

/-- **The ray `3/7` does not land at a fixed point**, if the rays `1/3`, `2/3` land at one. -/
theorem ThirdsAt.not_sevenths_fixed (hc : c ∈ MandelbrotSet) (h4 : c ≠ 1 / 4) (h : ThirdsAt c z) (hw : fc c w = w)
    (hrep : 1 < ‖deriv ((fc c)^[1]) w‖) : ¬ Lands c (3 / 7) w := by
  intro hl
  have hp3 : ∃ j : ℤ, (2 : ℝ) ^ 3 * (3 / 7 : ℝ) = 3 / 7 + j := ⟨3, by norm_num⟩
  obtain ⟨β, hβ, hrβ⟩ := exists_beta hc h4
  have hβf : fc c β = β := iterate_fixed_of_landing (p := 1) (m := 0) hc (by norm_num) hβ
  have hzβ : β ≠ z := fun e => h.not_zero hc (e ▸ hβ)
  have hsum : β = 1 - z := by
    have h1 := hβf; have h2 := h.2.2.1
    rw [fc_eq] at h1 h2
    have : (β - z) * (β + z - 1) = 0 := by linear_combination h1 - h2
    linear_combination (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hzβ)
  have hcases : w = z ∨ w = β := by
    have h2 := h.2.2.1
    rw [fc_eq] at hw h2
    have : (w - z) * (w + z - 1) = 0 := by linear_combination hw - h2
    rcases mul_eq_zero.1 this with h3 | h3
    · exact Or.inl (sub_eq_zero.1 h3)
    · exact Or.inr (by rw [hsum]; linear_combination h3)
  rcases hcases with rfl | rfl
  · -- the rays `1/3` and `3/7`: the root of unity is `1`, so the ray `0` lands at the point
    have hw1 : (fc c)^[1] w = w := hw
    have g : ∀ {θ : ℝ} {q : ℕ}, 1 ≤ q → (∃ j : ℤ, (2 : ℝ) ^ q * θ = θ + j) → Lands c θ w → ∀ x, CycleRoot c w 1 x → x ^ q = 1 := by
      intro θ q hq hθ hlθ x hx
      obtain ⟨Q, hQ, hper, hex⟩ := exists_exact_period hq hθ
      obtain ⟨u, hu, -⟩ := exists_rayTurn hc (q := 1) (m := Q) hQ hw1 hrep (by rwa [one_mul]) (by rwa [one_mul]) hlθ
      rw [hx.unique hc hw1 hrep ⟨θ, Q, u, hQ, by rwa [one_mul], by rwa [one_mul], hlθ, hu, rfl⟩]
      obtain ⟨k, rfl⟩ := hex q hθ
      rw [pow_mul, (rayTurn_spec hc hw1 hrep hQ (by rwa [one_mul]) (by rwa [one_mul]) hlθ hu).1, one_pow]
    obtain ⟨x, hx⟩ := exists_cycleRoot hc hw1 hrep (Function.minimalPeriod_eq_one_iff_isFixedPt.2 hw)
    have e2 := g (θ := 1 / 3) (q := 2) (by norm_num) ⟨1, by norm_num⟩ h.1 x hx
    have e3 := g (by norm_num) hp3 hl x hx
    have e1 : x ^ 1 = 1 := by linear_combination e3 - x * e2
    obtain ⟨φ, ⟨j, hj⟩, hφ⟩ := hx.exists_ray hc hw1 hrep e1
    exact h.not_zero hc (tendsto_dynRay_add_int (-j) (by push_cast; norm_num at hj; linarith) hφ)
  · obtain ⟨j, hj⟩ := fixed_ray_of_fixed_ray hc hw hrep (φ := 0) ⟨0, by norm_num⟩ hβ (by norm_num) hp3 hl
    have h1 : ((7 * j : ℤ) : ℝ) = (3 : ℤ) := by push_cast; linarith
    have h2 : 7 * j = 3 := by exact_mod_cast h1
    omega

/-! ## The point `w` and the other cycle -/

/-- The wake of `3/7`, `4/7`. -/
def airWake : Set ℂ := wake (3 / 7) (4 / 7) (-7 / 4)

lemma isOpen_airWake : IsOpen airWake := isOpen_wake airplane_rays.1 airplane_rays.2

lemma not_mem_airWake : (-7 / 4 : ℂ) ∉ airWake := fun h => wake_subset_compl h (Or.inl rfl)

/-- The rays `3/7`, `4/7` of `f_c`, `c ∈ M ∩ W`, land together at the repelling point `w` of the exact period `3`. -/
structure InnerPt (c w : ℂ) : Prop where
  mem : c ∈ MandelbrotSet
  wake : c ∈ airWake
  disc : 16 * c ^ 2 + 4 * c + 7 ≠ 0
  land : Lands c (3 / 7) w
  land' : Lands c (4 / 7) w
  rep : 1 < ‖deriv ((fc c)^[3]) w‖
  fix : (fc c)^[3] w = w
  ne : fc c w ≠ w

/-- **Near `-7/4` the point `w` exists for all `c ∈ M ∩ W`.** -/
theorem exists_innerPt : ∃ r > 0, ∀ c ∈ ball (-7 / 4 : ℂ) r, c ∈ MandelbrotSet → c ∈ airWake → ∃ w, InnerPt c w := by
  obtain ⟨x, -, -, hsub, H⟩ := exists_airplane_nest
  obtain ⟨x₀, T, HT⟩ := exists_tipWake_two
  have l₁ := T.land₁
  have l₂ := T.land₂
  rw [show 1 - thetaN 2 = 7 / 12 by rw [thetaN_two]; norm_num, thetaN_two] at HT
  rw [show 1 - thetaN 2 = 7 / 12 by rw [thetaN_two]; norm_num] at l₂
  rw [thetaN_two] at l₁
  have hsub0 : airWake ⊆ MLC.Quadratic.wake (5 / 12) (7 / 12) x₀ :=
    wake_subset_wake l₁ l₂ airplane_rays.1 airplane_rays.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf := (finite_parabolic (p := 3) (by norm_num)).subset (sdiff_subset (t := {(-7 / 4 : ℂ)}))
  have hd : ∀ᶠ c : ℂ in 𝓝 (-7 / 4), 16 * c ^ 2 + 4 * c + 7 ≠ 0 :=
    (show Continuous fun c : ℂ => 16 * c ^ 2 + 4 * c + 7 by fun_prop).continuousAt.eventually_ne (by norm_num)
  have h4 : ∀ᶠ c : ℂ in 𝓝 (-7 / 4), c ≠ 1 / 4 := isOpen_ne.eventually_mem (by norm_num)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 ((hf.isClosed.isOpen_compl.eventually_mem fun h => h.2 rfl).and (hd.and h4))
  refine ⟨r, hr, fun c hc hcM hcW => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h c hc
  have hpar : c ∉ {c : ℂ | ∃ z, (fc c)^[3] z = z ∧ deriv ((fc c)^[3]) z = 1} := fun h5 => h1 ⟨h5, fun e => not_mem_airWake (e ▸ hcW)⟩
  obtain ⟨w, hw, hfix, hrep⟩ := landing_repelling_of_not_parabolic hcM (ϑ := 3 / 7) (p := 3) (by norm_num) (m := 3) (by norm_num) hpar
  obtain ⟨w', hw', -, hrep'⟩ := landing_repelling_of_not_parabolic hcM (ϑ := 4 / 7) (p := 3) (by norm_num) (m := 4) (by norm_num) hpar
  obtain rfl := H c hcM (fun k => hsub k hcW) w w' hw hw' hrep hrep'
  refine ⟨w, hcM, hcW, h2, hw, hw', hrep, hfix, fun e => ?_⟩
  obtain ⟨z, hz⟩ := HT c hcM (subset_closure (hsub0 hcW))
  refine hz.not_sevenths_fixed hcM h3 e ?_ hw
  have e1 : (fc c)^[1] w = w := e
  rw [show 3 = 1 * 3 from rfl, Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc c 1 _).hasDerivAt e1 3).deriv, norm_pow] at hrep
  exact (one_lt_pow_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 hrep

/-- `y` is a point of the other cycle of period `3`, for `c ∈ W`. -/
def OtherPt (c y : ℂ) : Prop := c ∈ airWake ∧ (fc c)^[3] y = y ∧ fc c y ≠ y ∧ ∀ w, Lands c (3 / 7) w → cycSum c w ≠ cycSum c y

lemma OtherPt.dyn (h : OtherPt c y) : dynThree c y = 0 := dynThree_eq_zero h.2.1 h.2.2.1

namespace InnerPt

variable (I : InnerPt c w)
include I

lemma dyn : dynThree c w = 0 := dynThree_eq_zero I.fix I.ne

lemma ne_root : c ≠ -7 / 4 := fun e => not_mem_airWake (e ▸ I.wake)

lemma exists_other : ∃ y, OtherPt c y := by
  have h1 := cycSum_sq I.dyn
  obtain ⟨y, h2, h3, h4⟩ := exists_of_cycSum (c := c) (s := -1 - cycSum c w) (by linear_combination h1) I.disc
  refine ⟨y, I.wake, h2, h3, fun w' hw' e => I.ne_root ?_⟩
  obtain rfl := tendsto_nhds_unique hw' I.land
  rw [h4] at e
  linear_combination h1 - (cycSum c w' / 2 + 1 / 4) * e

lemma cycSum_other (h : OtherPt c y) : cycSum c y = -1 - cycSum c w := by
  have h1 := cycSum_sq I.dyn
  have h2 := cycSum_sq h.dyn
  have h3 : (cycSum c w - cycSum c y) * (cycSum c w + cycSum c y + 1) = 0 := by linear_combination h1 - h2
  linear_combination (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (h.2.2.2 w I.land))

lemma orbit {y' : ℂ} (h : OtherPt c y) (h' : OtherPt c y') : ∃ i : ℕ, (fc c)^[i] y = y' :=
  exists_iterate_of_cycSum_eq h.dyn h'.dyn (by rw [I.cycSum_other h, I.cycSum_other h'])

lemma deriv_eq {y' : ℂ} (h : OtherPt c y) (h' : OtherPt c y') : deriv ((fc c)^[3]) y = deriv ((fc c)^[3]) y' := by
  rw [deriv_three h.dyn, deriv_three h'.dyn, I.cycSum_other h, I.cycSum_other h']

lemma deriv_ne_one (h : OtherPt c y) : deriv ((fc c)^[3]) y ≠ 1 := fun e => by
  rcases mul_eq_zero.1 (deriv_three_eq_one h.dyn e) with h1 | h1
  · exact I.ne_root (by linear_combination h1 / 4)
  · exact I.disc h1

/-- **The other cycle is not repelling with the root of unity `1`.** -/
theorem not_cycleRoot_one (h : OtherPt c y) (hrep : 1 < ‖deriv ((fc c)^[3]) y‖) : ¬ CycleRoot c y 3 1 := by
  intro hx
  obtain ⟨φ, hφ, hl⟩ := hx.exists_ray I.mem h.2.1 hrep (q := 1) (one_pow 1)
  obtain ⟨i, hi, m, e⟩ := exists_fin_angle (N := 3) (by norm_num) hφ
  have hl : Lands c ((i : ℝ) / (2 ^ 3 - 1)) y := by rw [e]; exact tendsto_dynRay_add_int m rfl hl
  -- a ray on the orbit of `3/7` or `4/7`
  have key : ∀ (θ : ℝ) (k : ℕ) (j : ℤ), Lands c θ w → (2 : ℝ) ^ k * θ = (i : ℝ) / (2 ^ 3 - 1) + j → False := fun θ k j hθ e => by
    have h1 : (fc c)^[k] w = y := tendsto_nhds_unique (hθ.iterate I.mem k) (tendsto_dynRay_add_int j e hl)
    exact h.2.2.2 w I.land (by rw [← h1, cycSum_iterate I.fix])
  have hi : i < 8 := by simpa using hi
  interval_cases i
  · exact h.2.2.1 (iterate_fixed_of_landing (p := 1) (m := 0) I.mem (by norm_num) hl)
  · exact key _ 1 1 I.land' (by norm_num)
  · exact key _ 2 2 I.land' (by norm_num)
  · exact key _ 0 0 I.land (by norm_num)
  · exact key _ 0 0 I.land' (by norm_num)
  · exact key _ 2 1 I.land (by norm_num)
  · exact key _ 1 0 I.land (by norm_num)
  · exact h.2.2.1 (iterate_fixed_of_landing (p := 1) (m := 1) I.mem (by norm_num) hl)

/-- The continuation of a point of the other cycle. -/
lemma continuation (h : OtherPt c y) : ∃ ζ : ℂ → ℂ, ζ c = y ∧ AnalyticAt ℂ ζ c ∧ (∀ᶠ c' in 𝓝 c, (fc c')^[3] (ζ c') = ζ c' ∧ fc c' (ζ c') ≠ ζ c') ∧
    ∀ᶠ c' in 𝓝 c, c' ∈ MandelbrotSet → OtherPt c' (ζ c') := by
  obtain ⟨ζ, h1, h2, h3⟩ := exists_cycle_continuation (n := 3) h.2.1 (I.deriv_ne_one h)
  obtain ⟨ξ, rfl, g2, g3⟩ := exists_cycle_continuation (n := 3) I.fix fun e => by have := I.rep; rw [e, norm_one] at this; exact lt_irrefl _ this
  have hj : ∀ {η : ℂ → ℂ}, ContinuousAt η c → ContinuousAt (fun c' => cycSum c' (η c')) c := fun hη => by
    simp only [cycSum_eq]; fun_prop
  have hne0 : fc c (ζ c) - ζ c ≠ 0 := by rw [h1]; exact sub_ne_zero.2 h.2.2.1
  have hne : ∀ᶠ c' in 𝓝 c, fc c' (ζ c') - ζ c' ≠ 0 := by
    have h5 : ContinuousAt (fun c' => fc c' (ζ c') - ζ c') c := by
      simp only [fc_eq]; exact ((h2.continuousAt.pow 2).add continuousAt_id).sub h2.continuousAt
    exact h5.eventually_ne hne0
  have hs0 : cycSum c (ξ c) - cycSum c (ζ c) ≠ 0 := by rw [h1]; exact sub_ne_zero.2 (h.2.2.2 _ I.land)
  have hs : ∀ᶠ c' in 𝓝 c, cycSum c' (ξ c') - cycSum c' (ζ c') ≠ 0 := ((hj g2.continuousAt).sub (hj h2.continuousAt)).eventually_ne hs0
  have hper : ∃ j : ℤ, (2 : ℝ) ^ 3 * (3 / 7 : ℝ) = 3 / 7 + j := ⟨3, by norm_num⟩
  have hland := lands_eventually I.mem g2.continuousAt (Q := 3) (by norm_num) hper I.rep g3 I.land
  refine ⟨ζ, h1, h2, h3.and (hne.mono fun _ h => sub_ne_zero.1 h), ?_⟩
  filter_upwards [h3, hne, hs, isOpen_airWake.mem_nhds I.wake,
    hland] with c' a1 a2 a3 a4 a5 hc'
  refine ⟨a4, a1, sub_ne_zero.1 a2, fun w' hw' => ?_⟩
  rw [tendsto_nhds_unique hw' (a5 hc')]; exact sub_ne_zero.1 a3

end InnerPt

/-! ## The maps `μ` and `τ` -/

open Classical in
/-- The multiplier of the other cycle, and `1` off `W`. -/
def innerMul (c : ℂ) : ℂ := if h : ∃ y, OtherPt c y then deriv ((fc c)^[3]) h.choose else 1

open Classical in
/-- `τ`: the multiplier of the other cycle if its modulus is at most `1`, otherwise the root of unity of its rays; and `1` off `W`. -/
def innerMap (c : MandelbrotSet) : ℂ := if h : ∃ y, OtherPt c y then cycleMap (fun _ => h.choose) 3 c else 1

lemma innerMul_of_not_mem (h : c ∉ airWake) : innerMul c = 1 := dite_eq_right fun ⟨_, hy⟩ => h hy.1

lemma innerMap_of_not_mem {c : MandelbrotSet} (h : (c : ℂ) ∉ airWake) : innerMap c = 1 := dite_eq_right fun ⟨_, hy⟩ => h hy.1

lemma InnerPt.innerMul_eq (I : InnerPt c w) (h : OtherPt c y) : innerMul c = deriv ((fc c)^[3]) y := by
  have hex : ∃ y, OtherPt c y := ⟨y, h⟩
  rw [innerMul, dite_eq_left hex]; exact I.deriv_eq hex.choose_spec h

lemma InnerPt.innerMap_eq {c : MandelbrotSet} (I : InnerPt c w) {ζ : ℂ → ℂ} (h : OtherPt c (ζ c)) : innerMap c = cycleMap ζ 3 c := by
  have hex : ∃ y, OtherPt c y := ⟨_, h⟩
  have h' := hex.choose_spec
  have hd := I.deriv_eq h' h
  rw [innerMap, dite_eq_left hex]
  by_cases h1 : ‖deriv ((fc c)^[3]) (ζ c)‖ ≤ 1
  · rw [cycleMap_of_le h1, cycleMap_of_le (ζ := fun _ => hex.choose) (n := 3) (by rw [hd]; exact h1), hd]
  · have h1 := not_le.1 h1
    have h2 : 1 < ‖deriv ((fc c)^[3]) hex.choose‖ := by rw [hd]; exact h1
    obtain ⟨i, hi⟩ := I.orbit h h'
    have r1 := (cycleRoot_cycleMap h1 h.2.1 (minimalPeriod_three h.2.1 h.2.2.1)).iterate c.2 h.2.1 h1 i
    rw [hi] at r1
    exact (cycleRoot_cycleMap (ζ := fun _ => hex.choose) (n := 3) h2 h'.2.1 (minimalPeriod_three h'.2.1 h'.2.2.1)).unique c.2 h'.2.1 h2 r1

lemma InnerPt.innerMap_of_le {c : MandelbrotSet} (I : InnerPt c w) (h : ‖innerMul c‖ ≤ 1) : innerMap c = innerMul c := by
  obtain ⟨y, hy⟩ := I.exists_other
  rw [I.innerMul_eq hy] at h ⊢
  rw [I.innerMap_eq (ζ := fun _ => y) hy, cycleMap_of_le (ζ := fun _ => y) (n := 3) h]

/-- **`τ ≠ 1` on `M ∩ W`.** -/
lemma InnerPt.innerMap_ne_one {c : MandelbrotSet} (I : InnerPt c w) : innerMap c ≠ 1 := by
  obtain ⟨y, hy⟩ := I.exists_other
  rw [I.innerMap_eq (ζ := fun _ => y) hy]
  intro e
  by_cases h : ‖deriv ((fc c)^[3]) y‖ ≤ 1
  · rw [cycleMap_of_le (ζ := fun _ => y) (n := 3) h] at e; exact I.deriv_ne_one hy e
  · have := cycleRoot_cycleMap (ζ := fun _ => y) (n := 3) (not_le.1 h) hy.2.1 (minimalPeriod_three hy.2.1 hy.2.2.1)
    rw [e] at this; exact I.not_cycleRoot_one hy (not_le.1 h) this

section Local

variable {r : ℝ} (hr : ∀ c ∈ ball (-7 / 4 : ℂ) r, c ∈ MandelbrotSet → c ∈ airWake → ∃ w, InnerPt c w)
include hr

lemma eventually_innerPt {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball (-7 / 4 : ℂ) r) (hcW : (c : ℂ) ∈ airWake) : ∀ᶠ c' : MandelbrotSet in 𝓝 c,
    ∃ w, InnerPt c' w := by
  filter_upwards [(continuous_subtype_val.tendsto c).eventually ((isOpen_ball.eventually_mem hc).and (isOpen_airWake.eventually_mem hcW))] with c' h
  exact hr c' h.1 c'.2 h.2

lemma continuousAt_inner {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball (-7 / 4 : ℂ) r) (hcW : (c : ℂ) ∈ airWake) :
    ContinuousAt innerMap c ∧ ContinuousAt (fun c : MandelbrotSet => innerMul c) c ∧ (1 < ‖innerMul c‖ → ∀ᶠ c' in 𝓝 c, innerMap c' = innerMap c) := by
  obtain ⟨w, I⟩ := hr c hc c.2 hcW
  obtain ⟨y, hy⟩ := I.exists_other
  obtain ⟨ζ, rfl, h2, h3, h4⟩ := I.continuation hy
  have h5 := (continuous_subtype_val.tendsto c).eventually h4
  have h3' : ∀ᶠ c' in 𝓝 (c : ℂ), (fc c')^[3] (ζ c') = ζ c' ∧ Function.minimalPeriod (fc c') (ζ c') = 3 :=
    h3.mono fun c' h => ⟨h.1, minimalPeriod_three h.1 h.2⟩
  refine ⟨(continuousAt_cycleMap h2.continuousAt h3').congr ?_, ?_, fun h => ?_⟩
  · filter_upwards [eventually_innerPt hr hc hcW, h5] with c' ⟨w', I'⟩ h6 using (I'.innerMap_eq (h6 c'.2)).symm
  · refine (ContinuousAt.comp (g := fun c' => deriv ((fc c')^[3]) (ζ c')) (analyticAt_multiplier 3 h2).continuousAt
      continuous_subtype_val.continuousAt).congr ?_
    filter_upwards [eventually_innerPt hr hc hcW, h5] with c' ⟨w', I'⟩ h6 using (I'.innerMul_eq (h6 c'.2)).symm
  · filter_upwards [eventually_innerPt hr hc hcW, h5, cycleMap_eventually_eq h2.continuousAt h3' (by rwa [← I.innerMul_eq hy])] with c' ⟨w', I'⟩ h6 h7
    rw [I'.innerMap_eq (h6 c'.2), h7, I.innerMap_eq hy]

/-- **`τ` is locally open** at the points where `|μ| ≤ 1`. -/
lemma innerMap_open {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball (-7 / 4 : ℂ) r) (hcW : (c : ℂ) ∈ airWake) (h1 : ‖innerMul c‖ ≤ 1)
    {s : Set MandelbrotSet} (hs : s ∈ 𝓝 c) : innerMap '' (s ∩ {c | ‖innerMul c‖ ≤ 1}) ∈ 𝓝[closedBall 0 1] innerMap c := by
  obtain ⟨w, I⟩ := hr c hc c.2 hcW
  obtain ⟨y, hy⟩ := I.exists_other
  obtain ⟨ζ, rfl, h2, h3, h4⟩ := I.continuation hy
  set lam : ℂ → ℂ := fun c' => deriv ((fc c')^[3]) (ζ c') with hlam
  obtain ⟨O, hO, hOc⟩ := mem_nhds_subtype _ _ _ |>.1 hs
  obtain ⟨ρ, hρ, H⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually_analyticAt.and (h3.and (h4.and
    ((eventually_mem_set.2 hO).and ((isOpen_ball.eventually_mem hc).and (isOpen_airWake.eventually_mem hcW))))))
  have hcρ : (c : ℂ) ∈ ball (c : ℂ) ρ := mem_ball_self hρ
  have hopen : ∀ s ⊆ ball (c : ℂ) ρ, IsOpen s → IsOpen (lam '' s) :=
    (AnalyticOnNhd.is_constant_or_isOpen (fun c' hc' => analyticAt_multiplier 3 (H c' hc').1) (convex_ball _ _).isPreconnected).resolve_left
      fun ⟨v, hv⟩ => (infinite_of_mem_nhds _ (ball_mem_nhds (c : ℂ) hρ)) ((finite_deriv_three v).subset fun c' hc' =>
        ⟨ζ c', dynThree_eq_zero (H c' hc').2.1.1 (H c' hc').2.1.2, hv c' hc'⟩)
  have e0 : innerMap c = lam c := by rw [I.innerMap_of_le h1, I.innerMul_eq hy]
  rw [e0, mem_nhdsWithin]
  refine ⟨lam '' ball (c : ℂ) ρ, hopen _ Subset.rfl isOpen_ball, mem_image_of_mem _ hcρ, ?_⟩
  rintro _ ⟨⟨c', hc', rfl⟩, h5⟩
  have h5 : ‖lam c'‖ ≤ 1 := by simpa using h5
  have hc'M := mem_mandelbrot_of_norm_le isOpen_ball hopen
    (fun c hc h => mem_mandelbrot_of_attracting (n := 3) (by norm_num) (H c hc).2.1.1 h) hc' h5
  obtain ⟨-, -, a1, a2, a3, a4⟩ := H c' hc'
  obtain ⟨w', I'⟩ := hr c' a3 hc'M a4
  have e1 := I'.innerMul_eq (a1 hc'M)
  have h6 : ‖innerMul c'‖ ≤ 1 := by rw [e1]; exact h5
  exact ⟨⟨c', hc'M⟩, ⟨hOc a2, h6⟩, by rw [I'.innerMap_of_le (c := ⟨c', hc'M⟩) h6]; exact e1⟩

/-- `μ(c)` is near `1` for `c` near `-7/4`. -/
lemma tendsto_innerMul {b₀ : MandelbrotSet} (hb : (b₀ : ℂ) = -7 / 4) (hr0 : 0 < r) : ContinuousAt (fun c : MandelbrotSet => innerMul c) b₀ := by
  have h0 : innerMul b₀ = 1 := by rw [hb]; exact innerMul_of_not_mem not_mem_airWake
  have hg : Tendsto (fun c : MandelbrotSet => ‖4 * (c : ℂ) + 7‖ + 4 * ‖(c : ℂ)‖ * Real.sqrt ‖4 * (c : ℂ) + 7‖) (𝓝 b₀) (𝓝 0) := by
    have : Continuous fun c : MandelbrotSet => ‖4 * (c : ℂ) + 7‖ + 4 * ‖(c : ℂ)‖ * Real.sqrt ‖4 * (c : ℂ) + 7‖ := by fun_prop
    refine this.tendsto' _ _ ?_
    rw [hb, show 4 * (-7 / 4 : ℂ) + 7 = 0 by norm_num]; simp
  rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [(continuous_subtype_val.tendsto b₀).eventually (isOpen_ball.eventually_mem (by rw [hb]; exact mem_ball_self hr0))] with c hc
  by_cases hcW : (c : ℂ) ∈ airWake
  · obtain ⟨w, I⟩ := hr c hc c.2 hcW
    obtain ⟨y, hy⟩ := I.exists_other
    have h1 := cycSum_sq hy.dyn
    have h2 : ‖2 * cycSum c y + 1‖ = Real.sqrt ‖4 * (c : ℂ) + 7‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (2 * cycSum c y + 1)), ← norm_pow, ← norm_neg (4 * (c : ℂ) + 7)]
      congr 2; linear_combination 4 * h1
    rw [I.innerMul_eq hy, deriv_three hy.dyn,
      show 8 * (1 + (c : ℂ) + c * cycSum c y) - 1 = (4 * (c : ℂ) + 7) + 4 * c * (2 * cycSum c y + 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, h2, norm_mul]; norm_num
  · rw [innerMul_of_not_mem hcW, sub_self, norm_zero]; positivity

lemma continuousAt_innerMap_root {b₀ : MandelbrotSet} (hb : (b₀ : ℂ) = -7 / 4) (hr0 : 0 < r) : ContinuousAt innerMap b₀ := by
  have h0 : innerMul b₀ = 1 := by rw [hb]; exact innerMul_of_not_mem not_mem_airWake
  have h0' : innerMap b₀ = 1 := innerMap_of_not_mem (by rw [hb]; exact not_mem_airWake)
  have hμ := tendsto_innerMul hr hb hr0
  have hR : ContinuousAt (fun c : MandelbrotSet => rootRadius 3 (innerMul c)) b₀ :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul ((continuousAt_const.max hμ.norm).log (by positivity)))
  have hR0 : rootRadius 3 (innerMul b₀) = 0 := by simp [rootRadius, h0]
  have hg : Tendsto (fun c : MandelbrotSet => 2 * rootRadius 3 (innerMul c) + ‖innerMul c - 1‖) (𝓝 b₀) (𝓝 0) := by
    have h1 := hR.tendsto.const_mul 2
    have h2 := (hμ.tendsto.sub_const 1).norm
    rw [hR0, mul_zero] at h1
    rw [h0, sub_self, norm_zero] at h2
    simpa using h1.add h2
  rw [ContinuousAt, h0', tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [(continuous_subtype_val.tendsto b₀).eventually (isOpen_ball.eventually_mem (by rw [hb]; exact mem_ball_self hr0)),
    hR.eventually_lt continuousAt_const (by rw [hR0]; exact one_pos)] with c hc h3
  have hR1 : 0 ≤ rootRadius 3 (innerMul c) := Real.sqrt_nonneg _
  by_cases hcW : (c : ℂ) ∈ airWake
  · obtain ⟨w, I⟩ := hr c hc c.2 hcW
    have h4 : ‖innerMap c - innerMul c‖ ≤ 2 * rootRadius 3 (innerMul c) := by
      by_cases h : ‖innerMul c‖ ≤ 1
      · rw [I.innerMap_of_le h, sub_self, norm_zero]; positivity
      · obtain ⟨y, hy⟩ := I.exists_other
        have hd := I.innerMul_eq hy
        have hrep : 1 < ‖deriv ((fc c)^[3]) y‖ := by rw [← hd]; exact not_le.1 h
        have h5 := (cycleRoot_cycleMap (ζ := fun _ => y) (n := 3) hrep hy.2.1 (minimalPeriod_three hy.2.1 hy.2.2.1)).norm_sub_le c.2 hy.2.1 hrep
          (by rw [← hd]; exact h3.le)
        rwa [← hd, ← I.innerMap_eq (ζ := fun _ => y) hy] at h5
    calc _ = ‖(innerMap c - innerMul c) + (innerMul c - 1)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  · rw [innerMap_of_not_mem hcW, sub_self, norm_zero]; positivity

end Local

/-! ## The inner neighbourhood -/

/-- **The inner part of `M` at `-7/4`**: `M ∩ cl W` has arbitrarily small connected neighbourhoods `N` at `-7/4`, and `N` is a neighbourhood in `M` of each
of its other points. -/
theorem airplane_inner_nhd {ε : ℝ} (hε : 0 < ε) : ∃ N ⊆ MandelbrotSet ∩ closure airWake, (-7 / 4 : ℂ) ∈ N ∧ IsPreconnected N ∧ N ⊆ ball (-7 / 4) ε ∧
    (∃ O, IsOpen O ∧ (-7 / 4 : ℂ) ∈ O ∧ O ∩ (MandelbrotSet ∩ closure airWake) ⊆ N) ∧
    ∀ x ∈ N, x ≠ -7 / 4 → ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ MandelbrotSet ⊆ N := by
  have : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.1 isCompact_mandelbrot
  obtain ⟨h₁, h₂⟩ := airplane_rays
  obtain ⟨r, hr0, hr⟩ := exists_innerPt
  set b₀ : MandelbrotSet := ⟨-7 / 4, mem_mandelbrot_of_tendsto h₁⟩ with hb₀
  have hb : (b₀ : ℂ) = -7 / 4 := rfl
  set ρ := min (r / 2) (ε / 2) with hρd
  have hρ : 0 < ρ := lt_min (half_pos hr0) (half_pos hε)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr0)
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  set K : Set MandelbrotSet := {c | dist c b₀ ≤ ρ ∧ (c : ℂ) ∈ closure airWake} with hK
  have hK1 : IsClosed {c : MandelbrotSet | dist c b₀ ≤ ρ} := isClosed_le (continuous_id.dist continuous_const) continuous_const
  have hK2 : IsClosed {c : MandelbrotSet | (c : ℂ) ∈ closure airWake} := isClosed_closure.preimage continuous_subtype_val
  have hKcl : IsClosed K := hK1.inter hK2
  have hKr : ∀ c ∈ K, (c : ℂ) ∈ ball (-7 / 4 : ℂ) r := fun c hc => lt_of_le_of_lt hc.1 hρr
  have hKW : ∀ c ∈ K, c ≠ b₀ → (c : ℂ) ∈ airWake := fun c hc hne => by
    by_contra h
    exact hne (Subtype.ext (frontier_wake_inter_mandelbrot h₁ h₂ ⟨⟨hc.2, by rwa [(isOpen_wake h₁ h₂).interior_eq]⟩, c.2⟩))
  have hb₀K : b₀ ∈ K := ⟨by rw [dist_self]; exact hρ.le, root_mem_closure_wake h₁ (by norm_num) (by norm_num)⟩
  have hτ0 : innerMap b₀ = 1 := innerMap_of_not_mem not_mem_airWake
  have hμ0 : innerMul b₀ = 1 := innerMul_of_not_mem not_mem_airWake
  have hτc : ContinuousOn innerMap K := fun c hc => by
    by_cases h : c = b₀
    · rw [h]; exact (continuousAt_innerMap_root hr hb hr0).continuousWithinAt
    · exact (continuousAt_inner hr (hKr c hc) (hKW c hc h)).1.continuousWithinAt
  have hμc : ContinuousOn (fun c : MandelbrotSet => innerMul c) K := fun c hc => by
    by_cases h : c = b₀
    · rw [h]; exact (tendsto_innerMul hr hb hr0).continuousWithinAt
    · exact (continuousAt_inner hr (hKr c hc) (hKW c hc h)).2.1.continuousWithinAt
  have hfib : ∀ c ∈ K, innerMap c = 1 → c = b₀ := fun c hc e => by
    by_contra h
    obtain ⟨w, I⟩ := hr c (hKr c hc) c.2 (hKW c hc h)
    exact I.innerMap_ne_one e
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ c ∈ K, dist (innerMap c) 1 < δ → dist c b₀ < ρ := by
    have h1 : IsClosed (innerMap '' (K ∩ {c : MandelbrotSet | dist c b₀ = ρ})) :=
      ((hKcl.inter (isClosed_eq (continuous_id.dist continuous_const) continuous_const)).isCompact.image_of_continuousOn
        (hτc.mono inter_subset_left)).isClosed
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 h1.isOpen_compl 1 (by
      rintro ⟨c, ⟨hc, h2⟩, e⟩
      have h2 : dist c b₀ = ρ := h2
      rw [hfib c hc e, dist_self] at h2
      exact hρ.ne h2)
    exact ⟨δ, hδ, fun c h2 h3 => lt_of_le_of_ne h2.1 fun h4 => h h3 ⟨c, ⟨h2, h4⟩, rfl⟩⟩
  set N : Set MandelbrotSet := {c | c ∈ K ∧ dist (innerMap c) 1 < δ} with hN
  have hNK : N ⊆ K := fun c hc => hc.1
  have hb₀N : b₀ ∈ N := ⟨hb₀K, by rw [hτ0, dist_self]; exact hδ⟩
  have hNo : ∀ c ∈ N, c ≠ b₀ → N ∈ 𝓝 c := fun c hc hne => by
    have hcW := hKW c hc.1 hne
    filter_upwards [((continuous_id.dist continuous_const).continuousAt).eventually_lt (continuousAt_const (y := ρ)) (hsmall c hc.1 hc.2),
      (continuous_subtype_val.tendsto c).eventually (isOpen_airWake.eventually_mem hcW),
      ((continuousAt_inner hr (hKr c hc.1) hcW).1.dist continuousAt_const).eventually_lt continuousAt_const hc.2] with c' a1 a2 a3
    exact ⟨⟨le_of_lt a1, subset_closure a2⟩, a3⟩
  have hNc : IsPreconnected N := by
    refine isPreconnected_of_localOpen (D := {c | c ∈ K ∧ ‖innerMul c‖ ≤ 1}) hKcl hNK hb₀N hτc (fun c hc => ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩)
      norm_one.le hδ hNo hfib (hμc.norm.preimage_isClosed_of_isClosed hKcl isClosed_Iic) (fun c hc => hc.1) (fun c hc => ?_) (fun c hc hcD => ?_)
      fun c hc hcD hne s hs => ?_
    · by_cases h : c = b₀
      · rw [h, hτ0, norm_one]
      · obtain ⟨w, I⟩ := hr c (hKr c hc.1) c.2 (hKW c hc.1 h)
        rw [I.innerMap_of_le hc.2]; exact hc.2
    · have h1 : 1 < ‖innerMul c‖ := by by_contra h; exact hcD ⟨hc.1, not_lt.1 h⟩
      have hne : c ≠ b₀ := by rintro rfl; rw [hμ0, norm_one] at h1; exact lt_irrefl _ h1
      exact (continuousAt_inner hr (hKr c hc.1) (hKW c hc.1 hne)).2.2 h1
    · refine mem_of_superset (innerMap_open hr (hKr c hc.1) (hKW c hc.1 hne) hcD.2 (inter_mem hs (hNo c hc hne))) (image_mono ?_)
      exact fun x hx => ⟨hx.1.1, hx.1.2.1, hx.2⟩
  refine ⟨Subtype.val '' N, ?_, ⟨b₀, hb₀N, rfl⟩, hNc.image _ continuous_subtype_val.continuousOn, ?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩; exact ⟨c.2, hc.1.2⟩
  · rintro _ ⟨c, hc, rfl⟩; exact lt_of_le_of_lt hc.1.1 hρε
  · obtain ⟨O, hO, hOc⟩ := mem_nhds_subtype _ _ _ |>.1 (inter_mem (ball_mem_nhds b₀ hρ)
      (((continuousAt_innerMap_root hr hb hr0).dist continuousAt_const).eventually_lt (continuousAt_const (y := δ))
        (by rw [hτ0, dist_self]; exact hδ)))
    obtain ⟨V, hVO, hV, hbV⟩ := _root_.mem_nhds_iff.1 hO
    exact ⟨V, hV, hbV, fun x hx => ⟨⟨x, hx.2.1⟩, ⟨⟨le_of_lt (hOc (hVO hx.1)).1, hx.2.2⟩, (hOc (hVO hx.1)).2⟩, rfl⟩⟩
  · rintro _ ⟨c, hc, rfl⟩ hne
    obtain ⟨O, hO, hOc⟩ := mem_nhds_subtype _ _ _ |>.1 (hNo c hc fun e => hne (congrArg Subtype.val e))
    obtain ⟨V, hVO, hV, hbV⟩ := _root_.mem_nhds_iff.1 hO
    exact ⟨V, hV, hbV, fun x hx => ⟨⟨x, hx.2⟩, hOc (hVO hx.1), rfl⟩⟩

end

end MLC.Quadratic

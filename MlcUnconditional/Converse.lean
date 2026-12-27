import Mlc.Foundations.FDynPreperiodicLanding
import MLC.ReA
import MlcUnconditional.Exterior
import MlcUnconditional.Implication

/-!
# MLC implies the necklace statement

The proof uses no estimate of the size of a copy, only the continuity of the landing map. Let `M` be locally connected. Then the parameter ray of every angle `θ` lands, at a
point `L(θ)` that depends continuously on `θ`, and `L` is onto `∂M` (Carathéodory).

Let `K` be a copy of period `n` with the root `r`, at which the parameter rays `t < t'` land, and let `x ∈ ∂M` be a point of `K` whose critical orbit is infinite and all of
whose cycles repel. The critical value of `f_x` is in the sector between the dynamical rays `t`, `t'` and their preimages, and this holds for all parameters of `M` near `x`
(`Tn.inn`). If the parameter ray of a dyadic angle `ϑ` lands near `x`, the dynamical ray `ϑ` lands at the critical value, so `ϑ` is within `2^{-n}` of `t` or of `t'`. As
`L(t) = L(t') = r`,

  `‖x - r‖ ≤ ω(2^{-n})`, where `ω` is the modulus of continuity of `L` (`dist_root_le`).

So all the points of `∂M` that are common to a nest are the limit of its roots, and the nest has only one common point.

* **`necklace_of_locallyConnected`**: MLC implies NS.
* **`necklace_iff_locallyConnected`**: NS is equivalent to MLC.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Necklace

open Quadratic Dictionary MLC.Tun

/-- Dyadic angles are dense. -/
lemma exists_dyadic (θ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ (a : ℤ) (k : ℕ), |(a : ℝ) / 2 ^ k - θ| < η := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hη (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨⌊2 ^ k * θ⌋, k, ?_⟩
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h3 : |(⌊2 ^ k * θ⌋ : ℝ) - 2 ^ k * θ| < 1 := by
    rw [abs_lt]; exact ⟨by linarith [Int.lt_floor_add_one (2 ^ k * θ)], by linarith [Int.floor_le (2 ^ k * θ)]⟩
  have h4 : (⌊2 ^ k * θ⌋ : ℝ) / 2 ^ k - θ = (⌊2 ^ k * θ⌋ - 2 ^ k * θ) / 2 ^ k := by field_simp
  rw [h4, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
  have h5 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  nlinarith

/-- Near a parameter of `M` whose cycles all repel, the dynamical ray `0` lands at a repelling fixed point. -/
lemma eventually_ray_zero {x : ℂ} (hx : x ∈ M) (hrep : Fib.AllRep x) :
    ∀ᶠ b in 𝓝 x, b ∈ M → ∃ w, Pseudo.Lands Btt.Rb b 0 w ∧ 1 < ‖deriv (fc b)^[1] w‖ := by
  obtain ⟨w, h1, h2, -⟩ := Free.Tn.hyps.rays.land_per x hx 0 1 one_pos ⟨0, by simp⟩
  have h3 := hrep 1 one_pos w h2
  have hd : ∀ b v : ℂ, deriv (fc b)^[1] v = 2 * v := fun b v => by
    rw [Function.iterate_one]
    have h : HasDerivAt (fun z : ℂ => z ^ 2 + b) (2 * v) v := by simpa using (hasDerivAt_pow 2 v).add_const b
    exact h.deriv
  have h3' : 1 < ‖2 * w‖ := by rw [← hd x w]; exact h3
  have hw0 : w ≠ 0 := fun h => by rw [h, mul_zero, norm_zero] at h3'; linarith
  obtain ⟨B, hB, v, v0, v1, v2⟩ := Free.Tn.hyps.rays.stab x hx 0 0 1 w one_pos ⟨0, by simp⟩ h1 (by simpa using h2) h3 fun i => by
    rw [Function.iterate_fixed (show f x w = w from h2) i]; exact hw0
  have v3 : ContinuousWithinAt v (B ∩ M) x := by
    have h4 := v2 (x, 0) ⟨⟨mem_of_mem_nhds hB, hx⟩, self_mem_Ici⟩
    have h5 : ContinuousWithinAt (fun c : ℂ => (c, (0 : ℝ))) (B ∩ M) x := by fun_prop
    have h6 := ContinuousWithinAt.comp (g := fun x : ℂ × ℝ => Pseudo.withEnd (v x.1) (Btt.Rb x.1 0) x.2) (f := fun c : ℂ => (c, (0 : ℝ))) h4 h5 fun c hc => ⟨hc, self_mem_Ici⟩
    simpa [Function.comp_def, Pseudo.withEnd_zero] using h6
  have h4 : ∀ᶠ b in 𝓝[B ∩ M] x, 1 < ‖2 * v b‖ := by
    have h5 : ContinuousWithinAt (fun b => ‖2 * v b‖) (B ∩ M) x := (continuousWithinAt_const.mul v3).norm
    exact h5.eventually (lt_mem_nhds (by simpa only [v0] using h3'))
  rw [eventually_nhdsWithin_iff] at h4
  filter_upwards [h4, hB] with b h5 h6 h7
  exact ⟨v b, v1 b ⟨h6, h7⟩, by rw [hd]; exact h5 ⟨h6, h7⟩⟩

/-- **A parameter ray of a dyadic angle that lands in a copy near `x`** has an angle in one of the two outer arcs of the copy. -/
lemma eventually_outer {n : ℕ} {t t' : ℝ} {r x : ℂ} (P : Po n t t' r) (hx : x ∈ M) (hC : x ∈ Co n t t' r) (hrep : Fib.AllRep x)
    (horb : ∀ i m, 0 < m → (f x)^[m] (Thurston.z x i) ≠ Thurston.z x i) (hxr : x ≠ r) :
    ∀ᶠ b in 𝓝 x, ∀ (a : ℤ) (k : ℕ), Tendsto (paraRay (a / 2 ^ k)) (𝓝[>] 1) (𝓝 b) →
      ∃ j : ℤ, (a : ℝ) / 2 ^ k + j ∈ Ioo t (t + (t' - t) / 2 ^ n) ∨ (a : ℝ) / 2 ^ k + j ∈ Ioo (t' - (t' - t) / 2 ^ n) t' := by
  obtain ⟨hW, hz⟩ := (Free.Tn.co_iff P hx hxr).1 hC
  have hn := Tn.npos P
  have h1 : Thurston.z x (0 * n + 1) ∈ Tn.S4 n t t' x := Free.Tn.s4_of_clos P hx hW (fun h => horb ((0 + 1) * n + 1) n hn (by
    refine Eq.trans ?_ h
    show (f x)^[n] ((f x)^[(0 + 1) * n + 1] 0) = (f x)^[(0 + 2) * n + 1] 0
    rw [← Function.iterate_add_apply]; congr 1; ring)) (hz 0)
  have hz1 : ∀ b : ℂ, Thurston.z b (0 * n + 1) = b := fun b => by simp [Thurston.z, f]
  rw [hz1] at h1
  have h2 : ∀ᶠ b in 𝓝 x, b ∈ M → b ∈ Tn.S4 n t t' b := ((continuous_id.prodMk continuous_id).tendsto x).eventually (Free.Tn.inn P hx hW h1)
  filter_upwards [h2, (Tn.wp_open P).mem_nhds hW, eventually_ray_zero hx hrep] with b h3 h4 h5 a k hl
  have hbQ : b ∈ MandelbrotSet := mem_mandelbrot_of_tendsto hl
  have hb : b ∈ M := by rw [M_eq]; exact hbQ
  obtain ⟨w, h6, h7⟩ := h5 hb
  -- the dynamical ray lands at the critical value
  have h2k : (2 : ℝ) ^ k * (a / 2 ^ k) = a := by field_simp
  have h8 : Tendsto (fun s : ℝ => dynRay b (2 ^ k * (a / 2 ^ k)) s) (𝓝[>] 1) (𝓝 w) := by
    refine Tendsto.congr' ?_ ((lands_iff hbQ).2 h6)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : (1 : ℝ) < s := hs
    rw [h2k, show (a : ℝ) = 0 + (a : ℤ) by simp, dynRay_add_int b _ _ (by linarith)]
  have h9 := dynRay_lands_at_paraRay_landing (k := k) (p := 1) le_rfl (m := a) (by rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, h2k]; ring) hl h8 h7
  obtain ⟨y, y', α, U', U, e, D, -⟩ := Free.Tn.data4 P hb h4
  have h10 := h3 hb
  rw [(Tn.s4_eq D).1] at h10
  exact (Free.Tn.hyps.dyn hb).ray_sec' Free.Tn.hyps.jan D.crit D.pull (Fbr.self_fill hb) h10 ((lands_iff hbQ).1 h9)

/-- **The distance to the root of a copy.** `L` is the landing map of the parameter rays, `ε` a bound for its oscillation at the scale `δ ≥ 2^{-n}`. -/
theorem dist_root_le {L : ℝ → ℂ} (hLc : Continuous L) (hL1 : ∀ θ, L (θ + 1) = L θ) (hLl : ∀ θ, Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 (L θ))) {δ ε : ℝ}
    (hδ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, dist s s' < δ → dist (L s) (L s') ≤ ε) {n : ℕ} (hn : (1 / 2 : ℝ) ^ n ≤ δ) {t t' : ℝ} {r x : ℂ} (P : Po n t t' r)
    (hx : x ∈ range L) (hxM : x ∈ M) (hC : x ∈ Co n t t' r) (hrep : Fib.AllRep x) (horb : ∀ i m, 0 < m → (f x)^[m] (Thurston.z x i) ≠ Thurston.z x i) (hxr : x ≠ r) :
    dist x r ≤ ε := by
  obtain ⟨θ, rfl⟩ := hx
  have hLz : ∀ (j : ℤ) (θ : ℝ), L (θ + j) = L θ := fun j θ => by
    have h : Function.Periodic L 1 := hL1
    simpa using h.int_mul j θ
  have ht : L t = r := tendsto_nhds_unique (pLands_of_tendsto (hLl t)) P.lands
  have ht' : L t' = r := tendsto_nhds_unique (pLands_of_tendsto (hLl t')) P.lands'
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 := (hLc.tendsto θ).eventually ((eventually_outer P hxM hC hrep horb hxr).and (ball_mem_nhds _ hη))
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨a, k, hak⟩ := exists_dyadic θ hρ
  obtain ⟨h3, h4⟩ := h2 (by rw [Real.dist_eq]; exact hak)
  obtain ⟨j, hj⟩ := h3 a k (hLl _)
  have p1 := P.pos; have p2 := P.lt; have p3 := P.lt_one
  have hw : (t' - t) / 2 ^ n ≤ δ := by
    refine le_trans ?_ hn
    rw [one_div, inv_pow, ← one_div]; gcongr; linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hn
  have hw1 : (t' - t) / 2 ^ n ≤ t' - t := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
  have key : dist (L (a / 2 ^ k)) r ≤ ε := by
    rw [← hLz j]
    rcases hj with hj | hj
    · rw [← ht]
      refine hδ _ ⟨by linarith [hj.1], by linarith [hj.2]⟩ _ ⟨by linarith, by linarith⟩ ?_
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · rw [← ht']
      refine hδ _ ⟨by linarith [hj.1], by linarith [hj.2]⟩ _ ⟨by linarith, by linarith⟩ ?_
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  calc dist (L θ) r ≤ dist (L θ) (L (a / 2 ^ k)) + dist (L (a / 2 ^ k)) r := dist_triangle _ _ _
    _ ≤ ε + η := by rw [dist_comm] at h4; linarith

/-- Every parameter of a nest has infinitely many renormalizations. -/
lemma renPeriods_infinite {l : ℕ → T.P} {x : M} (hx : T.Itin x l) : (renPeriods x).Infinite :=
  (Set.infinite_range_of_injective ((strictMono_nat_of_lt_succ fun n => T.lvlPeriod_lt l n).injective.comp (add_left_injective 1))).mono
    (by rintro _ ⟨n, rfl⟩; exact level_mem x l hx (n + 1) (by omega))

/-- **A nest with two common points has two common points in `∂M`**: a component of the interior of `M` that meets a copy is in the copy. -/
lemma two_frontier {l : ℕ → T.P} {c c' : M} (hc : T.Itin c l) (hc' : T.Itin c' l) (hne : c' ≠ c) :
    ∃ x x' : M, (x : ℂ) ∈ frontier M ∧ (x' : ℂ) ∈ frontier M ∧ x' ≠ x ∧ T.Itin x l ∧ T.Itin x' l := by
  set F : Set ℂ := ⋂ n, Subtype.val '' T.copy (T.pre l n) with hF
  have hmem : ∀ x ∈ F, ∃ y : M, (y : ℂ) = x ∧ T.Itin y l := fun x hx => by
    obtain ⟨y, -, rfl⟩ := mem_iInter.1 hx 0
    refine ⟨y, rfl, fun n => ?_⟩
    obtain ⟨y', h1, h2⟩ := mem_iInter.1 hx n
    rwa [Subtype.ext h2] at h1
  have hFi : ∀ y : M, T.Itin y l → (y : ℂ) ∈ F := fun y hy => mem_iInter.2 fun n => ⟨y, hy n, rfl⟩
  have hFc : IsClosed F := isClosed_iInter fun n => ((isCompact_copy _).image continuous_subtype_val).isClosed
  have hFM : F ⊆ M := fun x hx => by obtain ⟨y, rfl, -⟩ := hmem x hx; exact y.2
  have hfr : frontier F ⊆ frontier M := fun x hx => by
    have hxF : x ∈ F := hFc.frontier_subset hx
    refine ⟨subset_closure (hFM hxF), fun hxi => hx.2 ?_⟩
    obtain ⟨y, rfl, hy⟩ := hmem x hxF
    refine mem_interior.2 ⟨connectedComponentIn (interior M) y, fun w hw => mem_iInter.2 fun n => ?_, isOpen_interior.connectedComponentIn, mem_connectedComponentIn hxi⟩
    cases n with
    | zero => exact ⟨⟨w, interior_subset (connectedComponentIn_subset _ _ hw)⟩, ⟨_, rfl⟩, rfl⟩
    | succ n =>
      obtain ⟨t, t', r, P, hCo, -⟩ := Free.Wr.copy_of (Free.Tn.sys Free.Tn.dht) Free.Tn.dht l n
      rw [← hCo]
      exact Free.Re.int_copy P hxi (by rw [hCo]; exact ⟨y, hy _, rfl⟩) (fun i m hm => (Fbr.mcM81 (renPeriods_infinite hy)).2 i m hm) hw
  have hbd : Bornology.IsBounded F := isCompact_M.isBounded.subset hFM
  have hns : ¬ (frontier F).Subsingleton := fun hs => by
    rcases (interior F).eq_empty_or_nonempty with h0 | h0
    · have e : F = frontier F := by rw [hFc.frontier_eq, h0, sdiff_empty]
      exact hne (Subtype.ext (hs (e ▸ hFi c' hc') (e ▸ hFi c hc)))
    · exact Tn.no_finite isOpen_interior (hbd.subset interior_subset) h0 hs.finite frontier_interior_subset
  obtain ⟨x, hx, x', hx', hxx⟩ := not_subsingleton_iff.1 hns
  obtain ⟨y, rfl, hy⟩ := hmem x (hFc.frontier_subset hx)
  obtain ⟨y', rfl, hy'⟩ := hmem x' (hFc.frontier_subset hx')
  exact ⟨y, y', hfr hx, hfr hx', fun e => hxx (congrArg Subtype.val e).symm, hy, hy'⟩

/-- **MLC implies the necklace statement.** -/
theorem necklace_of_locallyConnected (h : LocallyConnectedSpace M) : Statement := by
  intro l
  refine (Research.Nest.tendsto_diam_zero_iff (fun _ => isCompact_copy _) (antitone_copy l)).2 fun c hc c' hc' => ?_
  by_contra hne
  have S := Free.Tn.sys Free.Tn.dht
  obtain ⟨x, x', f1, f2, hxx, hx, hx'⟩ := two_frontier (mem_iInter.1 hc) (mem_iInter.1 hc') (Ne.symm hne)
  -- the landing map
  obtain ⟨L, hLc, hL1, hLf, hLl⟩ := exists_landing_map (by rw [← M_eq]; exact h)
  rw [← M_eq] at hLf
  refine hxx (Subtype.ext (eq_of_forall_dist_le fun ε hε => ?_))
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hLc.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨t, t', r, P, hCo, -⟩ := Free.Wr.copy_of S Free.Tn.dht l N
  have hper : N ≤ T.lvlPeriod l (N + 1) := (strictMono_nat_of_lt_succ (f := T.lvlPeriod l) fun n => T.lvlPeriod_lt l n).id_le _ |>.trans' (Nat.le_succ N)
  have key : ∀ y : M, (y : ℂ) ∈ frontier M → T.Itin y l → dist (y : ℂ) r ≤ ε / 2 := fun y hy hyl => by
    obtain ⟨a1, a2⟩ := Fbr.mcM81 (renPeriods_infinite hyl)
    refine dist_root_le hLc hL1 hLl (fun s hs s' hs' hd => (h1 s hs s' hs' hd).le) (le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hper) hN.le) P
      (by rw [← hLf] at hy; exact image_subset_range _ _ hy) y.2 (by rw [hCo]; exact ⟨y, hyl _, rfl⟩) a1 (fun i m hm => a2 i m hm) ?_
    rintro e
    obtain ⟨-, -, w, -, -, -, -, -, C, hd⟩ := Free.Tn.root_data P
    rw [← e] at C hd
    have := a1 _ (Tn.npos P) w C.fix
    rw [hd] at this; simp at this
  calc dist (x' : ℂ) x ≤ dist (x' : ℂ) r + dist (x : ℂ) r := dist_triangle_right _ _ _
    _ ≤ ε := by linarith [key x' f2 hx', key x f1 hx]

/-- **The necklace statement is equivalent to MLC.** No estimate of the size of a copy is used in either direction. -/
theorem necklace_iff_locallyConnected : Statement ↔ LocallyConnectedSpace M := ⟨locallyConnected_of_necklace, necklace_of_locallyConnected⟩

end MLC.Necklace

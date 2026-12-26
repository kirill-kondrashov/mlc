import Mlc.Research.Cells

/-!
# Cells are stable under a change of the parameter

Let `c₁ ∈ M`, let the marked points be the landing points of rays `η_i` of period `p`, repelling (`Marked`), and let `S` be a cell of
`f_{c₁}` at a marked point whose region is in an open set `O`.

* `Marked.eventually`: for `c ∈ M` near `c₁` the marked rays land at repelling points.
* **`Cell.eventually`**: for `c ∈ M` near `c₁` the same angles give a cell of `f_c` at the corresponding point, with its region in `O`.

Only finitely many pairs are used, so this is the stability of the landing of finitely many rays and of the sides of finitely many pairs
(`side_stable`), together with the upper semicontinuity of `K_c`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₁ : ℂ}

/-- A dynamical ray with a preperiodic angle lands. -/
lemma exists_lands_of_per (hc : c ∈ MandelbrotSet) {θ : ℝ} {N q : ℕ} (hq : 1 ≤ q)
    (h : ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ N * θ) = 2 ^ N * θ + m) : Lands c θ (lp c θ) := by
  obtain ⟨m, hm⟩ := h
  have h1 : (1 : ℝ) < 2 ^ q := one_lt_pow₀ (by norm_num) (by omega)
  have h2 : ((2 : ℝ) ^ q - 1) * 2 ^ N ≠ 0 := by
    have : (0 : ℝ) < (2 ^ q - 1) := by linarith
    positivity
  have e : (((m : ℚ) / ((2 ^ q - 1) * 2 ^ N) : ℚ) : ℝ) = θ := by
    push_cast
    rw [div_eq_iff h2]; linear_combination -hm
  obtain ⟨w, hw⟩ := (isInvBottcher_psiU hc).extRay_lands_rat ((m : ℚ) / ((2 ^ q - 1) * 2 ^ N))
  rw [e] at hw
  have hl : Lands c θ w := tendsto_dynRay_of_extRay hw
  rwa [hl.lp_eq]

/-- The marked periodic points: the landing points of the rays `η i`, `i < n`, of period `p`. -/
structure Marked (c : ℂ) (p n : ℕ) (η : ℕ → ℝ) : Prop where
  hp : 1 ≤ p
  mem : c ∈ MandelbrotSet
  per : ∀ i < n, ∃ m : ℤ, (2 : ℝ) ^ p * η i = η i + m
  rep : ∀ i < n, 1 < ‖deriv ((fc c)^[p]) (lp c (η i))‖

namespace Marked

variable {p n : ℕ} {η : ℕ → ℝ}

lemma lands (H : Marked c p n η) {i : ℕ} (hi : i < n) : Lands c (η i) (lp c (η i)) :=
  exists_lands_of_per (N := 0) H.mem H.hp (by simpa using H.per i hi)

lemma fix (H : Marked c p n η) {i : ℕ} (hi : i < n) : (fc c)^[p] (lp c (η i)) = lp c (η i) := by
  obtain ⟨m, hm⟩ := H.per i hi
  exact iterate_fixed_of_landing H.mem hm (H.lands hi)

end Marked

/-- **Continuity of the landing point** in `c ∈ M`, for a preperiodic ray that falls on a repelling point. -/
theorem lp_eventually (hc₁ : c₁ ∈ MandelbrotSet) {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p) (hm : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m)
    {z : ℂ} (hz : Lands c₁ (2 ^ k * θ) z) (hrep : 1 < ‖deriv ((fc c₁)^[p]) z‖) {P : ℂ × ℂ → Prop} (hP : ∀ᶠ q in 𝓝 (c₁, lp c₁ θ), P q) :
    ∀ᶠ c in 𝓝 c₁, c ∈ MandelbrotSet → P (c, lp c θ) := by
  obtain ⟨m, hm'⟩ := id hm
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 hP
  obtain ⟨δ, hδ, Hδ⟩ := landing_near_preperiodic hc₁ hp hm' hz hrep (exists_lands_of_per hc₁ hp hm) hε
  filter_upwards [ball_mem_nhds c₁ (lt_min hδ hε)] with c hc hcM
  rw [mem_ball, dist_eq_norm, lt_min_iff] at hc
  refine H ?_
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_lt hc.2 (Hδ c hcM hc.1 _ (exists_lands_of_per hcM hp hm))

lemma eventually_rep {p : ℕ} {z : ℂ} (h : 1 < ‖deriv ((fc c₁)^[p]) z‖) : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₁, z), 1 < ‖deriv ((fc q.1)^[p]) q.2‖ := by
  have e : ∀ q : ℂ × ℂ, deriv ((fc q.1)^[p]) q.2 = iterDeriv p q := fun q => by
    rw [MLC.Foundations.Form.deriv_iterate_fc]; rfl
  simp only [e]
  have h' : 1 < ‖iterDeriv p (c₁, z)‖ := by rw [← e]; exact h
  exact (continuous_iterDeriv p).norm.continuousAt.eventually (lt_mem_nhds h')

lemma eventually_deriv_ne {k : ℕ} {z : ℂ} (h : deriv ((fc c₁)^[k]) z ≠ 0) : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₁, z), deriv ((fc q.1)^[k]) q.2 ≠ 0 := by
  have e : ∀ q : ℂ × ℂ, deriv ((fc q.1)^[k]) q.2 = iterDeriv k q := fun q => by
    rw [MLC.Foundations.Form.deriv_iterate_fc]; rfl
  simp only [e]
  have h' : iterDeriv k (c₁, z) ≠ 0 := by rw [← e]; exact h
  exact (continuous_iterDeriv k).continuousAt.eventually (isOpen_ne.mem_nhds h')

theorem Marked.eventually {p n : ℕ} {η : ℕ → ℝ} (H : Marked c₁ p n η) : ∀ᶠ c in 𝓝 c₁, c ∈ MandelbrotSet → Marked c p n η := by
  have h1 : ∀ᶠ c in 𝓝 c₁, ∀ i ∈ Finset.range n, c ∈ MandelbrotSet → 1 < ‖deriv ((fc c)^[p]) (lp c (η i))‖ := by
    rw [Finset.eventually_all]
    intro i hi
    have hi := Finset.mem_range.1 hi
    exact lp_eventually H.mem (k := 0) H.hp (by simpa using H.per i hi) (by simpa using H.lands hi) (H.rep i hi)
      (eventually_rep (H.rep i hi))
  filter_upwards [h1] with c hc hcM
  exact ⟨H.hp, hcM, H.per, fun i hi => hc i (Finset.mem_range.2 hi) hcM⟩

/-- **Rays that land together** at `c₁` land together for `c ∈ M` near `c₁`. -/
theorem lp_eq_eventually (hc₁ : c₁ ∈ MandelbrotSet) {θ₁ θ₂ : ℝ} {k p : ℕ} (hp : 1 ≤ p)
    (hm₁ : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ₁) = 2 ^ k * θ₁ + m) (hm₂ : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ₂) = 2 ^ k * θ₂ + m)
    (h : lp c₁ θ₁ = lp c₁ θ₂) (hrep : 1 < ‖deriv ((fc c₁)^[p]) ((fc c₁)^[k] (lp c₁ θ₁))‖) (hd : deriv ((fc c₁)^[k]) (lp c₁ θ₁) ≠ 0) :
    ∀ᶠ c in 𝓝 c₁, c ∈ MandelbrotSet → lp c θ₁ = lp c θ₂ := by
  obtain ⟨m₁, e₁⟩ := id hm₁
  obtain ⟨m₂, e₂⟩ := id hm₂
  have l₁ := exists_lands_of_per hc₁ hp hm₁
  have l₂ := exists_lands_of_per hc₁ hp hm₂
  obtain ⟨δ, hδ, H⟩ := landing_together_locally_constant_preperiodic hc₁ hp e₁ e₂ (l₁.iterate hc₁ k) (l₂.iterate hc₁ k) hrep
    (by rw [← h]; exact hrep) l₁ l₂ fun _ => hd
  filter_upwards [ball_mem_nhds c₁ hδ] with c hc hcM
  exact (H c hcM (mem_ball_iff_norm.1 hc) _ _ (exists_lands_of_per hcM hp hm₁) (exists_lands_of_per hcM hp hm₂)).2 h

/-- **The sides of a pair are stable** in `c ∈ M` and in the point. -/
theorem side_eventually (hc₁ : c₁ ∈ MandelbrotSet) {A B : ℝ} {k p : ℕ} (hp : 1 ≤ p)
    (hm₁ : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * A) = 2 ^ k * A + m) (hm₂ : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * B) = 2 ^ k * B + m)
    (h : lp c₁ A = lp c₁ B) (hrep : 1 < ‖deriv ((fc c₁)^[p]) ((fc c₁)^[k] (lp c₁ A))‖) (hd : deriv ((fc c₁)^[k]) (lp c₁ A) ≠ 0) {x₀ : ℂ}
    (hx₀ : PtSide (psiU c₁) A B (lp c₁ A) x₀) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₁, x₀), q.1 ∈ MandelbrotSet → PtSide (psiU q.1) A B (lp q.1 A) q.2 := by
  obtain ⟨m₁, e₁⟩ := id hm₁
  obtain ⟨m₂, e₂⟩ := id hm₂
  have l₁ := exists_lands_of_per hc₁ hp hm₁
  have l₂ := exists_lands_of_per hc₁ hp hm₂
  rw [← h] at l₂
  obtain ⟨φ, s, hs, h1, h2, hJ⟩ := hx₀
  obtain ⟨δ, hδ, H⟩ := side_stable hc₁ hp e₁ e₂ (l₁.iterate hc₁ k) (l₂.iterate hc₁ k) hrep l₁ l₂ hd hs hJ
  have hb : ball c₁ δ ×ˢ ball x₀ δ ∈ 𝓝 (c₁, x₀) := prod_mem_nhds (ball_mem_nhds _ hδ) (ball_mem_nhds _ hδ)
  filter_upwards [hb] with q hq hqM
  obtain ⟨-, E₁, E₂, w, -, -, t₁, -, r₁, r₂, -, -, hx⟩ := H q.1 (mem_ball_iff_norm.1 hq.1)
  have hG := exp_green_zero_of_mem hqM
  rw [hG] at r₁ r₂
  have hw : lp q.1 A = w := by
    refine Lands.lp_eq (t₁.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht using r₁ t ht
  refine ⟨φ, s, hs, h1, h2, ?_⟩
  have hsub : rayGraph (psiU q.1) A B (lp q.1 A) ⊆ {w} ∪ E₁ '' Ioi 1 ∪ E₂ '' Ioi 1 := by
    rintro y (e | ⟨t, ht, e | e⟩)
    · exact Or.inl (Or.inl (e.trans hw))
    · have ht' : (1 : ℝ) < Real.exp t := Real.one_lt_exp_iff.2 ht
      exact Or.inl (Or.inr ⟨Real.exp t, ht', by rw [r₁ _ ht', e, extRay_eq_dynRay]⟩)
    · have ht' : (1 : ℝ) < Real.exp t := Real.one_lt_exp_iff.2 ht
      exact Or.inr ⟨Real.exp t, ht', by rw [r₂ _ ht', e, extRay_eq_dynRay]⟩
  obtain ⟨g, g0, g1, g2⟩ := hx q.2 (mem_ball_iff_norm.1 hq.2)
  exact ⟨g, g0, g1, fun t ht => g2 t (hsub ht)⟩

namespace Cell

variable {p n : ℕ} {η : ℕ → ℝ} {S : Finset PairData} {i₀ : ℕ}

/-- The data of a pair of a cell in the form of the stability lemmas. -/
lemma pair_data (C : Cell c₁ p n (fun i => lp c₁ (η i)) (lp c₁ (η i₀)) S) (H : Marked c₁ p n η) {d : PairData} (hd : d ∈ S) :
    lp c₁ d.A = lp c₁ d.B ∧ 1 < ‖deriv ((fc c₁)^[p]) ((fc c₁)^[d.m] (lp c₁ d.A))‖ ∧ deriv ((fc c₁)^[d.m]) (lp c₁ d.A) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := C.falls d hd
  exact ⟨((C.pair d hd).2.lp_eq).symm, by rw [h2]; exact H.rep _ h1, h3⟩

/-- **A cell of `f_{c₁}` is a cell of `f_c`** for `c ∈ M` near `c₁`, with the region in the same open set. -/
theorem eventually (C : Cell c₁ p n (fun i => lp c₁ (η i)) (lp c₁ (η i₀)) S) (H : Marked c₁ p n η) (hi₀ : i₀ < n) {O : Set ℂ}
    (hO : IsOpen O) (hSO : cellRegion c₁ S ⊆ O) :
    ∀ᶠ c in 𝓝 c₁, c ∈ MandelbrotSet → Cell c p n (fun i => lp c (η i)) (lp c (η i₀)) S ∧ cellRegion c S ⊆ O := by
  have hc₁ := H.mem
  have hp := H.hp
  have per0 : ∀ {θ : ℝ}, (∃ m : ℤ, (2 : ℝ) ^ p * θ = θ + m) → ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ 0 * θ) = 2 ^ 0 * θ + m := fun h => by
    simpa using h
  -- the pairs
  have h1 : ∀ᶠ c in 𝓝 c₁, ∀ d ∈ S, c ∈ MandelbrotSet → lp c d.lo = lp c (η i₀) ∧ lp c d.hi = lp c (η i₀) ∧ lp c d.A = lp c d.B ∧
      lp c d.A ≠ lp c (η i₀) ∧ lp c (2 ^ d.m * d.A) = lp c (η d.i) ∧ deriv ((fc c)^[d.m]) (lp c d.A) ≠ 0 := by
    rw [Finset.eventually_all]
    intro d hd
    have g := C.good d hd
    obtain ⟨p1, p2, p3⟩ := C.pair_data H hd
    obtain ⟨f1, f2, -⟩ := C.falls d hd
    have q1 := lp_eq_eventually hc₁ (k := 0) hp (per0 g.per_lo) (per0 (H.per _ hi₀)) (C.lo d hd).lp_eq
      (by rw [(C.lo d hd).lp_eq]; exact H.rep _ hi₀) (by simp)
    have q2 := lp_eq_eventually hc₁ (k := 0) hp (per0 g.per_hi) (per0 (H.per _ hi₀)) (C.hi d hd).lp_eq
      (by rw [(C.hi d hd).lp_eq]; exact H.rep _ hi₀) (by simp)
    have q3 := lp_eq_eventually hc₁ hp g.per_A g.per_B p1 p2 p3
    have e2 : lp c₁ (2 ^ d.m * d.A) = lp c₁ (η d.i) := by
      rw [((C.pair d hd).1.iterate hc₁ d.m).lp_eq]; exact f2
    have hr5 : 1 < ‖deriv ((fc c₁)^[p]) (lp c₁ (2 ^ d.m * d.A))‖ := by rw [e2]; exact H.rep _ f1
    have q5 := lp_eq_eventually (θ₁ := 2 ^ d.m * d.A) (θ₂ := η d.i) hc₁ (k := 0) hp (per0 g.per_A) (per0 (H.per _ f1)) e2 hr5
      (by rw [Function.iterate_zero, deriv_id]; exact one_ne_zero)
    have q6 := lp_eventually hc₁ hp g.per_A ((C.pair d hd).1.iterate hc₁ d.m) p2 (eventually_deriv_ne p3)
    -- the landing points stay different
    obtain ⟨U, V, hU, hV, hUv, hVz, hUV⟩ := t2_separation (C.ne d hd)
    have q4 := lp_eventually hc₁ hp g.per_A ((C.pair d hd).1.iterate hc₁ d.m) p2 (P := fun q => q.2 ∈ U)
      (continuous_snd.continuousAt.eventually (hU.mem_nhds hUv))
    have q4' := lp_eventually hc₁ (k := 0) hp (per0 (H.per _ hi₀)) (by simpa using H.lands hi₀) (H.rep _ hi₀) (P := fun q => q.2 ∈ V)
      (continuous_snd.continuousAt.eventually (hV.mem_nhds hVz))
    filter_upwards [q1, q2, q3, q4, q4', q5, q6] with c r1 r2 r3 r4 r4' r5 r6 hcM
    exact ⟨r1 hcM, r2 hcM, r3 hcM, fun e => disjoint_left.1 hUV (r4 hcM) (by
      rw [e]; exact r4' hcM), r5 hcM, r6 hcM⟩
  -- the region
  set R : ℝ := max (48 * (2 + ‖c₁‖)) 2 with hR
  have hK : ∀ c ∈ ball c₁ 1, ∀ x ∈ K c, x ∈ closedBall (0 : ℂ) R := by
    intro c hc x hx
    rw [mem_closedBall_zero_iff]
    refine (norm_le_of_green_le c (B := 0) ((green_function_eq_zero_iff_mem_K c x).2 hx).le).trans ?_
    have : ‖c‖ ≤ 1 + ‖c₁‖ := by
      have h := norm_add_le (c - c₁) c₁
      rw [sub_add_cancel] at h
      linarith [mem_ball_iff_norm.1 hc]
    exact max_le_max (by linarith) (by norm_num)
  have h2 : ∀ᶠ c in 𝓝 c₁, ∀ x ∈ closedBall (0 : ℂ) R \ O, c ∈ MandelbrotSet → x ∈ K c →
      ∃ d ∈ S, PtSide (psiU c) d.A d.B (lp c d.A) x := by
    refine ((isCompact_closedBall (0 : ℂ) R).diff hO).eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases hxK : x ∈ K c₁
    · have hx' : x ∉ cellRegion c₁ S := fun h => hx.2 (hSO h)
      rw [cellRegion, mem_regionK, not_and] at hx'
      have := hx' hxK
      push Not at this
      obtain ⟨d, hd, hs⟩ := this
      obtain ⟨p1, p2, p3⟩ := C.pair_data H hd
      filter_upwards [side_eventually hc₁ hp (C.good d hd).per_A (C.good d hd).per_B p1 p2 p3 hs] with q hq hqM _
      exact ⟨d, hd, hq hqM⟩
    · have hpos : 0 < green_function c₁ x := lt_of_le_of_ne (green_function_nonneg _ _) fun e =>
        hxK ((green_function_eq_zero_iff_mem_K c₁ x).1 e.symm)
      filter_upwards [continuous_green_joint.continuousAt.eventually (lt_mem_nhds hpos)] with q hq _ hqK
      exact absurd ((green_function_eq_zero_iff_mem_K q.1 q.2).2 hqK) hq.ne'
  filter_upwards [h1, h2, ball_mem_nhds c₁ one_pos] with c r1 r2 r3 hcM
  have lA : ∀ d ∈ S, Lands c d.A (lp c d.A) := fun d hd => exists_lands_of_per hcM hp (C.good d hd).per_A
  refine ⟨⟨C.nonempty, C.good, C.disj, fun d hd => ?_, fun d hd => ?_, fun d hd => ⟨lA d hd, ?_⟩, fun d hd => (r1 d hd hcM).2.2.2.1,
    fun d hd => ⟨(C.falls d hd).1, ?_, (r1 d hd hcM).2.2.2.2.2⟩⟩, fun x hx => ?_⟩
  · rw [← (r1 d hd hcM).1]; exact exists_lands_of_per hcM hp (per0 (C.good d hd).per_lo)
  · rw [← (r1 d hd hcM).2.1]; exact exists_lands_of_per hcM hp (per0 (C.good d hd).per_hi)
  · rw [(r1 d hd hcM).2.2.1]; exact exists_lands_of_per hcM hp (C.good d hd).per_B
  · show _ = lp c (η d.i)
    rw [← (r1 d hd hcM).2.2.2.2.1, ((lA d hd).iterate hcM d.m).lp_eq]
  · by_contra hxO
    have hx' := mem_regionK.1 hx
    obtain ⟨d, hd, hs⟩ := r2 x ⟨hK c r3 x hx'.1, hxO⟩ hcM hx'.1
    exact hx'.2 d hd hs

end Cell

end

end MLC.Quadratic

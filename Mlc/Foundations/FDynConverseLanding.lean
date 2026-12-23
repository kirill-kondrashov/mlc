import Mlc.Foundations.FWindHurwitz
import Mlc.Foundations.FWindBrouwer
import Mlc.Foundations.FDynMisiurewicz
import Mlc.Foundations.FDynExteriorLanding
import Mlc.Foundations.FDynSectorPullback

/-!
# The parameter ray `θ` lands at `c₁` if the dynamical ray `θ` of `f_{c₁}` does

Let `c₁ ∈ M`, let `2^k θ` be periodic of period `p` under doubling, and let the dynamical ray `θ` of `f_{c₁}` land at the critical
value `c₁`, with `f^k(c₁)` repelling of period `p` and `(f^k)'(c₁) ≠ 0`. Then the parameter ray `θ` lands at `c₁`
(`paraRay_lands_of_dynRay_lands`). `dynRay_lands_at_paraRay_landing` is the opposite direction.

* `exists_eq_of_perturbation`: if `g` is holomorphic on a closed disc, zero at the centre and not on the circle, and `ε` is
  continuous with `|ε| < |g|` on the circle, then `g = ε` somewhere in the disc. Only continuity of `ε` is used (winding numbers).
* Let `E_c` be the continued ray `2^k θ` of `f_c` near `z₁ = f^k(c₁)` (`extRayP`). For a fixed level it is continuous in `c`
  (`continuousOn_extRayP_param`), and `f_c^p(E_c(s)) - E_c(s) → 0` as `s ↓ 1`, uniformly in `c` (`PerExt.extRayP_step`).
* So `f_c^{k+p}(c) - f_c^k(c) = f_c^p(E_c(s)) - E_c(s)` has a solution `c` near `c₁`. Since `f_c^p` expands near `z₁`, there
  `f_c^k(c) = E_c(s)`; this is the ray `2^k θ`, because `G_c(c) > G_c(0)`; so `c` is on its own ray `θ`, and `c = R_θ(s^{1/2^k})`.

The theorem is classical (Douady–Hubbard; Milnor; Schleicher). The proof does not need that the rays or the periodic point are
holomorphic in `c`.
-/

open Complex Filter Topology Set Metric
open scoped Real
open MLC.Foundations.Wind

namespace MLC.Quadratic

noncomputable section

local notation "𝕀" => unitInterval

/-! ## A zero that survives a continuous perturbation -/

/-- **A Rouché theorem for a continuous perturbation.** -/
theorem exists_eq_of_perturbation {g ε : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R) (hg : AnalyticOnNhd ℂ g (closedBall a R))
    (hS : ∀ z ∈ sphere a R, g z ≠ 0) (ha : g a = 0) (hε : ContinuousOn ε (closedBall a R))
    (h : ∀ z ∈ sphere a R, ‖ε z‖ < ‖g z‖) : ∃ z ∈ closedBall a R, g z = ε z := by
  by_contra hno
  push Not at hno
  obtain ⟨e, he⟩ : ∃ e, e = circleLoop a R 1 := ⟨_, rfl⟩
  have hes : ∀ t, e t ∈ sphere a R := fun t => by
    rw [mem_sphere_iff_norm, he, norm_circleLoop_sub, abs_of_pos hR]
  have heb : ∀ t, e t ∈ closedBall a R := fun t => sphere_subset_closedBall (hes t)
  have hloop : e 0 = e 1 := by rw [he, circleLoop_zero, circleLoop_one]
  have hF : ContinuousOn (fun z => g z - ε z) (closedBall a R) := hg.continuousOn.sub hε
  have hmem : ∀ x : 𝕀 × 𝕀, a + (x.2 : ℂ) * (e x.1 - a) ∈ closedBall a R := fun x => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, mem_sphere_iff_norm.1 (hes x.1),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg x.2.2.1]
    nlinarith [x.2.2.2]
  let H : C(𝕀 × 𝕀, ℂ) := ⟨fun x => g (a + (x.2 : ℂ) * (e x.1 - a)) - ε (a + (x.2 : ℂ) * (e x.1 - a)),
    hF.comp_continuous (by fun_prop) hmem⟩
  let γ : C(𝕀, ℂ) := ⟨fun t => g (e t) - ε (e t), hF.comp_continuous e.continuous heb⟩
  let γ' : C(𝕀, ℂ) := ⟨fun t => g (e t), hg.continuousOn.comp_continuous e.continuous heb⟩
  have w₁ : windingNumber (ContinuousMap.const 𝕀 (g a - ε a)) 0 = windingNumber γ 0 :=
    windingNumber_eq_of_homotopy H (fun x => sub_ne_zero.2 (hno _ (hmem x))) (fun s => by simp [H, hloop])
      (fun t => by simp [H]) (fun t => by simp [H, γ])
  have w₂ : windingNumber γ 0 = windingNumber γ' 0 :=
    windingNumber_eq_of_leash γ γ' 0 (by simp [γ, hloop]) (by simp [γ', hloop]) fun t => by
      simpa [γ, γ'] using h _ (hes t)
  have w₃ := argument_principle_disc hR hg hS γ' (fun t => by simp [γ', he])
  rw [windingNumber_const] at w₁
  have hnt : meromorphicOrderAt g a ≠ ⊤ := by
    intro htop
    have h1 := meromorphicOrderAt_eq_top_iff.mp htop
    have haa := hg a (mem_closedBall_self hR.le)
    have h2 : ∀ᶠ z in 𝓝 a, g z = 0 := haa.frequently_zero_iff_eventually_zero.1 h1.frequently
    have h3 := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall a R).isPreconnected
      (mem_closedBall_self hR.le) h2
    exact hS _ (hes 0) (h3 (heb 0))
  have hpos := divisor_pos_of_eq_zero hg (mem_closedBall_self hR.le) ha hnt
  have hfin := (MeromorphicOn.divisor g (closedBall a R)).finiteSupport (isCompact_closedBall a R)
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (by simp)] at w₃
  have hle := Finset.single_le_sum (f := fun z => MeromorphicOn.divisor g (closedBall a R) z)
    (fun z _ => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg z)
    (show a ∈ hfin.toFinset by simpa using hpos.ne')
  linarith

/-! ## The continued ray as a function of the parameter -/

namespace PerExt

variable {c z0 : ℂ} {p : ℕ} {μ r s1 : ℝ} {g : ℂ → ℂ} {ϑ : ℝ}

/-- `μ^n |E(s^{2^p}) - E(s)| ≤ 2r` if `s^{2^{p(n+1)}} ≤ s₁`. -/
theorem extRayP_step (D : PerExt c p z0 μ r s1 g ϑ) (n : ℕ) : ∀ {s : ℝ}, 1 < s → s ^ (2 ^ (p * (n + 1))) ≤ s1 →
    μ ^ n * ‖extRayP c p s1 g ϑ (s ^ (2 ^ p)) - extRayP c p s1 g ϑ s‖ ≤ 2 * r := by
  have hle : ∀ {s : ℝ} {m : ℕ}, 1 < s → s ≤ s ^ (2 ^ m) := fun hs => le_self_pow₀ hs.le (by positivity)
  induction n with
  | zero =>
    intro s hs h1
    rw [zero_add, mul_one] at h1
    have a := D.extRayP_mem (one_lt_pow₀ hs (by positivity)) h1
    have b := D.extRayP_mem hs ((hle hs).trans h1)
    rw [pow_zero, one_mul]
    calc _ = ‖(extRayP c p s1 g ϑ (s ^ (2 ^ p)) - z0) - (extRayP c p s1 g ϑ s - z0)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  | succ n ih =>
    intro s hs h1
    have hs' : 1 < s ^ (2 ^ p) := one_lt_pow₀ hs (by positivity)
    have e : (s ^ (2 ^ p)) ^ (2 ^ (p * (n + 1))) = s ^ (2 ^ (p * (n + 1 + 1))) := by
      rw [← pow_mul, ← pow_add]; congr 2; ring
    have h2 : (s ^ (2 ^ p)) ^ (2 ^ p) ≤ s1 := by
      refine le_trans ?_ (e.trans_le h1)
      exact pow_le_pow_right₀ hs'.le (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right p (by omega)))
    have h3 : s ^ (2 ^ p) ≤ s1 := (hle hs').trans h2
    have key := D.exp _ _ (D.extRayP_mem hs' h3) (D.extRayP_mem hs ((hle hs).trans h3))
    rw [D.extRayP_fc hs' h2, D.extRayP_fc hs h3] at key
    have hμ : 0 < μ := by linarith [D.hμ]
    calc _ = μ ^ n * (μ * ‖extRayP c p s1 g ϑ (s ^ (2 ^ p)) - extRayP c p s1 g ϑ s‖) := by rw [pow_succ]; ring
      _ ≤ μ ^ n * ‖extRayP c p s1 g ϑ ((s ^ (2 ^ p)) ^ (2 ^ p)) - extRayP c p s1 g ϑ (s ^ (2 ^ p))‖ :=
        mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ 2 * r := ih hs' (e.trans_le h1)

end PerExt

/-- The inverse branches of a family are continuous along a continuous choice of points. -/
lemma continuousOn_branch_param {p : ℕ} {z0 : ℂ} {μ r s1 ϑ : ℝ} {g : ℂ → ℂ → ℂ} {B : Set ℂ}
    (D : ∀ c ∈ B, PerExt c p z0 μ r s1 (g c) ϑ) {Y : ℂ → ℂ} (hY : ContinuousOn Y B)
    (hYr : ∀ c ∈ B, ‖Y c - z0‖ ≤ r) : ContinuousOn (fun c => g c (Y c)) B := by
  intro c hc
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hμ : 0 < μ := by linarith [(D c hc).hμ]
  have hμε : 0 < μ * ε / 2 := by positivity
  obtain ⟨η, hη, H⟩ := iterate_uniform_near p c z0 r hμε
  obtain ⟨η', hη', H'⟩ := Metric.continuousWithinAt_iff.1 (hY c hc) _ hμε
  refine ⟨min η η', lt_min hη hη', fun c' hc' hd => ?_⟩
  obtain ⟨a1, a2⟩ := (D c hc).inv _ (hYr c hc)
  obtain ⟨b1, b2⟩ := (D c' hc').inv _ (hYr c' hc')
  have h1 := H c' (by rw [← dist_eq_norm]; exact hd.trans_le (min_le_left _ _)) _ b1
  have h2 := H' hc' (hd.trans_le (min_le_right _ _))
  have h3 := (D c hc).exp _ _ b1 a1
  rw [b2] at h1
  rw [a2] at h3
  rw [dist_eq_norm] at h2 ⊢
  have h4 : ‖(fc c)^[p] (g c' (Y c')) - Y c‖ ≤ ‖Y c' - (fc c)^[p] (g c' (Y c'))‖ + ‖Y c' - Y c‖ := by
    rw [norm_sub_rev (Y c')]
    calc _ = ‖((fc c)^[p] (g c' (Y c')) - Y c') + (Y c' - Y c)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  nlinarith

/-- **The continued ray at a fixed level is continuous in the parameter.** -/
theorem continuousOn_extRayP_param {p : ℕ} {z0 : ℂ} {μ r s1 ϑ : ℝ} {g : ℂ → ℂ → ℂ} {B : Set ℂ}
    (D : ∀ c ∈ B, PerExt c p z0 μ r s1 (g c) ϑ) {s : ℝ} (hs : 1 < s) (hs1 : s ≤ s1) :
    ContinuousOn (fun c => extRayP c p s1 (g c) ϑ s) B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · exact continuousOn_empty _
  obtain ⟨j, hj, hj1⟩ : ∃ j : ℕ, sStar p s1 < s ^ (2 ^ (p * j)) ∧ s ^ (2 ^ (p * j)) ≤ s1 := by
    classical
    have h := PerExt.exists_window hs p (D c₀ hc₀).hp s1
    refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
    by_cases h0 : Nat.find h = 0
    · rw [h0]; simpa using hs1
    · exact ((D c₀ hc₀).find_le hs h h0).le
  have hbase : ContinuousOn (fun c => dynRay c ϑ (s ^ (2 ^ (p * j)))) B := fun c hc => by
    have h := continuousAt_dynRay (c := c) (ξ := ϑ) ((D c hc).hcrit.trans hj)
    exact (ContinuousAt.comp (g := fun q : ℂ × ℝ × ℝ => dynRay q.1 q.2.1 q.2.2)
      (f := fun c : ℂ => (c, ϑ, s ^ (2 ^ (p * j)))) h (by fun_prop)).continuousWithinAt
  have hbr : ∀ c ∈ B, ‖dynRay c ϑ (s ^ (2 ^ (p * j))) - z0‖ ≤ r := fun c hc =>
    (D c hc).tail _ ((D c hc).hcrit.trans hj) hj1
  have hit : ∀ n : ℕ, ContinuousOn (fun c => (g c)^[n] (dynRay c ϑ (s ^ (2 ^ (p * j))))) B := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact continuousOn_branch_param D ih fun c hc => (D c hc).iterate_mem n (hbr c hc)
  exact (hit j).congr fun c hc => (D c hc).extRayP_window hs hj hj1

/-! ## The landing theorem -/

lemma analyticOnNhd_crit_diff (k p : ℕ) (S : Set ℂ) :
    AnalyticOnNhd ℂ (fun c : ℂ => (fc c)^[k + p] c - (fc c)^[k] c) S := by
  have e : (fun c : ℂ => (fc c)^[k + p] c - (fc c)^[k] c) = fun c => (critPoly (k + p) - critPoly k).eval c := by
    funext c; rw [Polynomial.eval_sub, eval_critPoly, eval_critPoly]
  rw [e]
  exact fun c _ => (Polynomial.differentiable _).analyticAt c

/-- **The converse landing theorem (Douady–Hubbard).** If the dynamical ray `θ` of `f_{c₁}`, `c₁ ∈ M`, lands at the critical
value `c₁`, `2^k θ` has period `p`, `f^k(c₁)` is repelling and `(f^k)'(c₁) ≠ 0`, then the parameter ray `θ` lands at `c₁`. -/
theorem paraRay_lands_of_dynRay_lands {c₁ : ℂ} (hc₁ : c₁ ∈ MandelbrotSet) {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m)
    (hland : Tendsto (fun s : ℝ => dynRay c₁ θ s) (𝓝[>] 1) (𝓝 c₁))
    (hrep : 1 < ‖deriv ((fc c₁)^[p]) ((fc c₁)^[k] c₁)‖) (hd : deriv ((fc c₁)^[k]) c₁ ≠ 0) :
    Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₁) := by
  set z₁ := (fc c₁)^[k] c₁ with hz₁
  set ϑ : ℝ := 2 ^ k * θ with hϑ
  -- the ray `2^k θ` lands at `z₁`
  have hz : Tendsto (fun s : ℝ => dynRay c₁ ϑ s) (𝓝[>] 1) (𝓝 z₁) := by
    have h1 : ∀ n : ℕ, Tendsto (extRay (psiU c₁) (2 ^ n * θ)) (𝓝[>] 0) (𝓝 ((fc c₁)^[n] c₁)) := by
      intro n
      induction n with
      | zero => simpa using tendsto_extRay_of_dynRay hland
      | succ n ih =>
        have := (isInvBottcher_psiU hc₁).tendsto_extRay_double ih
        rwa [← Function.iterate_succ_apply' (fc c₁), show 2 * (2 ^ n * θ) = 2 ^ (n + 1) * θ by ring] at this
    exact tendsto_dynRay_of_extRay (h1 k)
  have hfix : (fc c₁)^[p] z₁ = z₁ := iterate_fixed_of_landing hc₁ hm hz
  obtain ⟨μ, r, s1, ρ, δ, hδ, -, HP⟩ := perExt_uniform hc₁ hp hm hm hz hz hrep one_pos
  have D := fun c hc => (HP c hc).1
  have D₁ := D c₁ (by simpa using hδ)
  have hμ := D₁.hμ
  have hs1 := D₁.hs1
  obtain ⟨μ', hμ', ρ', hρ', δ', hδ', hinj⟩ := iterate_injective_near hd
  obtain ⟨δt, hδt, st, hst, htail⟩ := dynRay_tail_uniform_preperiodic hc₁ hp hm hz hrep hland hρ'
  set P : ℂ → ℂ := fun c => (fc c)^[k + p] c - (fc c)^[k] c with hP
  have hPa : P c₁ = 0 := by
    simp only [hP]; rw [add_comm k p, Function.iterate_add_apply]; exact sub_eq_zero.2 hfix
  -- `f_c^k(c)` is close to `z₁`
  have hu : ContinuousAt (fun c : ℂ => (fc c)^[k] c) c₁ := by
    have : (fun c : ℂ => (fc c)^[k] c) = fun c => (critPoly k).eval c := by funext c; rw [eval_critPoly]
    rw [this]; exact (Polynomial.continuous _).continuousAt
  obtain ⟨δu, hδu, Hu⟩ := Metric.continuousAt_iff.1 hu r D₁.hr
  -- the other zeros of `P`
  have hiso : ∀ᶠ c in 𝓝 c₁, c ≠ c₁ → P c ≠ 0 := by
    have hfin : ({c | P c = 0} \ {c₁}).Finite :=
      (finite_misiurewicz k hp).subset fun c hc => sub_eq_zero.1 hc.1
    filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with c hc hne h0
    exact hc ⟨h0, hne⟩
  obtain ⟨δi, hδi, Hi⟩ := Metric.eventually_nhds_iff.1 hiso
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R : ℝ := min (min (min δ δ') (min δt δu)) (min (min δi ε) ρ') / 2 with hRdef
  have hm0 : 0 < min (min (min δ δ') (min δt δu)) (min (min δi ε) ρ') := by positivity
  have hR : 0 < R := by positivity
  have hRlt : R < min (min (min δ δ') (min δt δu)) (min (min δi ε) ρ') := by linarith
  simp only [lt_min_iff] at hRlt
  obtain ⟨⟨⟨r1, r2⟩, r3, r4⟩, ⟨r5, r6⟩, r7⟩ := hRlt
  have hB : ∀ c ∈ closedBall c₁ R, ‖c - c₁‖ ≤ R := fun c hc => mem_closedBall_iff_norm.1 hc
  have hS : ∀ c ∈ sphere c₁ R, P c ≠ 0 := fun c hc => by
    refine Hi (by rw [mem_sphere.1 hc]; exact r5) ?_
    rintro rfl
    rw [mem_sphere, dist_self] at hc
    linarith
  have hPan : AnalyticOnNhd ℂ P (closedBall c₁ R) := analyticOnNhd_crit_diff k p _
  obtain ⟨η, hη, Hη⟩ := exists_pos_lower_bound (isCompact_sphere c₁ R) (NormedSpace.sphere_nonempty.2 hR.le)
    (hPan.continuousOn.mono sphere_subset_closedBall).norm fun c hc => norm_pos_iff.2 (hS c hc)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * r / η) hμ
  -- the levels
  have hlev : ∀ᶠ s in 𝓝[>] (1 : ℝ), (s ^ (2 ^ k)) ^ (2 ^ (p * (n + 1))) < s1 := by
    have : ContinuousAt (fun s : ℝ => (s ^ (2 ^ k)) ^ (2 ^ (p * (n + 1)))) 1 := by fun_prop
    exact nhdsWithin_le_nhds (this.eventually (Iio_mem_nhds (by simpa using hs1)))
  filter_upwards [self_mem_nhdsWithin, hlev, nhdsWithin_le_nhds (Iio_mem_nhds hst)] with s hs hs' hst'
  have hs : (1 : ℝ) < s := hs
  set t := s ^ (2 ^ k) with ht
  have ht1 : 1 < t := one_lt_pow₀ hs (by positivity)
  have htp1 : 1 < t ^ (2 ^ p) := one_lt_pow₀ ht1 (by positivity)
  have htp : t ^ (2 ^ p) ≤ s1 := le_trans (pow_le_pow_right₀ ht1.le
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right p (by omega)))) hs'.le
  have hts : t ≤ s1 := (le_self_pow₀ ht1.le (by positivity)).trans htp
  set E : ℂ → ℝ → ℂ := fun c => extRayP c p s1 (localInv p z₁ ρ c) ϑ with hE
  have hDB : ∀ c ∈ closedBall c₁ R, PerExt c p z₁ μ r s1 (localInv p z₁ ρ c) ϑ := fun c hc =>
    D c ((hB c hc).trans_lt r1)
  have hEc : ∀ {τ : ℝ}, 1 < τ → τ ≤ s1 → ContinuousOn (fun c => E c τ) (closedBall c₁ R) := fun h1 h2 =>
    continuousOn_extRayP_param (g := fun c => localInv p z₁ ρ c) hDB h1 h2
  obtain ⟨c, hcB, hc⟩ := exists_eq_of_perturbation (ε := fun c => E c (t ^ (2 ^ p)) - E c t) hR hPan hS hPa
    ((hEc htp1 htp).sub (hEc ht1 hts)) fun c hc => by
      refine lt_of_lt_of_le ?_ (Hη c hc)
      have h1 := (hDB c (sphere_subset_closedBall hc)).extRayP_step n ht1 hs'.le
      rw [div_lt_iff₀ hη] at hn
      by_contra hcon
      push Not at hcon
      have : μ ^ n * η ≤ μ ^ n * ‖E c (t ^ (2 ^ p)) - E c t‖ := mul_le_mul_of_nonneg_left hcon (by positivity)
      exact absurd (this.trans h1) (not_le.2 hn)
  have Dc := hDB c hcB
  have hcR := hB c hcB
  -- `f_c^k(c)` is the point of level `t` of the continued ray
  have huc : ‖(fc c)^[k] c - z₁‖ ≤ r := by
    have := Hu (by rw [dist_eq_norm]; exact hcR.trans_lt r4)
    rw [dist_eq_norm] at this; exact this.le
  have hEr := Dc.extRayP_mem ht1 hts
  have hcE : (fc c)^[k] c = E c t := by
    have h1 := Dc.exp _ _ huc hEr
    rw [Dc.extRayP_fc ht1 htp, ← Function.iterate_add_apply, add_comm p k] at h1
    have h2 : (fc c)^[k + p] c - E c (t ^ (2 ^ p)) = (fc c)^[k] c - E c t := by
      have hc : (fc c)^[k + p] c - (fc c)^[k] c = E c (t ^ (2 ^ p)) - E c t := hc
      linear_combination hc
    have h3 : ‖(fc c)^[k + p] c - extRayP c p s1 (localInv p z₁ ρ c) ϑ (t ^ (2 ^ p))‖ = ‖(fc c)^[k] c - E c t‖ :=
      congrArg norm h2
    rw [h3] at h1
    have h1 : μ * ‖(fc c)^[k] c - E c t‖ ≤ ‖(fc c)^[k] c - E c t‖ := h1
    have h4 : ‖(fc c)^[k] c - E c t‖ = 0 := le_antisymm (by nlinarith [norm_nonneg ((fc c)^[k] c - E c t)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  -- the level of `c`
  have hGc : green_function c c = Real.log s := by
    have h1 := green_iterate c k c
    rw [hcE, show green_function c (E c t) = Real.log t from Dc.green_extRayP ht1 hts, ht, Real.log_pow] at h1
    push_cast at h1
    exact (mul_left_cancel₀ (by positivity) h1).symm
  have hG0 : 2 * green_function c 0 = Real.log s := by
    have h1 := green_function_functional_eq c 0
    rw [← hGc, ← h1]; simp [fc]
  have hlog : 0 < Real.log s := Real.log_pos hs
  have hdom : Real.exp (green_function c 0) < s := by
    rw [← Real.lt_log_iff_exp_lt (by linarith)]; linarith
  have hcM : c ∉ MandelbrotSet := fun h => by
    have := (green_function_eq_zero_iff_mem_K c 0).mpr (zero_mem_K h)
    linarith
  -- `c` is on its own ray `θ`
  have hself : c = dynRay c θ s := by
    have h1 : (fc c)^[k] c = (fc c)^[k] (dynRay c θ s) := by
      rw [hcE, iterate_dynRay c k θ s hdom]
      exact Dc.extRayP_eq_dynRay (hdom.trans_le (le_self_pow₀ hs.le (by positivity))) hts
    exact iterate_local_inverse_unique hμ' (hinj c (hcR.trans_lt r2)) (hcR.trans r7.le)
      (htail c (hcR.trans_lt r3) s hdom hst'.le).le h1
  obtain ⟨ξ, τ, hτ, hξ⟩ := exists_paraRay_of_not_mem hcM
  have hξc : dynRay c ξ τ = c := by
    have := dynRay_paraRay (θ := ξ) hτ
    rwa [hξ] at this
  have hτd : Real.exp (green_function c 0) < τ := by
    have := exp_green_zero_paraRay_lt (θ := ξ) hτ
    rwa [hξ] at this
  obtain ⟨e1, e2⟩ := dynRay_eq hdom hτd (hself.symm.trans hξc.symm)
  have hfin : paraRay θ s = c := by rw [← hξ]; exact (paraRay_eq_iff' hs hτ).2 ⟨e1, e2⟩
  rw [hfin, dist_eq_norm]
  exact hcR.trans_lt r6

end

end MLC.Quadratic

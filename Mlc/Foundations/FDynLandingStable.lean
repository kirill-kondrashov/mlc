import Mlc.Foundations.FDynRayContinuity
import Mlc.Foundations.FDynLandingType
import Mlc.Foundations.FFormIterate
import Mlc.Foundations.FDynParaRay

/-!
# Stability of the landing of a periodic ray at a repelling point; preperiodic parameter rays

Let `c₀ ∈ M` and let the dynamical ray of the periodic angle `ϑ` (`2^p ϑ ≡ ϑ`) of `f_{c₀}` land at
`z₀` with `|(f_{c₀}^p)'(z₀)| > 1`. For `c` near `c₀` the rays of `f_c` then stay almost `f_c^p`-invariant
near the Julia set, uniformly in `c`:

* `iterate_sub_near`, `iterate_expansion`: `μ |x − y| ≤ |f_c^p x − f_c^p y|` on `B̄(z₀, ρ)` for `|c − c₀| < δ` (the mean value
  inequality for `f_c^p(w) − a w`, `a = (f_{c₀}^p)'(z₀)`, with the derivative `∏ 2 f_c^j(w)` continuous
  in `(c, w)`);
* `arc_contract`: if `F` expands by `μ` on a ball, `C` is connected, `F(C) ⊆ D`, any two points of `D`
  are within `Δ`, and `C` has a point near the centre, then `C` stays in the ball and any two of its
  points are within `Δ/μ` (an open–closed argument on the connected `C`; no inverse branch is needed);
* `arc_induction`: the pull-back arcs `γ([t_{i+1}, t_i])` of the ray `γ`, `t_{i+1}^{2^p} = t_i`, have
  diameters at most `2σ μ^{-i}`;
* `landing_stable`: `|γ_c(ϑ, s^{2^p}) − γ_c(ϑ, s)| < ε` for `c` near `c₀` and `s` near `1`; the base
  arc is controlled uniformly in `c` by the joint continuity `continuousOn_dynRay` of
  `FDynRayContinuity` on a compact arc;
* `iterate_eq_of_accum`: if `c₀` is an accumulation point of the parameter ray `R_θ` with
  `2^{k+p}θ ≡ 2^kθ`, and the ray of angle `2^kθ` of `f_{c₀}` lands at a repelling point, then
  `f_{c₀}^{k+p}(c₀) = f_{c₀}^k(c₀)`: along `c_n = R_θ(r_n)` the points `f^k(c_n)`, `f^{k+p}(c_n)` lie on
  the ray `γ_{c_n}(2^kθ)` at the radii `r_n^{2^k}`, `r_n^{2^{k+p}}`.

(Douady–Hubbard; Milnor, *Periodic orbits, external rays and the Mandelbrot set*, §§ on landing of
parameter rays.) The case of a parabolic landing point is not treated here.
-/

open Complex Filter Topology Set Metric
open scoped Real
open MLC.Foundations.Form

namespace MLC.Quadratic

noncomputable section

section Expansion

/-- The derivative of `f_c^p` at `w`, as a function of `(c, w)`. -/
def iterDeriv (p : ℕ) (q : ℂ × ℂ) : ℂ := ∏ j ∈ Finset.range p, 2 * (fc q.1)^[j] q.2

lemma continuous_iterDeriv (p : ℕ) : Continuous (iterDeriv p) := by
  unfold iterDeriv
  refine continuous_finsetProd _ fun j _ => ?_
  have h : Continuous (fun q : ℂ × ℂ => orbit q.1 q.2 j) := continuous_orbit_joint j
  have h2 : (fun q : ℂ × ℂ => 2 * (fc q.1)^[j] q.2) = fun q => 2 * orbit q.1 q.2 j := by
    funext q; rw [orbit_eq_iterate_fc_aux]
  rw [h2]
  exact continuous_const.mul h

/-- **`f_c^p` is close to the linear map with the slope `a = (f_{c₀}^p)'(z₀)`**, uniformly in `c` near `c₀`, on a ball about `z₀`. -/
theorem iterate_sub_near (c0 z0 : ℂ) (p : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℂ, ‖c - c0‖ < δ →
    ∀ x y : ℂ, ‖x - z0‖ ≤ ρ → ‖y - z0‖ ≤ ρ → ‖(fc c)^[p] x - (fc c)^[p] y - deriv ((fc c0)^[p]) z0 * (x - y)‖ ≤ ε * ‖x - y‖ := by
  set a : ℂ := deriv ((fc c0)^[p]) z0 with ha
  have haD : a = iterDeriv p (c0, z0) := by rw [ha, deriv_iterate_fc]; rfl
  have hev : ∀ᶠ q in 𝓝 (c0, z0), dist (iterDeriv p q) a < ε := by
    have := (continuous_iterDeriv p).continuousAt (x := (c0, z0))
    rw [haD]
    exact this.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨ε', hε', hP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε' / 2, by linarith, ε', hε', ?_⟩
  intro c hc x y hx hy
  have hbd : ∀ w ∈ closedBall z0 (ε' / 2), ‖iterDeriv p (c, w) - a‖ ≤ ε := by
    intro w hw
    have hw' : ‖w - z0‖ ≤ ε' / 2 := by simpa [dist_eq_norm] using hw
    have : dist (c, w) (c0, z0) < ε' := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa [dist_eq_norm] using hc) (by rw [dist_eq_norm]; linarith)
    exact (hP this).le |> fun h => by simpa [dist_eq_norm] using h
  have hG : ∀ w ∈ closedBall z0 (ε' / 2),
      HasDerivWithinAt (fun w => (fc c)^[p] w - a * w) (iterDeriv p (c, w) - a)
        (closedBall z0 (ε' / 2)) w := by
    intro w _
    have h1 := hasDerivAt_iterate_fc c w p
    have h2 : HasDerivAt (fun w : ℂ => a * w) a w := by simpa using (hasDerivAt_id w).const_mul a
    exact (h1.sub h2).hasDerivWithinAt
  have key := (convex_closedBall z0 (ε' / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hG
    hbd (mem_closedBall_iff_norm.2 hy) (mem_closedBall_iff_norm.2 hx)
  rwa [show (fc c)^[p] x - (fc c)^[p] y - a * (x - y) = ((fc c)^[p] x - a * x) - ((fc c)^[p] y - a * y) by ring]

/-- **Uniform expansion near a repelling point**: if `|(f_{c₀}^p)'(z₀)| > 1`, there are `μ > 1`,
`ρ > 0`, `δ > 0` with `μ |x − y| ≤ |f_c^p x − f_c^p y|` for `|c − c₀| < δ`, `x, y ∈ B̄(z₀, ρ)`. -/
theorem iterate_expansion {c0 z0 : ℂ} {p : ℕ} (h : 1 < ‖deriv ((fc c0)^[p]) z0‖) :
    ∃ μ : ℝ, 1 < μ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℂ, ‖c - c0‖ < δ →
      ∀ x y : ℂ, ‖x - z0‖ ≤ ρ → ‖y - z0‖ ≤ ρ → μ * ‖x - y‖ ≤ ‖(fc c)^[p] x - (fc c)^[p] y‖ := by
  set a : ℂ := deriv ((fc c0)^[p]) z0 with ha
  obtain ⟨ρ, hρ, δ, hδ, H⟩ := iterate_sub_near c0 z0 p (ε := (‖a‖ - 1) / 2) (by linarith)
  refine ⟨(‖a‖ + 1) / 2, by linarith, ρ, hρ, δ, hδ, fun c hc x y hx hy => ?_⟩
  have h1 := H c hc x y hx hy
  have h2 := norm_sub_norm_le (a * (x - y)) ((fc c)^[p] x - (fc c)^[p] y)
  rw [norm_mul, norm_sub_rev (a * (x - y))] at h2
  nlinarith [norm_nonneg (x - y)]

end Expansion

section ArcContraction

/-- **Contraction of a connected pull-back.** `F` expands by `μ > 1` on `B̄(z₀, ρ)`; `C` is connected
with `F(C) ⊆ D`, any two points of `D` are within `Δ`, and `C` contains a point `x₀` with
`|x₀ − z₀| + Δ/μ < ρ`. Then `C ⊆ B(z₀, ρ)` and any two points of `C` are within `Δ/μ`. -/
theorem arc_contract {F : ℂ → ℂ} {z0 : ℂ} {ρ μ Δ : ℝ} (hμ : 1 < μ)
    (hF : ∀ x y : ℂ, ‖x - z0‖ ≤ ρ → ‖y - z0‖ ≤ ρ → μ * ‖x - y‖ ≤ ‖F x - F y‖)
    {C D : Set ℂ} (hC : IsPreconnected C) (hCD : MapsTo F C D)
    (hΔ : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ Δ) {x0 : ℂ} (hx0 : x0 ∈ C)
    (hx0z : ‖x0 - z0‖ + Δ / μ < ρ) :
    (∀ x ∈ C, ‖x - z0‖ < ρ) ∧ ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ Δ / μ := by
  have hμ0 : 0 < μ := by linarith
  have hΔ0 : 0 ≤ Δ := by simpa using hΔ _ (hCD hx0) _ (hCD hx0)
  have hΔμ : 0 ≤ Δ / μ := div_nonneg hΔ0 hμ0.le
  have hx0b : ‖x0 - z0‖ < ρ := by linarith
  have hclose : ∀ x ∈ C, ‖x - z0‖ ≤ ρ → ‖x - x0‖ ≤ Δ / μ := by
    intro x hx hxρ
    rw [le_div_iff₀ hμ0, mul_comm]
    exact le_trans (hF x x0 hxρ hx0b.le) (hΔ _ (hCD hx) _ (hCD hx0))
  have hsub : C ⊆ ball z0 ρ := by
    refine hC.subset_of_closure_inter_subset isOpen_ball ⟨x0, hx0, ?_⟩ ?_
    · rw [mem_ball, dist_eq_norm]; exact hx0b
    · rintro x ⟨hxcl, hx⟩
      have hxρ : ‖x - z0‖ ≤ ρ := by
        have := closure_ball_subset_closedBall hxcl
        simpa [dist_eq_norm] using this
      have := hclose x hx hxρ
      rw [mem_ball, dist_eq_norm]
      calc ‖x - z0‖ = ‖(x - x0) + (x0 - z0)‖ := by ring_nf
        _ ≤ ‖x - x0‖ + ‖x0 - z0‖ := norm_add_le _ _
        _ < ρ := by linarith
  refine ⟨fun x hx => by simpa [dist_eq_norm] using hsub hx, fun x hx y hy => ?_⟩
  have hxρ : ‖x - z0‖ ≤ ρ := by simpa [dist_eq_norm] using (mem_ball.1 (hsub hx)).le
  have hyρ : ‖y - z0‖ ≤ ρ := by simpa [dist_eq_norm] using (mem_ball.1 (hsub hy)).le
  rw [le_div_iff₀ hμ0, mul_comm]
  exact le_trans (hF x y hxρ hyρ) (hΔ _ (hCD hx) _ (hCD hy))

end ArcContraction

section ArcInduction

lemma geom_sum_le_aux {μ : ℝ} (hμ : 1 < μ) (n : ℕ) :
    ∑ l ∈ Finset.range n, (1 / μ) ^ l ≤ μ / (μ - 1) := by
  have hr0 : 0 < 1 / μ := by positivity
  have hr1 : 1 / μ < 1 := by rw [div_lt_one (by linarith)]; exact hμ
  rw [geom_sum_eq (ne_of_lt hr1)]
  have hpow : 0 ≤ (1 / μ) ^ n := by positivity
  have : μ / (μ - 1) = 1 / (1 - 1 / μ) := by field_simp
  rw [this]
  have h2 : ((1 / μ) ^ n - 1) / (1 / μ - 1) = (1 - (1 / μ) ^ n) / (1 - 1 / μ) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [h2]
  have h3 : 0 < 1 - 1 / μ := by linarith
  gcongr
  linarith

/-- **Inductive contraction of the ray arcs.** `γ` is a curve with `F(γ s) = γ(s^q)` for `s ≥ s_n`;
`t_i` are the radii `t_{i+1}^q = t_i`; the base arc `γ([t₁, t₀])` lies in `B(z₀, σ)`,
`σ = ρ(μ-1)/(4μ)`, where `F` expands by `μ`. Then the arc `γ([max t_{i+1} s_n, t_i])` has diameter at
most `2σ μ^{-i}` for every `i ≤ j`, provided `s_n ≤ t_j`. -/
theorem arc_induction {F : ℂ → ℂ} {z0 : ℂ} {ρ μ σ : ℝ} (hμ : 1 < μ) (hρ : 0 < ρ)
    (hσ : σ = ρ * (μ - 1) / (4 * μ))
    (hF : ∀ x y : ℂ, ‖x - z0‖ ≤ ρ → ‖y - z0‖ ≤ ρ → μ * ‖x - y‖ ≤ ‖F x - F y‖)
    {q : ℕ} (hq : q ≠ 0) {t : ℕ → ℝ} (ht1 : ∀ i, 1 < t (i + 1)) (htq : ∀ i, t (i + 1) ^ q = t i)
    (htm : ∀ i, t (i + 1) ≤ t i) {γ : ℝ → ℂ} {sn : ℝ} (hsn : 1 ≤ sn)
    (hγc : ContinuousOn γ (Ici sn)) (hγF : ∀ s, sn ≤ s → F (γ s) = γ (s ^ q))
    (hbase : ∀ s ∈ Icc (t 1) (t 0), ‖γ s - z0‖ < σ) {j : ℕ} (hj : sn ≤ t j) :
    ∀ i ≤ j, ‖γ (t i) - z0‖ ≤ σ + 2 * σ * ∑ l ∈ Finset.range i, (1 / μ) ^ l ∧
      ∀ s ∈ Icc (max (t (i + 1)) sn) (t i), ∀ s' ∈ Icc (max (t (i + 1)) sn) (t i),
        ‖γ s - γ s'‖ ≤ 2 * σ * (1 / μ) ^ i := by
  have hμ0 : 0 < μ := by linarith
  have hσ0 : 0 < σ := by rw [hσ]; apply div_pos (mul_pos hρ (by linarith)) (by linarith)
  have hanti : Antitone t := antitone_nat_of_succ_le htm
  have hinv : 0 < 1 / μ := by positivity
  intro i
  induction i with
  | zero =>
    intro _
    have hsub : Icc (max (t 1) sn) (t 0) ⊆ Icc (t 1) (t 0) :=
      Icc_subset_Icc (le_max_left _ _) le_rfl
    refine ⟨?_, fun s hs s' hs' => ?_⟩
    · simpa using (hbase (t 0) ⟨htm 0, le_rfl⟩).le
    · have h1 := hbase s (hsub hs)
      have h2 := hbase s' (hsub hs')
      calc ‖γ s - γ s'‖ = ‖(γ s - z0) - (γ s' - z0)‖ := by ring_nf
        _ ≤ ‖γ s - z0‖ + ‖γ s' - z0‖ := norm_sub_le _ _
        _ ≤ 2 * σ * (1 / μ) ^ 0 := by simp; linarith
  | succ i ih =>
    intro hi
    obtain ⟨hz, hpair⟩ := ih (by omega)
    have hsn1 : sn ≤ t (i + 1) := le_trans hj (hanti hi)
    have hsni : sn ≤ t i := le_trans hsn1 (htm i)
    have hs1 : ∀ s ∈ Icc (max (t (i + 2)) sn) (t (i + 1)), 1 ≤ s := fun s hs =>
      le_trans hsn (le_trans (le_max_right _ _) hs.1)
    have hCpre : IsPreconnected (γ '' Icc (max (t (i + 2)) sn) (t (i + 1))) :=
      isPreconnected_Icc.image γ (hγc.mono fun s hs => le_trans (le_max_right _ _) hs.1)
    have hmaps : MapsTo F (γ '' Icc (max (t (i + 2)) sn) (t (i + 1)))
        (γ '' Icc (max (t (i + 1)) sn) (t i)) := by
      rintro _ ⟨s, hs, rfl⟩
      have hsn' : sn ≤ s := le_trans (le_max_right _ _) hs.1
      rw [hγF s hsn']
      refine ⟨s ^ q, ⟨max_le ?_ ?_, ?_⟩, rfl⟩
      · rw [← htq (i + 1)]
        exact pow_le_pow_left₀ (by linarith [ht1 (i + 1)]) (le_trans (le_max_left _ _) hs.1) q
      · exact le_trans hsn' (le_self_pow₀ (hs1 s hs) hq)
      · rw [← htq i]
        exact pow_le_pow_left₀ (by linarith [hs1 s hs]) hs.2 q
    have hΔ : ∀ x ∈ γ '' Icc (max (t (i + 1)) sn) (t i), ∀ y ∈ γ '' Icc (max (t (i + 1)) sn) (t i),
        ‖x - y‖ ≤ 2 * σ * (1 / μ) ^ i := by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
      exact hpair s hs s' hs'
    have hx0C : γ (t (i + 1)) ∈ γ '' Icc (max (t (i + 2)) sn) (t (i + 1)) :=
      ⟨t (i + 1), ⟨max_le (htm (i + 1)) hsn1, le_rfl⟩, rfl⟩
    have hx0E : t (i + 1) ∈ Icc (max (t (i + 1)) sn) (t i) :=
      ⟨max_le le_rfl hsn1, htm i⟩
    have hti : t i ∈ Icc (max (t (i + 1)) sn) (t i) := ⟨max_le (htm i) hsni, le_rfl⟩
    have hx0 : ‖γ (t (i + 1)) - z0‖ ≤ σ + 2 * σ * ∑ l ∈ Finset.range (i + 1), (1 / μ) ^ l := by
      have h1 := hpair _ hx0E _ hti
      calc ‖γ (t (i + 1)) - z0‖ = ‖(γ (t (i + 1)) - γ (t i)) + (γ (t i) - z0)‖ := by ring_nf
        _ ≤ ‖γ (t (i + 1)) - γ (t i)‖ + ‖γ (t i) - z0‖ := norm_add_le _ _
        _ ≤ _ := by rw [Finset.sum_range_succ]; nlinarith
    have hgeo := geom_sum_le_aux hμ (i + 2)
    have hfinal : ‖γ (t (i + 1)) - z0‖ + 2 * σ * (1 / μ) ^ i / μ < ρ := by
      have e : 2 * σ * (1 / μ) ^ i / μ = 2 * σ * (1 / μ) ^ (i + 1) := by
        rw [pow_succ]; field_simp
      rw [e]
      have hs2 : ∑ l ∈ Finset.range (i + 2), (1 / μ) ^ l =
          ∑ l ∈ Finset.range (i + 1), (1 / μ) ^ l + (1 / μ) ^ (i + 1) := Finset.sum_range_succ _ _
      have hbound : σ + 2 * σ * (μ / (μ - 1)) < ρ := by
        rw [hσ]
        have : ρ * (μ - 1) / (4 * μ) + 2 * (ρ * (μ - 1) / (4 * μ)) * (μ / (μ - 1)) =
            ρ * (3 * μ - 1) / (4 * μ) := by field_simp; ring
        rw [this, div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith [pow_pos hinv (i + 1)]
    have hC := arc_contract hμ hF hCpre hmaps hΔ hx0C hfinal
    refine ⟨hx0, ?_⟩
    rintro s hs s' hs'
    have := hC.2 (γ s) ⟨s, hs, rfl⟩ (γ s') ⟨s', hs', rfl⟩
    calc ‖γ s - γ s'‖ ≤ 2 * σ * (1 / μ) ^ i / μ := this
      _ = 2 * σ * (1 / μ) ^ (i + 1) := by rw [pow_succ]; field_simp

end ArcInduction

section RayIterates

lemma exp_green_lt_sq {c : ℂ} {s : ℝ} (hs : Real.exp (green_function c 0) < s) :
    Real.exp (green_function c 0) < s ^ 2 := by
  have h1 := one_le_exp_green_zero c
  have : 1 < s := lt_of_le_of_lt h1 hs
  nlinarith

lemma dynRay_angle (c : ℂ) (ξ s : ℝ) (m : ℤ) : dynRay c (ξ + m) s = dynRay c ξ s := by
  unfold dynRay
  congr 1
  unfold paraRayPt
  have h : Complex.exp (((2 * Real.pi * (ξ + m) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
    have e : (((2 * Real.pi * (ξ + m) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h]

/-- **Iterating the functional equation of the rays.** -/
theorem iterate_dynRay (c : ℂ) (j : ℕ) : ∀ (ξ s : ℝ), Real.exp (green_function c 0) < s →
    (fc c)^[j] (dynRay c ξ s) = dynRay c (2 ^ j * ξ) (s ^ (2 ^ j)) := by
  induction j with
  | zero => intro ξ s _; simp
  | succ j ih =>
    intro ξ s hs
    rw [Function.iterate_succ_apply, fc_dynRay hs, ih _ _ (exp_green_lt_sq hs)]
    congr 1
    · ring
    · rw [← pow_mul, pow_succ]; ring_nf

/-- A ray of a periodic angle is `f_c^p`-invariant: `f_c^p(γ_c(ϑ, s)) = γ_c(ϑ, s^{2^p})`. -/
theorem iterate_dynRay_periodic (c : ℂ) {ϑ : ℝ} {p : ℕ} {m : ℤ} (hm : (2 : ℝ) ^ p * ϑ = ϑ + m)
    {s : ℝ} (hs : Real.exp (green_function c 0) < s) :
    (fc c)^[p] (dynRay c ϑ s) = dynRay c ϑ (s ^ (2 ^ p)) := by
  rw [iterate_dynRay c p ϑ s hs, hm, dynRay_angle]

end RayIterates

section Radii

/-- The radii `T^{(1/2)^{p i}}`: `t_{i+1}^{2^p} = t_i`, decreasing to `1`. -/
def radii (T : ℝ) (p : ℕ) (i : ℕ) : ℝ := T ^ ((1 / 2 : ℝ) ^ (p * i))

variable {T : ℝ} {p : ℕ}

lemma radii_zero : radii T p 0 = T := by simp [radii]

lemma one_lt_radii (hT : 1 < T) (i : ℕ) : 1 < radii T p i :=
  Real.one_lt_rpow hT (by positivity)

lemma radii_pow (hT : 1 < T) (i : ℕ) : radii T p (i + 1) ^ (2 ^ p) = radii T p i := by
  unfold radii
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  congr 1
  rw [Nat.mul_succ, pow_add]
  push_cast
  have : ((1 : ℝ) / 2) ^ p * 2 ^ p = 1 := by rw [← mul_pow]; norm_num
  calc ((1 : ℝ) / 2) ^ (p * i) * (1 / 2) ^ p * 2 ^ p
      = (1 / 2) ^ (p * i) * ((1 / 2) ^ p * 2 ^ p) := by ring
    _ = (1 / 2) ^ (p * i) := by rw [this, mul_one]

lemma radii_succ_le (hT : 1 < T) (i : ℕ) : radii T p (i + 1) ≤ radii T p i := by
  unfold radii
  refine Real.rpow_le_rpow_of_exponent_le hT.le ?_
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left p (Nat.le_succ i))

lemma tendsto_radii (hT : 1 < T) (hp : 1 ≤ p) : Tendsto (radii T p) atTop (𝓝 1) := by
  have h1 : Tendsto (fun i : ℕ => ((1 : ℝ) / 2) ^ (p * i)) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    exact this.comp (tendsto_id.const_mul_atTop' (by omega))
  have h2 : Tendsto (fun x : ℝ => T ^ x) (𝓝 0) (𝓝 (T ^ (0 : ℝ))) :=
    ((Real.continuous_const_rpow (by linarith : T ≠ 0)).tendsto 0)
  rw [Real.rpow_zero] at h2
  exact h2.comp h1

lemma exists_radius_index (hT : 1 < T) (hp : 1 ≤ p) {J : ℕ} {s : ℝ} (hs1 : 1 < s)
    (hs : s < radii T p J) : ∃ j, J ≤ j ∧ radii T p (j + 1) < s ∧ s ≤ radii T p j := by
  have hex : ∃ m : ℕ, radii T p (J + m + 1) < s := by
    have := (tendsto_radii hT hp).eventually (Iio_mem_nhds hs1)
    obtain ⟨N, hN⟩ := eventually_atTop.1 this
    exact ⟨N, hN _ (by omega)⟩
  classical
  refine ⟨J + Nat.find hex, by omega, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; exact hs.le
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have this := not_lt.1 this
    have e : J + (Nat.find hex - 1) + 1 = J + Nat.find hex := by omega
    rwa [e] at this

end Radii

section Stability

lemma isOpen_domRay : IsOpen {p : ℂ × ℝ × ℝ | Real.exp (green_function p.1 0) < p.2.2} := by
  have h1 : Continuous (fun p : ℂ × ℝ × ℝ => Real.exp (green_function p.1 0)) :=
    Real.continuous_exp.comp (continuous_green_zero.comp continuous_fst)
  exact isOpen_lt h1 (continuous_snd.comp continuous_snd)

lemma continuousAt_dynRay {c : ℂ} {ξ s : ℝ} (h : Real.exp (green_function c 0) < s) :
    ContinuousAt (fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2) (c, ξ, s) :=
  continuousOn_dynRay.continuousAt (isOpen_domRay.mem_nhds h)

/-- **Stability of landing at a repelling point.** Let `c₀ ∈ M`, let the ray of the periodic angle
`ϑ` (`2^p ϑ ≡ ϑ`) of `f_{c₀}` land at `z₀`, and `|(f_{c₀}^p)'(z₀)| > 1`. Then for `c` near `c₀` the
ray of angle `ϑ` of `f_c` is, near the Julia set, almost `f_c^p`-invariant pointwise: the points of
the ray at radii `s` and `s^{2^p}` are within `ε`, uniformly in `c` near `c₀` and `s` near `1`. -/
theorem landing_stable {c0 z0 : ℂ} (hc0 : c0 ∈ MandelbrotSet) {ϑ : ℝ} {p : ℕ} (hp : 1 ≤ p)
    {m : ℤ} (hm : (2 : ℝ) ^ p * ϑ = ϑ + m)
    (hland : Tendsto (fun s : ℝ => dynRay c0 ϑ s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ η > 0, ∀ c : ℂ, ‖c - c0‖ < δ → ∀ s : ℝ, Real.exp (green_function c 0) < s →
      s < 1 + η → ‖dynRay c ϑ (s ^ (2 ^ p)) - dynRay c ϑ s‖ < ε := by
  obtain ⟨μ, hμ, ρ, hρ, δ0, hδ0, hexp⟩ := iterate_expansion (c0 := c0) (z0 := z0) (p := p) hrep
  set σ : ℝ := ρ * (μ - 1) / (4 * μ) with hσ
  have hμ0 : 0 < μ := by linarith
  have hσ0 : 0 < σ := by rw [hσ]; exact div_pos (mul_pos hρ (by linarith)) (by linarith)
  have G0 : green_function c0 0 = 0 := (green_function_eq_zero_iff_mem_K c0 0).mpr (zero_mem_K hc0)
  have hexp0 : Real.exp (green_function c0 0) = 1 := by rw [G0, Real.exp_zero]
  -- the landing gives a base arc near `z₀`
  have hnear : ∀ᶠ s in 𝓝[>] (1 : ℝ), dist (dynRay c0 ϑ s) z0 < σ :=
    hland.eventually (Metric.ball_mem_nhds _ hσ0)
  obtain ⟨s1, hs1, hs1sub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hnear
  have hT : 1 < s1 := hs1
  set t : ℕ → ℝ := radii s1 p with ht
  have ht1 : ∀ i, 1 < t (i + 1) := fun i => one_lt_radii hT (i + 1)
  have htq : ∀ i, t (i + 1) ^ (2 ^ p) = t i := fun i => radii_pow hT i
  have htm : ∀ i, t (i + 1) ≤ t i := fun i => radii_succ_le hT i
  have ht0 : t 0 = s1 := radii_zero
  -- uniform control of the base arc for `c` near `c₀`
  have hbaseev : ∀ᶠ c in 𝓝 c0, ∀ s ∈ Icc (t 1) (t 0),
      Real.exp (green_function c 0) < s ∧ ‖dynRay c ϑ s - z0‖ < σ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun s hs => ?_)
    have hs1' : 1 < s := lt_of_lt_of_le (ht1 0) hs.1
    have hsd : Real.exp (green_function c0 0) < s := by rw [hexp0]; exact hs1'
    have hlt : dist (dynRay c0 ϑ s) z0 < σ := hs1sub ⟨hs1', by rw [← ht0]; exact hs.2⟩
    have hA : ∀ᶠ q : ℂ × ℝ in 𝓝 (c0, s), Real.exp (green_function q.1 0) < q.2 := by
      have : IsOpen {q : ℂ × ℝ | Real.exp (green_function q.1 0) < q.2} :=
        isOpen_lt (Real.continuous_exp.comp (continuous_green_zero.comp continuous_fst)) continuous_snd
      exact this.mem_nhds hsd
    have hB : ∀ᶠ q : ℂ × ℝ in 𝓝 (c0, s), ‖dynRay q.1 ϑ q.2 - z0‖ < σ := by
      have hc : ContinuousAt (fun q : ℂ × ℝ => dynRay q.1 ϑ q.2) (c0, s) := by
        have h := continuousAt_dynRay (ξ := ϑ) hsd
        exact ContinuousAt.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2)
          (f := fun q : ℂ × ℝ => (q.1, ϑ, q.2)) h
          (continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd))
      have := ContinuousAt.norm (f := fun q : ℂ × ℝ => dynRay q.1 ϑ q.2 - z0)
        (ContinuousAt.sub (g := fun _ : ℂ × ℝ => z0) hc continuousAt_const)
      exact this.eventually (Iio_mem_nhds (by simpa [dist_eq_norm] using hlt))
    filter_upwards [hA, hB] with q h1 h2 using ⟨h1, h2⟩
  obtain ⟨δ1, hδ1, hδ1P⟩ := Metric.eventually_nhds_iff.1 hbaseev
  -- how many steps are needed
  have hgeom : Tendsto (fun n : ℕ => (1 / μ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [div_lt_one hμ0]; exact hμ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hgeom.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / (4 * σ) by positivity)))
  refine ⟨min δ0 δ1, lt_min hδ0 hδ1, t (N + 1) - 1, by linarith [ht1 N], ?_⟩
  intro c hc s hsd hs
  have hcδ0 : ‖c - c0‖ < δ0 := lt_of_lt_of_le hc (min_le_left _ _)
  have hcδ1 : dist c c0 < δ1 := by rw [dist_eq_norm]; exact lt_of_lt_of_le hc (min_le_right _ _)
  have hs1' : 1 < s := lt_of_le_of_lt (one_le_exp_green_zero c) hsd
  have hsJ : s < t (N + 1) := by linarith
  obtain ⟨j, hJj, hj1, hj⟩ := exists_radius_index (T := s1) (p := p) hT hp (J := N + 1) hs1' hsJ
  have hbase := hδ1P hcδ1
  have hγc : ContinuousOn (fun r : ℝ => dynRay c ϑ r) (Ici s) := by
    have hcont : Continuous (fun r : ℝ => (c, ϑ, r)) := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hmap : MapsTo (fun r : ℝ => (c, ϑ, r)) (Ici s)
        {p : ℂ × ℝ × ℝ | Real.exp (green_function p.1 0) < p.2.2} := by
      intro r hr
      exact lt_of_lt_of_le hsd hr
    have h0 := ContinuousOn.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2)
      (f := fun r : ℝ => (c, ϑ, r)) continuousOn_dynRay hcont.continuousOn hmap
    exact h0
  have hγF : ∀ r : ℝ, s ≤ r → (fc c)^[p] (dynRay c ϑ r) = dynRay c ϑ (r ^ (2 ^ p)) := fun r hr =>
    iterate_dynRay_periodic c hm (lt_of_lt_of_le hsd hr)
  have hF : ∀ x y : ℂ, ‖x - z0‖ ≤ ρ → ‖y - z0‖ ≤ ρ → μ * ‖x - y‖ ≤ ‖(fc c)^[p] x - (fc c)^[p] y‖ :=
    fun x y hx hy => hexp c hcδ0 x y hx hy
  have key := arc_induction (F := (fc c)^[p]) (z0 := z0) hμ hρ hσ hF (q := 2 ^ p) (by positivity)
    (t := t) ht1 htq htm (γ := fun r => dynRay c ϑ r) (sn := s) hs1'.le hγc hγF
    (fun r hr => (hbase r hr).2) (j := j) hj
  -- the pair of points
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hjt : t (j' + 1) ≤ t j' := htm j'
  have k1 := (key (j' + 1) le_rfl).2
  have k0 := (key j' (by omega)).2
  have hsq : s ≤ s ^ (2 ^ p) := le_self_pow₀ hs1'.le (by positivity)
  have e1 : s ∈ Icc (max (t (j' + 1 + 1)) s) (t (j' + 1)) := ⟨max_le hj1.le le_rfl, hj⟩
  have e2 : t (j' + 1) ∈ Icc (max (t (j' + 1 + 1)) s) (t (j' + 1)) := ⟨max_le (htm (j' + 1)) hj, le_rfl⟩
  have e3 : s ^ (2 ^ p) ∈ Icc (max (t (j' + 1)) s) (t j') := by
    refine ⟨max_le ?_ hsq, ?_⟩
    · rw [← htq (j' + 1)]; exact pow_le_pow_left₀ (by linarith [ht1 (j' + 1)]) hj1.le _
    · rw [← htq j']; exact pow_le_pow_left₀ (by linarith) hj _
  have e4 : t (j' + 1) ∈ Icc (max (t (j' + 1)) s) (t j') := ⟨max_le le_rfl hj, htm j'⟩
  have d1 := k1 s e1 (t (j' + 1)) e2
  have d0 := k0 _ e3 _ e4
  have hpow : (1 / μ) ^ (j' + 1) ≤ (1 / μ) ^ j' :=
    pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hμ0]; exact hμ.le) (Nat.le_succ j')
  have hNj : (1 / μ) ^ j' < ε / (4 * σ) := hN j' (by omega)
  have hlt : 4 * σ * (1 / μ) ^ j' < ε := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * σ)).1 hNj
    linarith
  calc ‖dynRay c ϑ (s ^ (2 ^ p)) - dynRay c ϑ s‖
      = ‖(dynRay c ϑ (s ^ (2 ^ p)) - dynRay c ϑ (t (j' + 1))) +
          (dynRay c ϑ (t (j' + 1)) - dynRay c ϑ s)‖ := by ring_nf
    _ ≤ ‖dynRay c ϑ (s ^ (2 ^ p)) - dynRay c ϑ (t (j' + 1))‖ +
          ‖dynRay c ϑ (t (j' + 1)) - dynRay c ϑ s‖ := norm_add_le _ _
    _ ≤ 2 * σ * (1 / μ) ^ j' + 2 * σ * (1 / μ) ^ (j' + 1) := by
        refine add_le_add d0 ?_
        rw [norm_sub_rev]; exact d1
    _ < ε := by nlinarith

end Stability

section Accumulation

lemma exp_green_zero_paraRay_lt {θ r : ℝ} (hr : 1 < r) :
    Real.exp (green_function (paraRay θ r) 0) < r := by
  have h1 := greenM_paraRay (θ := θ) hr
  have h2 := greenM_eq_two_mul (paraRay θ r)
  have hlog : 0 < Real.log r := Real.log_pos hr
  have : green_function (paraRay θ r) 0 < Real.log r := by linarith
  calc Real.exp (green_function (paraRay θ r) 0) < Real.exp (Real.log r) := Real.exp_lt_exp.2 this
    _ = r := Real.exp_log (by linarith)

lemma exists_rayAccum_point {θ : ℝ} {c0 : ℂ} (hc0 : c0 ∈ rayAccum θ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 1 < r ∧ r < 1 + 1 / ((n : ℝ) + 1) ∧ ‖paraRay θ r - c0‖ < δ := by
  have h : c0 ∈ rayTail θ n := mem_iInter.1 hc0 n
  obtain ⟨b, ⟨r, hr, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 h δ hδ
  exact ⟨r, hr.1, hr.2, by rw [dist_comm, dist_eq_norm] at hb; exact hb⟩

/-- **Landing of a preperiodic parameter ray, at a repelling point.** Let `2^{k+p} θ ≡ 2^k θ`, let
`c₀` be an accumulation point of the parameter ray `R_θ` at `r ↓ 1`, and suppose the ray of angle
`2^k θ` of `f_{c₀}` lands at a point `z₀` with `|(f_{c₀}^p)'(z₀)| > 1`. Then `c₀` is a
Misiurewicz parameter: `f_{c₀}^{k+p}(c₀) = f_{c₀}^k(c₀)`. -/
theorem iterate_eq_of_accum {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ (k + p) * θ = 2 ^ k * θ + m) {c0 z0 : ℂ} (hc0 : c0 ∈ rayAccum θ)
    (hland : Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ) s) (𝓝[>] 1) (𝓝 z0))
    (hrep : 1 < ‖deriv ((fc c0)^[p]) z0‖) : (fc c0)^[k + p] c0 = (fc c0)^[k] c0 := by
  have hcM : c0 ∈ MandelbrotSet := rayAccum_subset_mandelbrot θ hc0
  have hm' : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m := by rw [← hm]; ring
  set g : ℂ → ℂ := fun c => (fc c)^[k + p] c - (fc c)^[k] c with hg
  have hgc : Continuous g := by
    have h1 : Continuous (fun c : ℂ => orbit c c (k + p)) := continuous_orbit_diag _
    have h2 : Continuous (fun c : ℂ => orbit c c k) := continuous_orbit_diag _
    have e : g = fun c => orbit c c (k + p) - orbit c c k := by
      funext c; simp only [hg, orbit_eq_iterate_fc_aux]
    rw [e]; exact h1.sub h2
  by_contra hne
  have hg0 : g c0 ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  set ε : ℝ := ‖g c0‖ / 3 with hε
  have hεpos : 0 < ε := by rw [hε]; have := norm_pos_iff.2 hg0; linarith
  obtain ⟨δ, hδ, η, hη, hst⟩ := landing_stable hcM hp hm' hland hrep hεpos
  obtain ⟨δ', hδ', hδ'P⟩ := Metric.continuous_iff.1 hgc c0 ε hεpos
  -- a parameter on the ray close to `c₀`, with `r^{2^k} < 1 + η`
  have hpow : ∀ᶠ r in 𝓝 (1 : ℝ), r ^ (2 ^ k) < 1 + η := by
    have : ContinuousAt (fun r : ℝ => r ^ (2 ^ k)) 1 := (continuous_pow _).continuousAt
    exact this.eventually (Iio_mem_nhds (by simpa using hη))
  obtain ⟨ζ, hζ, hζP⟩ := Metric.eventually_nhds_iff.1 hpow
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hζ
  obtain ⟨r, hr1, hrn, hrc⟩ := exists_rayAccum_point hc0 n (lt_min hδ hδ')
  set c := paraRay θ r with hcdef
  have hrζ : dist r 1 < ζ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have hrs : r ^ (2 ^ k) < 1 + η := hζP hrζ
  have hdom : Real.exp (green_function c 0) < r := exp_green_zero_paraRay_lt hr1
  have hrk : r ≤ r ^ (2 ^ k) := le_self_pow₀ hr1.le (by positivity)
  have hdom' : Real.exp (green_function c 0) < r ^ (2 ^ k) := lt_of_lt_of_le hdom hrk
  -- f^k(c) and f^{k+p}(c) lie on the ray of angle 2^k θ
  have hfk : (fc c)^[k] c = dynRay c (2 ^ k * θ) (r ^ (2 ^ k)) := by
    have := iterate_dynRay c k θ r hdom
    rwa [dynRay_paraRay hr1] at this
  have hfkp : (fc c)^[k + p] c = dynRay c (2 ^ k * θ) ((r ^ (2 ^ k)) ^ (2 ^ p)) := by
    rw [add_comm k p, Function.iterate_add_apply, hfk]
    exact iterate_dynRay_periodic c hm' hdom'
  have hsmall : ‖g c‖ < ε := by
    have := hst c (lt_of_lt_of_le hrc (min_le_left _ _)) _ hdom' hrs
    simp only [hg]
    rw [hfkp, hfk]
    exact this
  have hclose : dist (g c) (g c0) < ε :=
    hδ'P c (by rw [dist_eq_norm]; exact lt_of_lt_of_le hrc (min_le_right _ _))
  have : ‖g c0‖ ≤ ‖g c‖ + ‖g c - g c0‖ := by
    calc ‖g c0‖ = ‖g c - (g c - g c0)‖ := by ring_nf
      _ ≤ ‖g c‖ + ‖g c - g c0‖ := norm_sub_le _ _
  rw [dist_eq_norm] at hclose
  linarith

end Accumulation

end

end MLC.Quadratic

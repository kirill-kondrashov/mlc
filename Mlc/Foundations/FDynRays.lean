import Mlc.Foundations.FDynBottcherGlobal
import Mlc.Foundations.FRiemMontel

/-!
# External rays of `z² + c` and the landing of the rational ones (`c ∈ M`)

Let `ψ = Φ⁻¹ : {|w| > 1} → ℂ ∖ K_c` be the inverse of the Böttcher coordinate
(`bottcher_global_theorem`). The *external ray* of angle `θ` is
`s ↦ ψ (exp (2πiθ + s))`, `s > 0`; its potential is `s` (`G (ψ w) = log |w|`), and
`f (ray θ s) = ray (2θ) (2s)`.

This file proves that **every external ray of rational angle lands** (Douady–Hubbard), for
`c ∈ M`, without the hyperbolic metric:

1. *Oscillation lemma.* For a compact `E ⊂ (0, ∞)` and `α ∈ ℝ`, the oscillation of
   `v ↦ ψ (exp (iα + v/N))` over `E` tends to `0` as `N → ∞`. The family `u ↦ ψ (exp (iα + u/N))`
   on `{Re u > 0}` is locally uniformly bounded (`G = Re u / N`), so by Montel's theorem every
   limit function is holomorphic with values in `K_c ∩ closure (ℂ ∖ K_c) = ∂K_c`, a set with no
   interior; by the open mapping theorem it is constant.
2. *Cluster values are fixed points.* For a periodic angle (`2^p θ ≡ θ`) the ray satisfies
   `f^p (ray s) = ray (2^p s)`, and `‖ray (2^p s) − ray s‖ → 0` by (1), so every cluster value of
   the ray at `s → 0⁺` is a fixed point of `f^p`.
3. *Landing.* The zeros of a non-trivial entire function are isolated; a continuous bounded path
   whose cluster values are all among the zeros converges (a crossing argument on a small sphere).
   Preperiodic angles are handled by pulling back along `f^k`.
-/

open Complex Filter Topology Metric Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-! ## The inverse Böttcher coordinate -/

/-- `ψ` is an inverse Böttcher coordinate for `z² + c`: a holomorphic map of the exterior of the
unit disc into `ℂ ∖ K_c`, with `G (ψ w) = log |w|` and `ψ (w²) = f (ψ w)`. -/
structure IsInvBottcher (c : ℂ) (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ {w : ℂ | 1 < ‖w‖}
  not_mem : ∀ w : ℂ, 1 < ‖w‖ → ψ w ∉ K c
  green : ∀ w : ℂ, 1 < ‖w‖ → green_function c (ψ w) = Real.log ‖w‖
  sq : ∀ w : ℂ, 1 < ‖w‖ → ψ (w ^ 2) = fc c (ψ w)
  inj : Set.InjOn ψ {w : ℂ | 1 < ‖w‖}
  asymp : ∀ ε : ℝ, 0 < ε → ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → ‖ψ w / w - 1‖ < ε
  surj : ∀ z : ℂ, z ∉ K c → ∃ w : ℂ, 1 < ‖w‖ ∧ ψ w = z

/-- For `c ∈ M` the inverse of the Böttcher coordinate of `bottcher_global_theorem` is an inverse
Böttcher coordinate in the above sense. -/
theorem exists_isInvBottcher {c : ℂ} (hc : c ∈ MandelbrotSet) : ∃ ψ, IsInvBottcher c ψ := by
  obtain ⟨Φ, -, -, -, hfun, hlog, hasymp, -, ψ, hψd, hψ, hψΦ⟩ := bottcher_global_theorem hc
  have hgreen : ∀ w : ℂ, 1 < ‖w‖ → green_function c (ψ w) = Real.log ‖w‖ := fun w hw => by
    have h1 := hlog (ψ w) (hψ w hw).1
    rw [(hψ w hw).2] at h1
    exact h1.symm
  refine ⟨ψ, hψd, fun w hw => (hψ w hw).1, hgreen, fun w hw => ?_, ?_, ?_, ?_⟩
  · have hz : ψ w ∈ (K c)ᶜ := (hψ w hw).1
    have hfz : fc c (ψ w) ∈ (K c)ᶜ := fun h => hz (fc_mem_K_iff.1 h)
    have h2 : Φ (fc c (ψ w)) = w ^ 2 := by rw [hfun _ hz, (hψ w hw).2]
    calc ψ (w ^ 2) = ψ (Φ (fc c (ψ w))) := by rw [h2]
      _ = fc c (ψ w) := hψΦ _ hfz
  · intro w₁ h₁ w₂ h₂ h
    rw [← (hψ w₁ h₁).2, ← (hψ w₂ h₂).2, h]
  · intro ε hε
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (R c)).exists_bound_of_continuousOn
      (continuous_green_function c).continuousOn
    have hRc : R c ≥ 2 := R_ge_two c
    refine ⟨max (Real.exp C + 1) (3 * ‖c‖ / (R c * ε) + 1), fun w hw => ?_⟩
    have hw1 : Real.exp C + 1 < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hw
    have hw2 : 3 * ‖c‖ / (R c * ε) + 1 < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
    have hCnn : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by simp; linarith))
    have hw0 : 1 < ‖w‖ := by
      have := Real.exp_pos C; have := Real.add_one_le_exp C; linarith
    have hzR : R c < ‖ψ w‖ := by
      by_contra hle
      push_neg at hle
      have hG := hC (ψ w) (by simpa using hle)
      rw [Real.norm_eq_abs, abs_of_nonneg (green_function_nonneg c _), hgreen w hw0] at hG
      have : Real.exp C < ‖w‖ := by linarith
      have := (Real.lt_log_iff_exp_lt (by linarith)).2 this
      linarith
    have hΦ := hasymp (ψ w) hzR
    rw [(hψ w hw0).2] at hΦ
    have hwne : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have : ψ w / w - 1 = (ψ w - w) / w := by field_simp
    rw [this, norm_div, norm_sub_rev]
    have hnw : 0 < ‖w‖ := by linarith
    rw [div_lt_iff₀ hnw]
    calc ‖w - ψ w‖ ≤ 3 * ‖c‖ / ‖ψ w‖ := hΦ
      _ ≤ 3 * ‖c‖ / R c := by
        apply div_le_div_of_nonneg_left (by positivity) (by linarith) hzR.le
      _ < ε * ‖w‖ := by
        have h3 : 3 * ‖c‖ / (R c * ε) < ‖w‖ := by linarith
        rw [div_lt_iff₀ (by positivity)] at h3
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
  · intro z hz
    refine ⟨Φ z, ?_, hψΦ z hz⟩
    have hpos : 0 < green_function c z := (green_function_pos_iff_not_mem_K c z).2 hz
    rw [← hlog z hz] at hpos
    by_contra hle
    exact absurd hpos (not_lt.2 (Real.log_nonpos (norm_nonneg _) (not_lt.1 hle)))

variable {c : ℂ} {ψ : ℂ → ℂ}

lemma IsInvBottcher.sq_iterate (h : IsInvBottcher c ψ) {w : ℂ} (hw : 1 < ‖w‖) (n : ℕ) :
    ψ (w ^ (2 ^ n)) = (fc c)^[n] (ψ w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 < ‖w ^ (2 ^ n)‖ := by
      rw [norm_pow]; exact one_lt_pow₀ hw (by positivity)
    rw [pow_succ, pow_mul, h.sq _ h1, ih, Function.iterate_succ_apply']

/-! ## External rays -/

/-- The external ray of angle `θ` (a real number mod `1`), at potential `s`:
`ψ (exp (2πiθ + s))`. -/
def extRay (ψ : ℂ → ℂ) (θ : ℝ) (s : ℝ) : ℂ :=
  ψ (Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ)))

lemma norm_exp_ray (α s : ℝ) : ‖Complex.exp ((α : ℂ) * I + (s : ℂ))‖ = Real.exp s := by
  rw [Complex.norm_exp]; simp

lemma one_lt_norm_exp_ray {α s : ℝ} (hs : 0 < s) : 1 < ‖Complex.exp ((α : ℂ) * I + (s : ℂ))‖ := by
  rw [norm_exp_ray]; exact Real.one_lt_exp_iff.2 hs

/-- The Green function along the ray is the potential. -/
lemma IsInvBottcher.green_extRay (h : IsInvBottcher c ψ) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    green_function c (extRay ψ θ s) = s := by
  unfold extRay
  rw [h.green _ (one_lt_norm_exp_ray hs), norm_exp_ray, Real.log_exp]

lemma IsInvBottcher.extRay_not_mem (h : IsInvBottcher c ψ) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    extRay ψ θ s ∉ K c := h.not_mem _ (one_lt_norm_exp_ray hs)

/-- The functional equation of the rays: `f^k (ray θ s) = ray (2^k θ) (2^k s)`, if
`2^k θ ≡ θ'` modulo `1`. -/
lemma IsInvBottcher.iterate_extRay (h : IsInvBottcher c ψ) (θ : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ)
    (θ' : ℝ) (m : ℤ) (hθ' : θ' = 2 ^ k * θ + m) :
    (fc c)^[k] (extRay ψ θ s) = extRay ψ θ' (2 ^ k * s) := by
  unfold extRay
  rw [← h.sq_iterate (one_lt_norm_exp_ray hs) k, ← Complex.exp_nat_mul]
  congr 1
  have : Complex.exp (((2 * π * θ' : ℝ) : ℂ) * I + ((2 ^ k * s : ℝ) : ℂ)) =
      Complex.exp (((2 ^ k : ℕ) : ℂ) * (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ))) := by
    have h2 : (((2 * π * θ' : ℝ) : ℂ) * I + ((2 ^ k * s : ℝ) : ℂ)) =
        ((2 ^ k : ℕ) : ℂ) * (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ)) + (m : ℂ) * (2 * π * I) := by
      rw [hθ']; push_cast; ring
    rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [this]

/-! ## Oscillation of the rays near the Julia set -/

section Oscillation

lemma isOpen_rightHalf : IsOpen {u : ℂ | 0 < u.re} :=
  isOpen_lt continuous_const Complex.continuous_re

lemma isPreconnected_rightHalf : IsPreconnected {u : ℂ | 0 < u.re} :=
  (convex_halfSpace_re_gt 0).isPreconnected

lemma norm_exp_fam (α N : ℝ) (u : ℂ) :
    ‖Complex.exp ((α : ℂ) * I + u / (N : ℂ))‖ = Real.exp (u.re / N) := by
  rw [Complex.norm_exp]; simp [Complex.div_ofReal_re]

lemma one_lt_norm_exp_fam {α N : ℝ} {u : ℂ} (hN : 0 < N) (hu : 0 < u.re) :
    1 < ‖Complex.exp ((α : ℂ) * I + u / (N : ℂ))‖ := by
  rw [norm_exp_fam]; exact Real.one_lt_exp_iff.2 (div_pos hu hN)

/-- **Oscillation lemma.** Rescaling a compact set of potentials towards `0` makes the oscillation
of the ray tend to `0`: for a compact `E ⊆ (0,∞)` and every `ε > 0` there is `N₀` such that for
`N ≥ N₀` the points `ψ (exp (iα + v/N))`, `v ∈ E`, lie within `ε` of one another. -/
theorem IsInvBottcher.oscillation_small (h : IsInvBottcher c ψ) (α : ℝ) {E : Set ℝ}
    (hE : IsCompact E) (hpos : ∀ v ∈ E, 0 < v) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ v ∈ E, ∀ v' ∈ E,
      ‖ψ (Complex.exp ((α : ℂ) * I + ((v / N : ℝ) : ℂ))) -
        ψ (Complex.exp ((α : ℂ) * I + ((v' / N : ℝ) : ℂ)))‖ ≤ ε := by
  by_contra hcon
  push_neg at hcon
  choose N hN v hv v' hv' hlt using hcon
  set Ns : ℕ → ℝ := fun j => N ((j : ℝ) + 1) with hNs
  have hNs1 : ∀ j : ℕ, (j : ℝ) + 1 ≤ Ns j := fun j => hN _
  have hNsge : ∀ j : ℕ, 1 ≤ Ns j := fun j => by
    have := hNs1 j; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hNspos : ∀ j : ℕ, 0 < Ns j := fun j => lt_of_lt_of_le one_pos (hNsge j)
  set f : ℕ → ℂ → ℂ := fun j u => ψ (Complex.exp ((α : ℂ) * I + u / (Ns j : ℂ))) with hf
  set U : Set ℂ := {u : ℂ | 0 < u.re} with hU
  have hUo : IsOpen U := isOpen_rightHalf
  have hmaps : ∀ j, MapsTo (fun u : ℂ => Complex.exp ((α : ℂ) * I + u / (Ns j : ℂ))) U
      {w : ℂ | 1 < ‖w‖} := fun j u hu => one_lt_norm_exp_fam (hNspos j) hu
  have hfd : ∀ j, DifferentiableOn ℂ (f j) U := fun j =>
    h.diff.comp (by fun_prop : Differentiable ℂ fun u : ℂ =>
      Complex.exp ((α : ℂ) * I + u / (Ns j : ℂ))).differentiableOn (hmaps j)
  have hgreen : ∀ j, ∀ u ∈ U, green_function c (f j u) = u.re / Ns j := fun j u hu => by
    simp only [hf]
    rw [h.green _ (hmaps j hu), norm_exp_fam, Real.log_exp]
  have hnot : ∀ j, ∀ u ∈ U, f j u ∉ K c := fun j u hu => h.not_mem _ (hmaps j hu)
  have hbd : MLC.Foundations.Riem.LocallyUniformlyBoundedOn f U := by
    intro C hCU hCc
    obtain ⟨M, hM⟩ := hCc.exists_bound_of_continuousOn (f := fun u : ℂ => u) continuousOn_id
    refine ⟨max (48 * (1 + ‖c‖)) (Real.exp M + 1), fun j u hu => norm_le_of_green_le c ?_⟩
    rw [hgreen j u (hCU hu)]
    calc u.re / Ns j ≤ u.re := div_le_self (hCU hu).le (hNsge j)
      _ ≤ ‖u‖ := Complex.re_le_norm u
      _ ≤ M := hM u hu
  obtain ⟨g, φ, hφ, hlim, hgd⟩ := MLC.Foundations.Riem.montel hUo hfd hbd
  have hNtend : Tendsto (fun j => Ns (φ j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (by
      have h1 : (j : ℝ) ≤ φ j := by exact_mod_cast hφ.id_le j
      have := hNs1 (φ j); linarith)) tendsto_natCast_atTop_atTop
  have gK : ∀ u ∈ U, g u ∈ K c := by
    intro u hu
    have h1 : Tendsto (fun j => green_function c (f (φ j) u)) atTop
        (𝓝 (green_function c (g u))) :=
      ((continuous_green_function c).tendsto _).comp (hlim.tendsto_at hu)
    have h2 : Tendsto (fun j => green_function c (f (φ j) u)) atTop (𝓝 0) := by
      have : Tendsto (fun j => u.re / Ns (φ j)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hNtend
      exact this.congr fun j => (hgreen (φ j) u hu).symm
    exact (green_function_eq_zero_iff_mem_K c (g u)).1 (tendsto_nhds_unique h1 h2)
  have gcl : ∀ u ∈ U, g u ∈ closure (K c)ᶜ := fun u hu =>
    mem_closure_of_tendsto (hlim.tendsto_at hu) (Eventually.of_forall fun j => hnot (φ j) u hu)
  have hconst : ∃ w, ∀ u ∈ U, g u = w := by
    rcases (hgd.analyticOnNhd hUo).is_constant_or_isOpen isPreconnected_rightHalf with hc' | hopen
    · exact hc'
    · exfalso
      have hopen' := hopen U (subset_refl _) hUo
      have h1 : (1 : ℂ) ∈ U := by simp [hU]
      obtain ⟨y, ⟨u, hu, rfl⟩, hyK⟩ := mem_closure_iff_nhds.1 (gcl 1 h1) (g '' U)
        (hopen'.mem_nhds ⟨1, h1, rfl⟩)
      exact hyK (gK u hu)
  obtain ⟨w, hw⟩ := hconst
  have hE' : IsCompact (Complex.ofReal '' E) := hE.image Complex.continuous_ofReal
  have hE'U : Complex.ofReal '' E ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; simpa [hU] using hpos x hx
  have hunif := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).1 hlim) _ hE'U hE'
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (hunif (ε / 2) (by positivity))
  have key := hJ J le_rfl
  have hv1 := key (v ((φ J : ℝ) + 1)) ⟨_, hv _, rfl⟩
  have hv2 := key (v' ((φ J : ℝ) + 1)) ⟨_, hv' _, rfl⟩
  rw [hw _ (hE'U ⟨_, hv _, rfl⟩), dist_comm] at hv1
  rw [hw _ (hE'U ⟨_, hv' _, rfl⟩), dist_comm] at hv2
  have := hlt ((φ J : ℝ) + 1)
  simp only [hf, hNs] at hv1 hv2
  push_cast at this
  have h3 := dist_triangle_right
    (ψ (Complex.exp ((α : ℂ) * I + (v ((φ J : ℝ) + 1) : ℂ) / (N ((φ J : ℝ) + 1) : ℂ))))
    (ψ (Complex.exp ((α : ℂ) * I + (v' ((φ J : ℝ) + 1) : ℂ) / (N ((φ J : ℝ) + 1) : ℂ)))) w
  simp only [dist_eq_norm] at h3 hv1 hv2
  linarith

/-- **Oscillation along a ray.** Over a window `[s, d s]` of potentials the ray moves by at most
`ε`, provided `s` is small. -/
theorem IsInvBottcher.extRay_oscillation (h : IsInvBottcher c ψ) (θ : ℝ) {d : ℝ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ s' : ℝ, s ≤ s' → s' ≤ d * s →
      ‖extRay ψ θ s' - extRay ψ θ s‖ ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := h.oscillation_small (2 * π * θ) (E := Icc 1 d) isCompact_Icc
    (fun v hv => lt_of_lt_of_le one_pos hv.1) hε
  refine ⟨1 / max N₀ 1, by positivity, fun s hs hss s' hs' hs'd => ?_⟩
  have hN1 : max N₀ 1 ≤ 1 / s := by
    rw [le_div_iff₀ hs]
    have := (le_div_iff₀ (lt_of_lt_of_le one_pos (le_max_right N₀ 1))).1
      (show s ≤ 1 / max N₀ 1 from hss)
    linarith
  have hv' : s' / s ∈ Icc 1 d := ⟨(one_le_div hs).2 hs', (div_le_iff₀ hs).2 (by linarith)⟩
  have := hN₀ (1 / s) ((le_max_left N₀ 1).trans hN1) 1 ⟨le_rfl, hd⟩ (s' / s) hv'
  have e1 : (1 : ℝ) / (1 / s) = s := by field_simp
  have e2 : s' / s / (1 / s) = s' := by field_simp
  rw [e1, e2] at this
  unfold extRay
  rwa [norm_sub_rev] at this

end Oscillation

/-! ## Landing through the isolated zeros of an entire function -/

section Landing

/-- The zeros of a non-trivial entire function are isolated. -/
lemma exists_isolating_radius {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (hQ0 : ∃ w, Q w ≠ 0)
    (z : ℂ) : ∃ r : ℝ, 0 < r ∧ ∀ z' : ℂ, ‖z' - z‖ < r → Q z' = 0 → z' = z := by
  rcases (hQ.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exfalso
    obtain ⟨w, hw⟩ := hQ0
    have han : AnalyticOnNhd ℂ Q univ := fun x _ => hQ.analyticAt x
    exact hw (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z) h0 (mem_univ w))
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hne
    refine ⟨r, hr, fun z' hz' hQz' => ?_⟩
    by_contra hne'
    exact hball ⟨by simpa [dist_eq_norm] using hz', hne'⟩ hQz'

/-- **Landing criterion.** Let `γ : (0,∞) → ℂ` be continuous and bounded near `0`, and let `Q` be
a non-trivial entire function vanishing at every cluster value of `γ` as `s → 0⁺`. Then `γ`
converges as `s → 0⁺`. (A cluster value `z ≠ lim` would give a sequence on a small sphere around
`z`, by the intermediate value theorem; its cluster value is another zero of `Q` next to `z`.) -/
theorem exists_tendsto_of_cluster_zeros {γ : ℝ → ℂ} {Q : ℂ → ℂ}
    (hγc : ContinuousOn γ (Ioi 0)) (hγb : ∃ B : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → ‖γ s‖ ≤ B)
    (hQ : Differentiable ℂ Q) (hQ0 : ∃ w, Q w ≠ 0)
    (hcl : ∀ (z : ℂ) (t : ℕ → ℝ), (∀ j, 0 < t j) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun j => γ (t j)) atTop (𝓝 z) → Q z = 0) :
    ∃ z, Tendsto γ (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨B, hB⟩ := hγb
  set s₀ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hs₀
  have hs₀pos : ∀ j, 0 < s₀ j := fun j => by simp only [hs₀]; positivity
  have hs₀le : ∀ j, s₀ j ≤ 1 := fun j => by
    simp only [hs₀]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hs₀tend : Tendsto s₀ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq
    (x := fun j => γ (s₀ j)) (fun j => by simpa using hB _ (hs₀pos j) (hs₀le j))
  have hφt : Tendsto (s₀ ∘ φ) atTop (𝓝 0) := hs₀tend.comp hφ.tendsto_atTop
  have hQz : Q z = 0 := hcl z (s₀ ∘ φ) (fun j => hs₀pos _) hφt hz
  refine ⟨z, ?_⟩
  obtain ⟨r, hr, hiso⟩ := exists_isolating_radius hQ hQ0 z
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := min ε (r / 2) with hε'def
  have hε' : 0 < ε' := lt_min hε (by positivity)
  suffices H : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖γ s - z‖ < ε' from
    H.mono fun s hs => by rw [dist_eq_norm]; exact lt_of_lt_of_le hs (min_le_left _ _)
  by_contra hH
  have hfreq : ∃ᶠ s in 𝓝[>] (0 : ℝ), ε' ≤ ‖γ s - z‖ := by
    exact (Filter.not_eventually.1 hH).mono fun s hs => not_lt.1 hs
  have hcross : ∀ δ : ℝ, 0 < δ → ∃ s : ℝ, 0 < s ∧ s < δ ∧ ‖γ s - z‖ = ε' := by
    intro δ hδ
    have h1 : ∀ᶠ j in atTop, ‖γ (s₀ (φ j)) - z‖ < ε' / 2 ∧ s₀ (φ j) < δ := by
      refine ((tendsto_iff_norm_sub_tendsto_zero.1 hz).eventually (gt_mem_nhds (by positivity :
        (0 : ℝ) < ε' / 2))).and ?_
      exact hφt.eventually (gt_mem_nhds hδ)
    obtain ⟨j, hj1, hj2⟩ := h1.exists
    set s₁ := s₀ (φ j) with hs₁
    have hs₁pos : 0 < s₁ := hs₀pos _
    have hIoo : Ioo 0 s₁ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs₁pos
    obtain ⟨s₂, hs₂, hs₂mem⟩ := (hfreq.and_eventually (Filter.mem_of_superset hIoo
      fun x hx => hx : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo 0 s₁)).exists
    have hcont : ContinuousOn (fun s => ‖γ s - z‖) (Icc s₂ s₁) :=
      ((hγc.mono fun x (hx : x ∈ Icc s₂ s₁) => lt_of_lt_of_le hs₂mem.1 hx.1).sub continuousOn_const).norm
    obtain ⟨s, hs, hsval⟩ := intermediate_value_Icc' hs₂mem.2.le hcont
      ⟨by linarith, hs₂⟩
    exact ⟨s, lt_of_lt_of_le hs₂mem.1 hs.1, lt_of_le_of_lt hs.2 hj2, hsval⟩
  choose t ht0 htδ hteq using fun j : ℕ => hcross (s₀ j) (hs₀pos j)
  have httend : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs₀tend
      (fun j => (ht0 j).le) (fun j => (htδ j).le)
  obtain ⟨z', -, φ', hφ', hz'⟩ := (isCompact_closedBall z ε').tendsto_subseq
    (x := fun j => γ (t j)) (fun j => by
      rw [mem_closedBall, dist_eq_norm, hteq j])
  have hn : ‖z' - z‖ = ε' := by
    have h1 : Tendsto (fun j => ‖γ (t (φ' j)) - z‖) atTop (𝓝 ‖z' - z‖) :=
      (hz'.sub_const z).norm
    have h2 : Tendsto (fun j => ‖γ (t (φ' j)) - z‖) atTop (𝓝 ε') := by
      simp only [hteq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hQz' : Q z' = 0 := hcl z' (t ∘ φ') (fun j => ht0 _) (httend.comp hφ'.tendsto_atTop) hz'
  have hlt : ‖z' - z‖ < r := by
    rw [hn]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have := hiso z' hlt hQz'
  rw [this, sub_self, norm_zero] at hn
  exact hε'.ne hn

/-! ## Iterates of `f_c` -/

lemma differentiable_fc (c : ℂ) : Differentiable ℂ (fc c) := by
  unfold fc; fun_prop

lemma differentiable_iterate_fc (c : ℂ) (n : ℕ) : Differentiable ℂ ((fc c)^[n]) :=
  (differentiable_fc c).iterate n

lemma continuous_iterate_fc (c : ℂ) (n : ℕ) : Continuous ((fc c)^[n]) :=
  (differentiable_iterate_fc c n).continuous

lemma norm_lt_norm_fc {z : ℂ} (hz : R c < ‖z‖) : ‖z‖ < ‖fc c z‖ := by
  have h1 := norm_fc_ge_norm_sq_sub_norm_c c z
  have h2 : R c ≥ 1 + ‖c‖ := R_ge_one_plus_c c
  nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg c]

lemma norm_lt_norm_iterate {z : ℂ} (hz : R c < ‖z‖) {n : ℕ} (hn : 1 ≤ n) :
    ‖z‖ < ‖(fc c)^[n] z‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have h1 := norm_lt_norm_fc hz
  have h2 := norm_orbit_ge_of_norm_ge_R c (fc c z) k (lt_trans hz h1)
  exact lt_of_lt_of_le h1 h2

lemma exists_norm_iterate_gt (c : ℂ) (k : ℕ) (B : ℝ) : ∃ z : ℂ, B < ‖(fc c)^[k] z‖ := by
  have hR : R c ≥ 2 := R_ge_two c
  have hpos : 0 < max (R c) B + 1 := by
    have := le_max_left (R c) B; linarith
  have hz : R c < ‖(((max (R c) B + 1 : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have := le_max_left (R c) B; linarith
  refine ⟨_, lt_of_lt_of_le ?_ (norm_orbit_ge_of_norm_ge_R c _ k hz)⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have := le_max_right (R c) B; linarith

/-! ## Landing of periodic rays -/

lemma IsInvBottcher.extRay_continuousOn (h : IsInvBottcher c ψ) (θ : ℝ) :
    ContinuousOn (extRay ψ θ) (Ioi 0) :=
  h.diff.continuousOn.comp
    (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ))).continuousOn
    (fun s hs => one_lt_norm_exp_ray hs)

lemma IsInvBottcher.extRay_bound (h : IsInvBottcher c ψ) (θ : ℝ) :
    ∃ B : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → ‖extRay ψ θ s‖ ≤ B :=
  ⟨max (48 * (1 + ‖c‖)) (Real.exp 1 + 1), fun s hs hs1 =>
    norm_le_of_green_le c (by rw [h.green_extRay θ hs]; exact hs1)⟩

lemma tendsto_inv_succ_nhdsWithin :
    Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun j => show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity⟩

lemma tendsto_two_pow_mul_nhdsWithin (k : ℕ) :
    Tendsto (fun s : ℝ => (2 : ℝ) ^ k * s) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => (2 : ℝ) ^ k * s) (𝓝 0) (𝓝 ((2 : ℝ) ^ k * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : (0 : ℝ) < s := hs
    show (0 : ℝ) < 2 ^ k * s
    positivity

/-- A cluster value of a periodic ray is a fixed point of the corresponding iterate. -/
lemma IsInvBottcher.cluster_fixed (h : IsInvBottcher c ψ) {θ : ℝ} {p : ℕ} {m : ℤ}
    (hm : (2 : ℝ) ^ p * θ = θ + m) {z : ℂ} {t : ℕ → ℝ} (ht0 : ∀ j, 0 < t j)
    (htt : Tendsto t atTop (𝓝 0)) (hz : Tendsto (fun j => extRay ψ θ (t j)) atTop (𝓝 z)) :
    (fc c)^[p] z = z := by
  have hd : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hd2 : Tendsto (fun j => extRay ψ θ (2 ^ p * t j)) atTop (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s₀, hs₀, hosc⟩ := h.extRay_oscillation θ hd (half_pos hε)
    filter_upwards [htt.eventually (gt_mem_nhds hs₀), Metric.tendsto_nhds.1 hz (ε / 2)
      (half_pos hε)] with j hj1 hj2
    have h1 := hosc (t j) (ht0 j) hj1.le (2 ^ p * t j)
      (by nlinarith [ht0 j]) le_rfl
    rw [dist_eq_norm] at hj2 ⊢
    calc ‖extRay ψ θ (2 ^ p * t j) - z‖
        ≤ ‖extRay ψ θ (2 ^ p * t j) - extRay ψ θ (t j)‖ + ‖extRay ψ θ (t j) - z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith
  have hg : Tendsto (fun j => (fc c)^[p] (extRay ψ θ (t j))) atTop (𝓝 ((fc c)^[p] z)) :=
    ((continuous_iterate_fc c p).tendsto z).comp hz
  have heq : ∀ j, (fc c)^[p] (extRay ψ θ (t j)) = extRay ψ θ (2 ^ p * t j) := fun j =>
    h.iterate_extRay θ (ht0 j) p θ (-m) (by push_cast; linarith)
  simp only [heq] at hg
  exact tendsto_nhds_unique hg hd2

/-- **Periodic rays land.** If `2^p θ ≡ θ (mod 1)`, `p ≥ 1`, the ray of angle `θ` lands, and the
landing point is a fixed point of `f_c^p`. -/
theorem IsInvBottcher.extRay_lands_periodic (h : IsInvBottcher c ψ) (θ : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {m : ℤ} (hm : (2 : ℝ) ^ p * θ = θ + m) :
    ∃ z, Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z) ∧ (fc c)^[p] z = z := by
  have hQ : Differentiable ℂ (fun z => (fc c)^[p] z - z) :=
    (differentiable_iterate_fc c p).sub differentiable_id
  have hQ0 : ∃ w, (fc c)^[p] w - w ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_norm_iterate_gt c p 0
    refine ⟨((R c + 1 : ℝ) : ℂ), ?_⟩
    have hR : R c ≥ 2 := R_ge_two c
    have hz : R c < ‖((R c + 1 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    have := norm_lt_norm_iterate hz hp
    intro h0
    rw [sub_eq_zero] at h0
    rw [h0] at this
    exact lt_irrefl _ this
  obtain ⟨z, hz⟩ := exists_tendsto_of_cluster_zeros (h.extRay_continuousOn θ)
    (h.extRay_bound θ) hQ hQ0 (fun z t ht0 htt hzt => by
      have := h.cluster_fixed hm ht0 htt hzt
      exact sub_eq_zero.2 this)
  refine ⟨z, hz, h.cluster_fixed hm (t := fun j : ℕ => 1 / ((j : ℝ) + 1))
    (fun j => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    (hz.comp tendsto_inv_succ_nhdsWithin)⟩

/-- If a ray lands at `z`, the ray of angle `2^k θ` (mod `1`) lands at `f^k z`, where the second
ray is parametrised by the doubled potential. -/
lemma IsInvBottcher.tendsto_iterate_extRay (h : IsInvBottcher c ψ) {θ θ' : ℝ} (k : ℕ) (m : ℤ)
    (hθ' : θ' = 2 ^ k * θ + m) {z : ℂ} (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun s => extRay ψ θ' (2 ^ k * s)) (𝓝[>] 0) (𝓝 ((fc c)^[k] z)) := by
  have := ((continuous_iterate_fc c k).tendsto z).comp hz
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h.iterate_extRay θ (show (0 : ℝ) < s from hs) k θ' m hθ'

/-- **Preperiodic rays land.** If `2^(k+p) θ ≡ 2^k θ (mod 1)`, the ray of angle `θ` lands at a
point `z` with `f^k z` the landing point of the periodic ray of angle `2^k θ`. -/
theorem IsInvBottcher.extRay_lands_preperiodic (h : IsInvBottcher c ψ) (θ : ℝ) (k : ℕ) {p : ℕ}
    (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ (k + p) * θ = 2 ^ k * θ + m) :
    ∃ z w, Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (extRay ψ (2 ^ k * θ)) (𝓝[>] 0) (𝓝 w) ∧ (fc c)^[k] z = w ∧ (fc c)^[p] w = w := by
  have hm' : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m := by rw [← hm]; ring
  obtain ⟨w, hw, hwfix⟩ := h.extRay_lands_periodic (2 ^ k * θ) hp hm'
  have hQ : Differentiable ℂ (fun z => (fc c)^[k] z - w) :=
    (differentiable_iterate_fc c k).sub_const w
  have hQ0 : ∃ v, (fc c)^[k] v - w ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_norm_iterate_gt c k ‖w‖
    exact ⟨v, fun h0 => by rw [sub_eq_zero] at h0; rw [h0] at hv; exact lt_irrefl _ hv⟩
  have hcl : ∀ (z : ℂ) (t : ℕ → ℝ), (∀ j, 0 < t j) → Tendsto t atTop (𝓝 0) →
      Tendsto (fun j => extRay ψ θ (t j)) atTop (𝓝 z) → (fc c)^[k] z = w := by
    intro z t ht0 htt hzt
    have h1 : Tendsto (fun j => (fc c)^[k] (extRay ψ θ (t j))) atTop (𝓝 ((fc c)^[k] z)) :=
      ((continuous_iterate_fc c k).tendsto z).comp hzt
    have h2 : Tendsto (fun j => extRay ψ (2 ^ k * θ) (2 ^ k * t j)) atTop (𝓝 w) :=
      (hw.comp (tendsto_two_pow_mul_nhdsWithin k)).comp
        (tendsto_nhdsWithin_iff.2 ⟨htt, Eventually.of_forall ht0⟩)
    have heq : ∀ j, (fc c)^[k] (extRay ψ θ (t j)) = extRay ψ (2 ^ k * θ) (2 ^ k * t j) :=
      fun j => h.iterate_extRay θ (ht0 j) k _ 0 (by simp)
    simp only [heq] at h1
    exact tendsto_nhds_unique h1 h2
  obtain ⟨z, hz⟩ := exists_tendsto_of_cluster_zeros (h.extRay_continuousOn θ)
    (h.extRay_bound θ) hQ hQ0 (fun z t ht0 htt hzt => by
      have := hcl z t ht0 htt hzt
      exact sub_eq_zero.2 this)
  refine ⟨z, w, hz, hw, ?_, hwfix⟩
  have h1 := h.tendsto_iterate_extRay (θ' := 2 ^ k * θ) k 0 (by simp) hz
  have h2 := hw.comp (tendsto_two_pow_mul_nhdsWithin k)
  exact tendsto_nhds_unique h1 h2

/-! ## Rational angles -/

/-- Every rational is preperiodic under doubling modulo `1`. -/
lemma exists_preperiodic_rat (q : ℚ) :
    ∃ k p : ℕ, 1 ≤ p ∧ ∃ m : ℤ, (2 : ℝ) ^ (k + p) * (q : ℝ) = 2 ^ k * q + m := by
  haveI : NeZero q.den := ⟨q.den_nz⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (((2 : ℤ) ^ j * q.num : ℤ) : ZMod q.den))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
  obtain ⟨m, hm⟩ := heq
  refine ⟨a, b - a, by omega, m, ?_⟩
  have hba : a + (b - a) = b := by omega
  rw [hba]
  have hq : (q : ℝ) = q.num / q.den := Rat.cast_def q
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hm' : (2 : ℝ) ^ b * q.num - 2 ^ a * q.num = q.den * m := by exact_mod_cast hm
  rw [hq]
  field_simp
  linarith

/-- **Every rational external ray lands.** -/
theorem IsInvBottcher.extRay_lands_rat (h : IsInvBottcher c ψ) (q : ℚ) :
    ∃ z, Tendsto (extRay ψ (q : ℝ)) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨k, p, hp, m, hm⟩ := exists_preperiodic_rat q
  obtain ⟨z, w, hz, -⟩ := h.extRay_lands_preperiodic (q : ℝ) k hp hm
  exact ⟨z, hz⟩

/-- A landing point lies on the Julia set `J_c = ∂K_c`. -/
lemma IsInvBottcher.landing_mem_J (h : IsInvBottcher c ψ) {θ : ℝ} {z : ℂ}
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) : z ∈ J c := by
  have hK : z ∈ K c := by
    have h1 : Tendsto (fun s => green_function c (extRay ψ θ s)) (𝓝[>] 0)
        (𝓝 (green_function c z)) := ((continuous_green_function c).tendsto z).comp hz
    have h2 : Tendsto (fun s : ℝ => green_function c (extRay ψ θ s)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (h.green_extRay θ (show (0 : ℝ) < s from hs)).symm
    exact (green_function_eq_zero_iff_mem_K c z).1 (tendsto_nhds_unique h1 h2)
  have hcl : z ∈ closure (K c)ᶜ := by
    refine mem_closure_of_tendsto hz ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h.extRay_not_mem θ (show (0 : ℝ) < s from hs)
  unfold J
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hK, hcl⟩

end Landing

/-! ## The theorem -/

/-- **Rational external rays land (Douady–Hubbard), for `c ∈ M`.** There is an inverse Böttcher
coordinate `ψ` of `z² + c` such that, for every rational angle `q`, the external ray
`s ↦ ψ (exp (2πiq + s))` converges, as `s → 0⁺`, to a point of the Julia set `J_c = ∂K_c`. -/
theorem rational_rays_land {c : ℂ} (hc : c ∈ MandelbrotSet) :
    ∃ ψ : ℂ → ℂ, IsInvBottcher c ψ ∧
      ∀ q : ℚ, ∃ z ∈ J c, Tendsto (extRay ψ (q : ℝ)) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨ψ, hψ⟩ := exists_isInvBottcher hc
  refine ⟨ψ, hψ, fun q => ?_⟩
  obtain ⟨z, hz⟩ := hψ.extRay_lands_rat q
  exact ⟨z, hψ.landing_mem_J hz, hz⟩

end

end MLC.Quadratic

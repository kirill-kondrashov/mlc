import Mlc.Foundations.FRiemMontel
import Mlc.Foundations.FRiemHurwitz
import Mlc.Foundations.FRiemKoebe
import Mathlib.Analysis.Complex.Schwarz

/-!
# The Riemann mapping theorem

**Theorem** (Riemann; proof of Koebe and Fejér–Riesz). Let `U ⊊ ℂ` be a nonempty connected open set
on which every zero-free holomorphic function has a holomorphic square root (for instance a simply
connected open set, `riemann_mapping`), and let `a ∈ U`. There is an injective holomorphic map `F`
of `U` onto the unit disc with `F a = 0` and `F' a > 0`; its inverse is holomorphic.
(Ahlfors, *Complex Analysis*, §6.1.1; Rudin, *Real and Complex Analysis*, 14.8; Conway, VII.4.2.)

Proof (all steps formalized):
1. the Koebe family `koebeFamily U a` is nonempty (`koebeFamily_nonempty`);
2. `‖f' a‖` is bounded on the family (Cauchy estimate), so take a maximizing sequence; by Montel's
   theorem (`montel_of_bounded`) a subsequence converges locally uniformly to some `F`;
3. `F` belongs to the family: injective by Hurwitz (`hurwitz_injOn`) since `F' a ≠ 0`, into the
   open disc by the maximum modulus principle (`exists_koebeFamily_max`);
4. a maximizer is onto by Koebe's square root trick (`exists_mem_koebeFamily_norm_deriv_gt`);
5. a rotation makes `F' a > 0`; the inverse is holomorphic by `exists_holomorphic_inverse`.

Uniqueness is in `FRiemUnique`.
-/

open Set Filter Topology Metric

namespace MLC.Foundations.Riem

variable {U : Set ℂ} {a : ℂ}

/-- The Cauchy bound for the derivative at `a` on the Koebe family. -/
theorem exists_bound_koebeFamily (hU : IsOpen U) (ha : a ∈ U) :
    ∃ C, ∀ f ∈ koebeFamily U a, ‖deriv f a‖ ≤ C := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨1 / R, fun f ⟨hfd, _, hfm, hfa⟩ => ?_⟩
  refine Complex.norm_deriv_le_div_of_mapsTo_ball (hfd.mono hball) (fun z hz => ?_) hR
  rw [hfa]
  exact ball_subset_closedBall (hfm (hball hz))

/-- **The extremal problem.** On a connected open set `U ≠ ℂ` with the square root property, some
member of the Koebe family maximizes `‖f' a‖`, and its derivative at `a` is nonzero. -/
theorem exists_koebeFamily_max (hU : IsOpen U) (hUc : IsPreconnected U) (hsq : HasSqrtProperty U)
    (hne : U ≠ univ) (ha : a ∈ U) :
    ∃ F ∈ koebeFamily U a, deriv F a ≠ 0 ∧ ∀ g ∈ koebeFamily U a, ‖deriv g a‖ ≤ ‖deriv F a‖ := by
  set S : Set ℝ := (fun f => ‖deriv f a‖) '' koebeFamily U a with hS
  obtain ⟨f₀, hf₀⟩ := koebeFamily_nonempty hU hsq hne ha
  have hSne : S.Nonempty := ⟨_, f₀, hf₀, rfl⟩
  obtain ⟨C, hC⟩ := exists_bound_koebeFamily hU ha
  have hSbdd : BddAbove S := ⟨C, by rintro _ ⟨f, hf, rfl⟩; exact hC f hf⟩
  have hf₀' : 0 < ‖deriv f₀ a‖ :=
    norm_pos_iff.mpr (deriv_ne_zero_of_injOn hU hf₀.1 hf₀.2.1 ha)
  have hSpos : 0 < sSup S := lt_of_lt_of_le hf₀' (le_csSup hSbdd ⟨f₀, hf₀, rfl⟩)
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hSne hSbdd
  choose f hf hfu using huS
  obtain ⟨F, φ, hφ, hloc, hFd⟩ := montel_of_bounded hU (fun n => (hf n).1) (M := 1)
    (fun n z hz => (mem_ball_zero_iff.mp ((hf n).2.2.1 hz)).le)
  have hder : Tendsto (fun n => deriv (f (φ n)) a) atTop (𝓝 (deriv F a)) :=
    (hloc.deriv (Eventually.of_forall fun n => (hf (φ n)).1) hU).tendsto_at ha
  have hnorm : ‖deriv F a‖ = sSup S := by
    refine tendsto_nhds_unique hder.norm ?_
    have := hu.comp hφ.tendsto_atTop
    refine this.congr fun n => ?_
    simp [hfu]
  have hF'0 : deriv F a ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; linarith
  have hFa : F a = 0 := by
    refine tendsto_nhds_unique (hloc.tendsto_at ha) ?_
    simp only [(hf _).2.2.2]
    exact tendsto_const_nhds
  have hFinj : InjOn F U := by
    rcases hurwitz_injOn hU hUc (fun n => (hf (φ n)).1) (fun n => (hf (φ n)).2.1) hloc with
      h | ⟨c, hc⟩
    · exact h
    · exfalso
      apply hF'0
      have hev : F =ᶠ[𝓝 a] fun _ => c := by
        filter_upwards [hU.mem_nhds ha] with z hz using hc z hz
      rw [hev.deriv_eq, deriv_const]
  have hFle : ∀ z ∈ U, ‖F z‖ ≤ 1 := fun z hz =>
    le_of_tendsto (hloc.tendsto_at hz).norm
      (Eventually.of_forall fun n => (mem_ball_zero_iff.mp ((hf (φ n)).2.2.1 hz)).le)
  have hFm : MapsTo F U (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hFle z hz) fun h1 => ?_
    have hmax : IsMaxOn (norm ∘ F) U z := fun y hy => by
      simp only [mem_ofPred_eq, Function.comp_apply, h1]; exact hFle y hy
    have := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hUc hU hFd hz hmax ha
    simp [hFa, h1] at this
  refine ⟨F, ⟨hFd, hFinj, hFm, hFa⟩, hF'0, fun g hg => ?_⟩
  rw [hnorm]
  exact le_csSup hSbdd ⟨g, hg, rfl⟩

/-- A maximizer of the extremal problem maps `U` onto the disc. -/
theorem image_eq_ball_of_isMax (hU : IsOpen U) (hsq : HasSqrtProperty U) (ha : a ∈ U)
    {F : ℂ → ℂ} (hF : F ∈ koebeFamily U a) (hF' : deriv F a ≠ 0)
    (hmax : ∀ g ∈ koebeFamily U a, ‖deriv g a‖ ≤ ‖deriv F a‖) : F '' U = ball 0 1 := by
  refine hF.2.2.1.image_subset.antisymm fun c hc => ?_
  by_contra hcF
  obtain ⟨G, hG, hlt⟩ := exists_mem_koebeFamily_norm_deriv_gt hU hsq hF ha hF' hc hcF
  exact absurd (hmax G hG) (not_le.mpr hlt)

/-- **The Riemann mapping theorem** for connected open sets `U ≠ ℂ` with the square root property:
there is a holomorphic bijection `F` of `U` onto the unit disc with `F a = 0` and `F' a > 0`,
with a holomorphic inverse `G`. -/
theorem riemann_mapping_of_hasSqrtProperty (hU : IsOpen U) (hUc : IsPreconnected U)
    (hsq : HasSqrtProperty U) (hne : U ≠ univ) (ha : a ∈ U) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ InjOn F U ∧ F '' U = ball 0 1 ∧ F a = 0 ∧
      (∃ r : ℝ, 0 < r ∧ deriv F a = r) ∧
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ MapsTo G (ball 0 1) U ∧
        LeftInvOn G F U ∧ RightInvOn G F (ball 0 1) := by
  obtain ⟨F₀, hF₀, hF₀', hmax⟩ := exists_koebeFamily_max hU hUc hsq hne ha
  have himg₀ := image_eq_ball_of_isMax hU hsq ha hF₀ hF₀' hmax
  obtain ⟨hd₀, hinj₀, hm₀, ha₀⟩ := hF₀
  set d := deriv F₀ a with hd
  set u : ℂ := (‖d‖ : ℂ) / d with hu
  have hdn : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hF₀').ne'
  have hu0 : u ≠ 0 := div_ne_zero hdn hF₀'
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self]
    exact (norm_pos_iff.mpr hF₀').ne'
  set F : ℂ → ℂ := fun z => u * F₀ z with hF
  have hFd : DifferentiableOn ℂ F U := hd₀.const_mul u
  have hFinj : InjOn F U := fun z hz w hw h => hinj₀ hz hw (mul_left_cancel₀ hu0 h)
  have himg : F '' U = ball 0 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have := hm₀ hz
      rw [mem_ball_zero_iff] at this ⊢
      simpa [hF, norm_mul, hu1] using this
    · intro hw
      have hw' : u⁻¹ * w ∈ F₀ '' U := by
        rw [himg₀, mem_ball_zero_iff, norm_mul, norm_inv, hu1, inv_one, one_mul]
        exact mem_ball_zero_iff.mp hw
      obtain ⟨z, hz, hzw⟩ := hw'
      exact ⟨z, hz, by simp only [hF, hzw, mul_inv_cancel_left₀ hu0]⟩
  have hFder : deriv F a = ‖d‖ := by
    have : HasDerivAt F (u * d) a :=
      ((hd₀.differentiableAt (hU.mem_nhds ha)).hasDerivAt).const_mul u
    rw [this.deriv, hu, div_mul_cancel₀ _ hF₀']
  obtain ⟨-, G, hGd, hGm, hGl, hGr⟩ := exists_holomorphic_inverse hU hFd hFinj
  rw [himg] at hGd hGm hGr
  exact ⟨F, hFd, hFinj, himg, by simp [hF, ha₀], ⟨‖d‖, norm_pos_iff.mpr hF₀', hFder⟩,
    G, hGd, hGm, hGl, hGr⟩

/-- **The Riemann mapping theorem.** A nonempty simply connected open set `U ⊊ ℂ` admits, for each
`a ∈ U`, a holomorphic bijection `F : U → 𝔻` with holomorphic inverse, `F a = 0` and `F' a > 0`. -/
theorem riemann_mapping (hU : IsOpen U) (hsc : IsSimplyConnected U) (hne : U ≠ univ)
    (ha : a ∈ U) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ InjOn F U ∧ F '' U = ball 0 1 ∧ F a = 0 ∧
      (∃ r : ℝ, 0 < r ∧ deriv F a = r) ∧
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ MapsTo G (ball 0 1) U ∧
        LeftInvOn G F U ∧ RightInvOn G F (ball 0 1) :=
  riemann_mapping_of_hasSqrtProperty hU hsc.isPathConnected.isConnected.isPreconnected
    (hasSqrtProperty_of_isSimplyConnected hU hsc) hne ha

end MLC.Foundations.Riem

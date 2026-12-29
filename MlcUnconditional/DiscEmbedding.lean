import MlcUnconditional.Joining

/-!
# Quasiconformal embeddings of discs extend from smaller discs

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, how the joining is applied. No code of Kurik, no result of Jaswal.

* `exists_disc_solution`: for a quasiconformal map that fixes `0` there is one with the same coefficient on the disc `{|z| < R}` that fixes `0` and `R` and keeps this disc.
* `exists_disc_radius`: such maps take a smaller disc into a definite smaller disc.
* **`exists_disc_extension`**: a map of the disc `{|z| < R}` of the form `κ ∘ Θ`, with `Θ` quasiconformal in the plane and `κ` univalent on the image, agrees on `{|z| ≤ R'}`, `R' < R`, with a quasiconformal map of the plane, with a constant that depends on the bound of the dilatation and the radii only.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped ComplexConjugate ENNReal Real

namespace MLC.Qc

noncomputable section

/-- **The solution that keeps the disc.** -/
theorem exists_disc_solution {Φ : ℂ → ℂ} {b : BeltramiCoeff} (hΦ : IsQCAnalytic Φ b) (h0 : Φ 0 = 0) {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hb : b.normInf ≤ k) (hR : 0 < R) :
    ∃ (Ψ : ℂ → ℂ) (b' : BeltramiCoeff), IsQCAnalytic Ψ b' ∧ b'.normInf ≤ k ∧ Ψ 0 = 0 ∧ Ψ R = R ∧ (∀ z, ‖Ψ z‖ < R ↔ ‖z‖ < R) ∧ ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) R → b.μ z = b'.μ z := by
  set h : ℝ := Real.log R with hh
  have heh : Real.exp h = R := Real.exp_log hR
  obtain ⟨F, βF, hF, hFk, hFe, hFa⟩ := exists_ex_lift hΦ h0 hk0 hk1 hb
  obtain ⟨S, βS, hS, hSk, hSa, hSβ, hSl⟩ := exists_symmetric_solution hF hk0 hk1 hFk hFa h
  obtain ⟨Ψ, bΨ, hΨ, hΨk, hΨ0, hΨe⟩ := exists_ex_push hS hk0 hk1 hSk hSa
  have hcoeff := coeff_eq_of_lifts hΦ hΨ hF hS hFe (fun v => (hΨe v).symm) (h := h) fun v hv => (hSβ v hv).symm
  rw [heh] at hcoeff
  have hcirc : ∀ z, ‖Ψ z‖ = R ↔ ‖z‖ = R := fun z => by
    by_cases hz : z = 0
    · rw [hz, hΨ0]
    · obtain ⟨v, rfl⟩ : ∃ v, ex v = z := ⟨_, ex_surj hz⟩
      rw [hΨe, norm_ex, norm_ex, ← heh, Real.exp_eq_exp, Real.exp_eq_exp]; exact hSl v
  have hdisc := keeps_disc hΨ.1.1 hΨ0 hR hcirc
  -- a rotation
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hn : ‖Ψ R‖ = R := (hcirc R).2 hRn
  have hne : Ψ R ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact hR)
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨fun z => R / Ψ R * Ψ z + 0, bΨ, isQCAnalytic_affine hΨ (div_ne_zero hRc hne) 0, hΨk, by simp [hΨ0], by show R / Ψ R * Ψ R + 0 = (R : ℂ); rw [add_zero, div_mul_cancel₀ _ hne], fun z => ?_, hcoeff⟩
  show ‖R / Ψ R * Ψ z + 0‖ < R ↔ ‖z‖ < R
  rw [add_zero, norm_mul, norm_div, hRn, hn, div_self hR.ne', one_mul]; exact hdisc z

/-- **The smaller disc.** -/
theorem exists_disc_radius (Q : ℝ) {R' R : ℝ} (hR' : 0 < R') (hR : R' < R) : ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ Ψ : ℂ → ℂ, IsQCGeometric Ψ Q → Ψ 0 = 0 → Ψ R = R → (∀ z, ‖Ψ z‖ < R ↔ ‖z‖ < R) → ∀ z, ‖z‖ ≤ R' → ‖Ψ z‖ < r := by
  have hR0 : 0 < R := hR'.trans hR
  have hRc : (0 : ℂ) ≠ R := by exact_mod_cast hR0.ne
  by_contra hno
  push Not at hno
  have hcn : ∀ n : ℕ, 0 < R - R / (n + 2) ∧ R - R / (n + 2) < R := fun n => by
    have h1 : 0 < R / ((n : ℝ) + 2) := by positivity
    have h2 : R / ((n : ℝ) + 2) < R := by rw [div_lt_iff₀ (by positivity)]; nlinarith [n.cast_nonneg (α := ℝ)]
    constructor <;> linarith
  choose Ψ h1 h2 h3 h4 z h5 h6 using fun n : ℕ => hno (R - R / (n + 2)) (hcn n).1 (hcn n).2
  obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric h1 hRc hRc h2 h3
  obtain ⟨a, ha', χ, hχ, ha⟩ := (isCompact_closedBall (0 : ℂ) R').tendsto_subseq (x := z ∘ φ) fun n => mem_closedBall_zero_iff.2 (h5 _)
  have hl2 : TendstoLocallyUniformly (fun n => Ψ (φ (χ n))) g atTop := fun u hu x => by
    obtain ⟨t, ht, h7⟩ := hlim u hu x
    exact ⟨t, ht, hχ.tendsto_atTop.eventually h7⟩
  have hgc := hg.2.1.isHomeomorph.continuous
  have h7 := (tendsto_of_tendstoLocallyUniformly hl2 hgc ha).norm
  have t0 : Tendsto (fun n : ℕ => R - R / ((φ (χ n) : ℕ) + 2 : ℝ)) atTop (𝓝 (R - 0)) := by
    have t1 : Tendsto (fun n : ℕ => R / ((n : ℝ) + 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.sub (t1.comp (hφ.comp hχ).tendsto_atTop)
  have h8 : R ≤ ‖g a‖ := by
    have := le_of_tendsto_of_tendsto' t0 h7 fun n => h6 _
    simpa using this
  -- the limit maps the closed disc into the closed disc, and it is open
  have hball : ∀ w, ‖w‖ < R → ‖g w‖ ≤ R := fun w hw => by
    have t1 : Tendsto (fun n => Ψ (φ (χ n)) w) atTop (𝓝 (g w)) := (tendstoLocallyUniformlyOn_univ.2 hl2).tendsto_at (mem_univ w)
    exact le_of_tendsto' t1.norm fun n => ((h4 _ w).2 hw).le
  have haR : a ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 ha').trans_lt hR)
  have hopen := hg.2.1.isHomeomorph.isOpenMap _ (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R))
  have hsub : g '' Metric.ball 0 R ⊆ interior (Metric.closedBall 0 R) := interior_maximal (by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_closedBall_zero_iff.2 (hball w (mem_ball_zero_iff.1 hw))) hopen
  have h9 := hsub (mem_image_of_mem g haR)
  rw [interior_closedBall _ hR0.ne', mem_ball_zero_iff] at h9
  linarith

/-- **Embeddings of discs.** -/
theorem exists_disc_extension {k R' R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hR' : 0 < R') (hR : R' < R) : ∃ Q : ℝ, ∀ (Θ κ : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic Θ b → b.normInf ≤ k → DifferentiableOn ℂ κ (Θ '' Metric.ball 0 R) → InjOn κ (Θ '' Metric.ball 0 R) →
    ∃ F : ℂ → ℂ, IsQCGeometric F Q ∧ ∀ z : ℂ, ‖z‖ ≤ R' → F z = κ (Θ z) := by
  have hR0 : 0 < R := hR'.trans hR
  obtain ⟨r, hr0, hrR, hrad⟩ := exists_disc_radius ((1 + k) / (1 - k)) hR' hR
  obtain ⟨k', hk0', hk1', hext⟩ := exists_extension (R := R / r) (by rw [lt_div_iff₀ hr0]; linarith)
  refine ⟨(1 + k') / (1 - k') * ((1 + k) / (1 - k)), fun Θ κ b hΘ hb hκ hκi => ?_⟩
  -- a normalization at `0`
  have hΘ0 := isQCAnalytic_affine hΘ one_ne_zero (-Θ 0)
  obtain ⟨Ψ, b', hΨ, hΨk, Ψ0, ΨR, Ψd, Ψb⟩ := exists_disc_solution hΘ0 (by ring) hk0 hk1 hb hR0
  have gΨ := geometric_of_normInf hk0 hk1 hΨ hΨk
  obtain ⟨p, hp⟩ : ∃ p : ℂ → ℂ, ∀ w, Ψ (p w) = w := ⟨_, fun w => (hΨ.1.1.surjective w).choose_spec⟩
  have hpΨ : ∀ z, p (Ψ z) = z := fun z => hΨ.1.1.injective (hp (Ψ z))
  -- the conformal map between the two solutions
  have hd := differentiableOn_comp_inverse hΨ hΘ hp Metric.isOpen_ball (Ψb.mono fun z h1 h2 => (h1 h2).symm)
  have himg : Metric.ball (0 : ℂ) R ⊆ Ψ '' Metric.ball 0 R := fun w hw => ⟨p w, mem_ball_zero_iff.2 ((Ψd _).1 (by rw [hp]; exact mem_ball_zero_iff.1 hw)), hp w⟩
  have hpb : ∀ w ∈ Metric.ball (0 : ℂ) R, p w ∈ Metric.ball (0 : ℂ) R := fun w hw => mem_ball_zero_iff.2 ((Ψd _).1 (by rw [hp]; exact mem_ball_zero_iff.1 hw))
  set m : ℂ → ℂ := fun t => κ (Θ (p (r * t))) with hm
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hst : ∀ t ∈ Metric.ball (0 : ℂ) (R / r), (r : ℂ) * t ∈ Metric.ball (0 : ℂ) R := fun t ht => by
    have h1 := mem_ball_zero_iff.1 ht
    rw [lt_div_iff₀ hr0] at h1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]; linarith
  have hmd : DifferentiableOn ℂ m (Metric.ball 0 (R / r)) := by
    have h1 : DifferentiableOn ℂ (Θ ∘ p) (Metric.ball 0 R) := hd.mono himg
    have h2 : DifferentiableOn ℂ (κ ∘ (Θ ∘ p)) (Metric.ball 0 R) := hκ.comp h1 fun w hw => mem_image_of_mem Θ (hpb w hw)
    exact h2.comp (f := fun t : ℂ => (r : ℂ) * t) (by fun_prop) hst
  have hmi : InjOn m (Metric.ball 0 (R / r)) := fun s hs t ht e => by
    have h1 := hκi (mem_image_of_mem Θ (hpb _ (hst s hs))) (mem_image_of_mem Θ (hpb _ (hst t ht))) e
    have h2 := hΘ.1.1.injective h1
    have h3 : (r : ℂ) * s = r * t := by rw [← hp (r * s), h2, hp]
    exact mul_left_cancel₀ hrc h3
  obtain ⟨Ω, hΩ, hΩ1, -⟩ := hext m hmd hmi
  obtain ⟨β, hβ, hβk⟩ := normInf_of_diffeo hΩ hk0'
  have g1 := isQCGeometric_affine_affine (geometric_of_normInf hk0' hk1' hβ hβk) (inv_ne_zero hrc) one_ne_zero 0 0
  refine ⟨_, g1.comp gΨ, fun z hz => ?_⟩
  have h1 := hrad Ψ gΨ Ψ0 ΨR Ψd z hz
  simp only [Function.comp_apply, one_mul, add_zero]
  rw [hΩ1 _ (by rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0, mul_one]; exact h1.le)]
  simp only [hm]
  rw [mul_inv_cancel_left₀ hrc, hpΨ]

end

end MLC.Qc

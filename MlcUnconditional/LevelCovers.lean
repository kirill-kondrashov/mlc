import MlcUnconditional.SeparatedLevels
import MlcUnconditional.AnnularCover

/-!
# The annular covers of the levels

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; the measurable Riemann mapping theorem is that of `NoWanderingDomains` (Li and Luo).

* `eq_of_lifts`: two paths over the same path in the base are equal, if they start at one point.
* **`exists_annular_cover_of_ring`**: let `P` be a holomorphic map of the strip of height `a` into a bounded domain `Y`, with `P (w + 1) = P w`, that goes once around a point off `Y`. The annular cover of `Y` for this loop is a half plane or a strip of height at least `a`.
* `levelDomain`: the plane below the level `1` of the Green function, without the small Julia set of a level and the images of the small Julia set of the next level that are not in it.
* **`exists_level_covers`**: for a tame family with separated second levels the annular cover of `levelDomain` around the small Julia set has width at most `Δⁿ E₀`.
-/

open Set Filter Topology Metric Complex
open MLC.Quadratic MLC.Foundations MLC.Foundations.Riem MLC.Waves
open scoped ENNReal Real

namespace MLC.Qc

/-- Two paths over the same path are equal, if they start at one point. -/
theorem eq_of_lifts {p : ℂ → ℂ} {S Y : Set ℂ} (hp : IsDiscCov p S Y) {σ τ : unitInterval → ℂ} (hσ : Continuous σ) (hτ : Continuous τ) (hσS : ∀ t, σ t ∈ S) (hτS : ∀ t, τ t ∈ S) (h : ∀ t, p (σ t) = p (τ t)) (h0 : σ 0 = τ 0) : σ = τ := by
  have hloc : IsLocallyInjective (S.domRestrict p) := by
    intro z
    have h1 := ((hp.holo.analyticOnNhd hp.isOpen) z.1 z.2).hasStrictDerivAt.eventually_left_inverse (hp.ne _ z.2)
    obtain ⟨O, hO, hOo, hzO⟩ := _root_.eventually_nhds_iff.1 h1
    refine ⟨Subtype.val ⁻¹' O, hOo.preimage continuous_subtype_val, hzO, fun a ha b hb e => Subtype.ext ?_⟩
    have e' : p a.1 = p b.1 := e
    rw [← hO a.1 ha, e', hO b.1 hb]
  have h2 := (T2Space.isSeparatedMap (S.domRestrict p)).eq_of_comp_eq hloc (g₁ := fun t => (⟨σ t, hσS t⟩ : S)) (g₂ := fun t => (⟨τ t, hτS t⟩ : S)) (by fun_prop) (by fun_prop) (funext h) 0 (Subtype.ext h0)
  exact funext fun t => congrArg Subtype.val (congrFun h2 t)

/-- A Riemann map of a strip. -/
theorem exists_strip_map {a : ℝ} (ha : 0 < a) : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (ball 0 1) ∧ BijOn R (ball 0 1) (strip a) := by
  have hne : (strip a).Nonempty := ⟨((a / 2 : ℝ) : ℂ) * Complex.I, by constructor <;> simp <;> linarith⟩
  have hconv : Convex ℝ (strip a) := by
    have : strip a = Complex.im ⁻¹' Ioo 0 a := rfl
    rw [this]; exact (convex_Ioo 0 a).is_linear_preimage Complex.imLm.isLinear
  have hu : strip a ≠ univ := fun h => by
    have : (0 : ℂ) ∈ strip a := h ▸ mem_univ _
    simpa using this.1
  obtain ⟨F, h1, h2, h3⟩ := exists_isConformalOntoDisc (isOpen_strip a) (isSimplyConnected_of_convex hconv hne) hu
  refine ⟨Function.invFunOn F (strip a), by rw [← h3]; exact h1.invFunOn (isOpen_strip a) h2, ?_, ?_, ?_⟩
  · exact fun z hz => Function.invFunOn_mem (h3.symm ▸ hz : z ∈ F '' strip a)
  · intro x hx y hy e
    rw [← Function.invFunOn_eq (h3.symm ▸ hx : x ∈ F '' strip a), ← Function.invFunOn_eq (h3.symm ▸ hy : y ∈ F '' strip a)]
    exact congrArg F e
  · exact fun w hw => ⟨F w, h3 ▸ mem_image_of_mem F hw, h2.leftInvOn_invFunOn hw⟩

/-- **The annular cover around a ring.** -/
theorem exists_annular_cover_of_ring' {Y : Set ℂ} (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) {a : ℝ} (ha : 0 < a) {P ℓ : ℂ → ℂ} {c : ℂ} (hP : DifferentiableOn ℂ P (strip a)) (hPm : MapsTo P (strip a) Y) (hP1 : ∀ w ∈ strip a, P (w + 1) = P w) (hc : c ∉ Y)
    (hℓ : ContinuousOn ℓ (strip a)) (hℓe : ∀ w ∈ strip a, exp (ℓ w) = P w - c) {n : ℤ} (hn : n ≠ 0) (hℓ1 : ∀ w ∈ strip a, ℓ (w + 1) = ℓ w + n * (2 * π * Complex.I)) :
    ∃ (S : Set ℂ) (p f : ℂ → ℂ), ((∃ h : ℝ, a ≤ h ∧ S = strip h) ∨ S = Waves.upper) ∧ IsDiscCov p S Y ∧ (∀ w ∈ S, p (w + 1) = p w) ∧ DifferentiableOn ℂ f (strip a) ∧ MapsTo f (strip a) S ∧ (∀ w ∈ strip a, p (f w) = P w) ∧
      ((∀ w ∈ strip a, f (w + 1) = f w + 1) ∨ ∀ w ∈ strip a, f (w + 1) = f w - 1) := by
  -- the middle loop
  set s : unitInterval → ℂ := fun t => ((t : ℝ) : ℂ) + ((a / 2 : ℝ) : ℂ) * Complex.I with hs
  have hsc : Continuous s := by fun_prop
  have hsm : ∀ t, s t ∈ strip a := fun t => by constructor <;> simp [hs] <;> linarith
  have hs1 : s 1 = s 0 + 1 := by simp [hs]; ring
  have hadd : ∀ w ∈ strip a, w + 1 ∈ strip a := fun w hw => by simpa [strip] using hw
  set γ : C(unitInterval, ℂ) := ⟨fun t => P (s t), hP.continuousOn.comp_continuous hsc hsm⟩ with hγ
  have hloop : γ 0 = γ 1 := by change P (s 0) = P (s 1); rw [hs1, hP1 _ (hsm 0)]
  have hwind : Wind.windingNumber γ c = n := Wind.windingNumber_eq_of_lift γ c (L := fun t => ℓ (s t)) (hℓ.comp_continuous hsc hsm) (fun t => hℓe _ (hsm t)) n (by
    rw [hs1, hℓ1 _ (hsm 0)]; ring)
  obtain ⟨S, p, hS, hp, hp1, σ, hσS, hσγ, hσ1⟩ := exists_annular_cover hY hYb γ (fun t => hPm (hsm t)) hloop hc (by rw [hwind]; exact hn)
  -- the lift of `P`
  obtain ⟨R, hR, hRb⟩ := exists_strip_map ha
  obtain ⟨x₀, hx₀, hx₀s⟩ := hRb.surjOn (hsm 0)
  obtain ⟨F, hF, hFm, hFP, hF0⟩ := hp.lift (P ∘ R) (hP.comp hR hRb.mapsTo) (hPm.comp hRb.mapsTo) x₀ hx₀ (σ 0) (hσS 0) (by rw [hσγ, Function.comp_apply, hx₀s]; rfl)
  set T := Function.invFunOn R (ball (0 : ℂ) 1) with hT
  have hTm : ∀ w ∈ strip a, T w ∈ ball (0 : ℂ) 1 := fun w hw => Function.invFunOn_mem (hRb.surjOn hw)
  have hRT : ∀ w ∈ strip a, R (T w) = w := fun w hw => Function.invFunOn_eq (hRb.surjOn hw)
  have hTR : ∀ z ∈ ball (0 : ℂ) 1, T (R z) = z := fun z hz => hRb.injOn.leftInvOn_invFunOn hz
  have hTd : DifferentiableOn ℂ T (strip a) := by rw [← hRb.image_eq]; exact hR.invFunOn isOpen_ball hRb.injOn
  set f : ℂ → ℂ := F ∘ T with hf
  have hfd : DifferentiableOn ℂ f (strip a) := hF.comp hTd hTm
  have hfm : MapsTo f (strip a) S := fun w hw => hFm (hTm w hw)
  have hfP : ∀ w ∈ strip a, p (f w) = P w := fun w hw => by
    rw [hf, Function.comp_apply, hFP _ (hTm w hw), Function.comp_apply, hRT w hw]
  have hf0 : f (s 0) = σ 0 := by rw [hf, Function.comp_apply, ← hx₀s, hTR _ hx₀, hF0]
  have hfσ : (fun t => f (s t)) = σ := eq_of_lifts hp (hfd.continuousOn.comp_continuous hsc hsm) σ.continuous (fun t => hfm (hsm t)) hσS (fun t => by rw [hfP _ (hsm t), hσγ]; rfl) hf0
  -- the translation
  have hSadd : ∀ w ∈ S, w + 1 ∈ S ∧ w - 1 ∈ S := by
    rcases hS with ⟨h, -, rfl⟩ | rfl
    · exact fun w hw => ⟨by simpa [strip] using hw, by simpa [strip] using hw⟩
    · exact fun w hw => ⟨by simpa [Waves.upper] using hw, by simpa [Waves.upper] using hw⟩
  have hkey : ∀ ε : ℂ, (∀ w ∈ S, w + ε ∈ S ∧ p (w + ε) = p w) → f (s 1) = f (s 0) + ε → ∀ w ∈ strip a, f (w + 1) = f w + ε := by
    intro ε hε h1 w hw
    have h2 := hp.unique (F := fun z => f (R z + 1)) (G := fun z => f (R z) + ε) (hfd.comp (hR.add_const 1) fun z hz => hadd _ (hRb.mapsTo hz)) ((hfd.comp hR hRb.mapsTo).add_const ε) (fun z hz => hfm (hadd _ (hRb.mapsTo hz)))
      (fun z hz => by
        have hz' := hRb.mapsTo hz
        rw [hfP _ (hadd _ hz'), hP1 _ hz', (hε _ (hfm hz')).2, hfP _ hz']) hx₀ (by simp only [hx₀s]; rw [← hs1, h1])
    have h3 := h2 (hTm w hw)
    simp only [hRT w hw] at h3
    exact h3
  have e0 : f (s 0) = σ 0 := hf0
  have e1 : f (s 1) = σ 1 := congrFun hfσ 1
  have hf1 : (∀ w ∈ strip a, f (w + 1) = f w + 1) ∨ ∀ w ∈ strip a, f (w + 1) = f w - 1 := by
    rcases hσ1 with h | h
    · exact .inl (hkey 1 (fun w hw => ⟨(hSadd w hw).1, hp1 w hw⟩) (by rw [e0, e1, h]))
    · refine .inr fun w hw => ?_
      rw [hkey (-1) (fun w hw => ⟨by rw [← sub_eq_add_neg]; exact (hSadd w hw).2, ?_⟩) (by rw [e0, e1, h]; ring) w hw]; ring
      have := hp1 _ (hSadd w hw).2
      rw [sub_add_cancel] at this
      rw [← sub_eq_add_neg]; exact this.symm
  refine ⟨S, p, f, ?_, hp, hp1, hfd, hfm, hfP, hf1⟩
  rcases hS with ⟨h, hh, rfl⟩ | rfl
  · refine .inl ⟨h, ?_, rfl⟩
    rcases hf1 with h1 | h1
    · simpa using mul_height_le (n := 1) hfd hfm (by simpa using h1) ha
    · have h2 := mul_height_le (f := fun w => (h : ℂ) * Complex.I - f w) (h := h) (n := 1) ((differentiableOn_const _).sub hfd) (fun w hw => by
        have := hfm hw
        constructor
        · simpa using this.2
        · simpa using this.1) (fun w hw => by rw [h1 w hw]; push_cast; ring) ha
      simpa using h2
  · exact .inr rfl

/-- The same for a ring that goes once around a point in the positive direction. -/
theorem exists_annular_cover_of_ring {Y : Set ℂ} (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) {a : ℝ} (ha : 0 < a) {P ℓ : ℂ → ℂ} {c : ℂ} (hP : DifferentiableOn ℂ P (strip a)) (hPm : MapsTo P (strip a) Y) (hP1 : ∀ w ∈ strip a, P (w + 1) = P w) (hc : c ∉ Y)
    (hℓ : ContinuousOn ℓ (strip a)) (hℓe : ∀ w ∈ strip a, exp (ℓ w) = P w - c) (hℓ1 : ∀ w ∈ strip a, ℓ (w + 1) = ℓ w + 2 * π * Complex.I) :
    ∃ (S : Set ℂ) (p f : ℂ → ℂ), ((∃ h : ℝ, a ≤ h ∧ S = strip h) ∨ S = Waves.upper) ∧ IsDiscCov p S Y ∧ (∀ w ∈ S, p (w + 1) = p w) ∧ DifferentiableOn ℂ f (strip a) ∧ MapsTo f (strip a) S ∧ (∀ w ∈ strip a, p (f w) = P w) ∧
      ((∀ w ∈ strip a, f (w + 1) = f w + 1) ∨ ∀ w ∈ strip a, f (w + 1) = f w - 1) :=
  exists_annular_cover_of_ring' hY hYb ha hP hPm hP1 hc hℓ hℓe one_ne_zero fun w hw => by rw [hℓ1 w hw]; push_cast; ring

/-- The plane below the level `1` of the Green function, without the small Julia set of a level, and without the images of the small Julia set of the next level that are not in it. -/
def levelDomain (c : ℂ) (p m : ℕ) (U V₂ : Set ℂ) : Set ℂ :=
  {z | green_function c z < 1} \ (stay c p U ∪ ⋃ j ∈ {j : ℕ | j < p * m ∧ ¬ p ∣ j}, (fc c)^[j] '' stay c (p * m) V₂)

variable {c : ℂ} {p m : ℕ} {U V₂ : Set ℂ}

theorem isOpen_levelDomain {E E' : ℝ≥0∞} {τ τ' : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hU : Thick c p U τ E) (hV : Thick c (p * m) V₂ τ' E') : IsOpen (levelDomain c p m U V₂) := by
  refine (isOpen_lt (continuous_green_function c) continuous_const).sdiff ((hU.isCompact_stay hp).isClosed.union ?_)
  refine Set.Finite.isClosed_biUnion ((Set.finite_lt_nat (p * m)).subset fun j hj => hj.1) fun j _ => ?_
  exact ((hV.isCompact_stay (Nat.mul_pos hp hm)).image ((MLC.Quadratic.differentiable_fc c).iterate j).continuous).isClosed

theorem isBounded_levelDomain : Bornology.IsBounded (levelDomain c p m U V₂) :=
  isBounded_iff_forall_norm_le.mpr ⟨_, fun _ hz => norm_le_of_green_le c (le_of_lt hz.1)⟩

/-- **The annular cover of a level**, from a ring in the range of the level. -/
theorem exists_level_cover {E E' : ℝ≥0∞} {τ' : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hU : Thick c p U 1 E) (hV : Thick c (p * m) V₂ τ' E') (hsep : ∀ j, ¬ p ∣ j → ∀ z ∈ stay c (p * m) V₂, (fc c)^[j] z ∉ U)
    {φ : ℂ → ℂ} (hφ : IsConformalOntoDisc U φ) (hφ0 : φ 0 = 0) {r : ℝ} {H : Set ℂ} (hH : InnerSet r H) (hsH : φ '' stay c p U ⊆ H) {a : ℝ} (ha : 0 < a) {ψ : ℂ → ℂ} (h1 : DifferentiableOn ℂ ψ (cover H)) (h2 : BijOn ψ (cover H) (strip a))
    (h3 : ∀ z ∈ cover H, ψ (z + 1) = ψ z + 1) :
    ∃ (S : Set ℂ) (q : ℂ → ℂ), ((∃ h : ℝ, a ≤ h ∧ S = strip h) ∨ S = Waves.upper) ∧ IsDiscCov q S (levelDomain c p m U V₂) ∧ ∀ w ∈ S, q (w + 1) = q w := by
  obtain ⟨hφ1, hφ2, hφ3⟩ := hφ
  have h0U : (0 : ℂ) ∈ U := hU.stay_subset hU.zero_mem
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the inverses of the coordinates
  set v := Function.invFunOn φ U with hv
  have hvd : DifferentiableOn ℂ v (ball 0 1) := by rw [← hφ3]; exact hφ1.invFunOn hU.open' hφ2
  have hvU : ∀ t ∈ ball (0 : ℂ) 1, v t ∈ U := fun t ht => Function.invFunOn_mem (hφ3.symm ▸ ht : t ∈ φ '' U)
  have hφv : ∀ t ∈ ball (0 : ℂ) 1, φ (v t) = t := fun t ht => Function.invFunOn_eq (hφ3.symm ▸ ht : t ∈ φ '' U)
  have hv0 : v 0 = 0 := by
    have := hφ2.leftInvOn_invFunOn h0U
    rwa [hφ0] at this
  have hvi : InjOn v (ball 0 1) := fun x hx y hy e => by rw [← hφv x hx, e, hφv y hy]
  set Ψ := Function.invFunOn ψ (cover H) with hΨ
  have hΨd : DifferentiableOn ℂ Ψ (strip a) := by rw [← h2.image_eq]; exact h1.invFunOn (isOpen_cover hH) h2.injOn
  have hΨm : ∀ w ∈ strip a, Ψ w ∈ cover H := fun w hw => Function.invFunOn_mem (h2.surjOn hw)
  have hψΨ : ∀ w ∈ strip a, ψ (Ψ w) = w := fun w hw => Function.invFunOn_eq (h2.surjOn hw)
  have hadd : ∀ w ∈ strip a, w + 1 ∈ strip a := fun w hw => by simpa [strip] using hw
  have hΨ1 : ∀ w ∈ strip a, Ψ (w + 1) = Ψ w + 1 := fun w hw => by
    have h4 : ψ (Ψ w + 1) = w + 1 := by rw [h3 _ (hΨm w hw), hψΨ w hw]
    rw [← h4]; exact h2.injOn.leftInvOn_invFunOn (cover_add.2 (hΨm w hw))
  have hexp1 : ∀ w ∈ strip a, exp (2 * π * Complex.I * Ψ (w + 1)) = exp (2 * π * Complex.I * Ψ w) := fun w hw => by
    rw [hΨ1 w hw, mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]
  have hEd : DifferentiableOn ℂ (fun w => exp (2 * π * Complex.I * Ψ w)) (strip a) := (hΨd.const_mul _).cexp
  have hEb : ∀ w ∈ strip a, exp (2 * π * Complex.I * Ψ w) ∈ ball (0 : ℂ) 1 \ H := fun w hw => hΨm w hw
  -- the logarithm of `v t / t`
  have hdd : DifferentiableOn ℂ (dslope v 0) (ball 0 1) := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hb0)).2 hvd
  have hdne : ∀ t ∈ ball (0 : ℂ) 1, dslope v 0 t ≠ 0 := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [dslope_same]; exact TauCeti.deriv_ne_zero_of_injOn hvd isOpen_ball hvi hb0
    · rw [dslope_of_ne _ ht0, slope_def_field, hv0, sub_zero, sub_zero]
      exact div_ne_zero (fun h => ht0 (hvi ht hb0 (h.trans hv0.symm))) ht0
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_log_of_isSimplyConnected isOpen_ball (isSimplyConnected_of_convex (convex_ball (0 : ℂ) 1) ⟨0, hb0⟩) hdd hdne
  have hvΛ : ∀ t ∈ ball (0 : ℂ) 1, t * exp (Λ t) = v t := fun t ht => by
    rw [hΛe t ht]
    have := sub_smul_dslope v 0 t
    rwa [sub_zero, hv0, sub_zero, smul_eq_mul] at this
  have hPm : MapsTo (fun w => v (exp (2 * π * Complex.I * Ψ w))) (strip a) (levelDomain c p m U V₂) := fun w hw => by
    obtain ⟨hb, hnH⟩ := hEb w hw
    have hz := hvU _ hb
    refine ⟨hU.level _ hz, ?_⟩
    rintro (h | h)
    · exact hnH (hsH ⟨_, h, hφv _ hb⟩)
    · obtain ⟨j, hj, x, hx, hxz⟩ := mem_iUnion₂.1 h
      exact hsep j hj.2 x hx (by rw [hxz]; exact hz)
  obtain ⟨S, q, f, hS, hq, hq1, -⟩ := exists_annular_cover_of_ring (isOpen_levelDomain hp hm hU hV) isBounded_levelDomain ha (P := fun w => v (exp (2 * π * Complex.I * Ψ w))) (ℓ := fun w => 2 * π * Complex.I * Ψ w + Λ (exp (2 * π * Complex.I * Ψ w))) (c := 0)
    (hvd.comp hEd fun w hw => (hEb w hw).1) hPm (fun w hw => by simp only [hexp1 w hw]) (fun h => h.2 (Or.inl hU.zero_mem))
    ((hΨd.continuousOn.const_mul _).add (hΛ.continuousOn.comp hEd.continuousOn fun w hw => (hEb w hw).1)) (fun w hw => by rw [Complex.exp_add, hvΛ _ (hEb w hw).1, sub_zero])
    (fun w hw => by simp only [hexp1 w hw]; rw [hΨ1 w hw]; ring)
  exact ⟨S, q, hS, hq, hq1⟩

/-- **The widths of the annular covers of the levels grow at most exponentially**, for a tame family with separated second levels. The width of a strip of height `h` is `1 / h`, and that of a half plane is `0`. -/
theorem exists_level_covers {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ∃ Δ E₀ : ℝ≥0∞, Δ ≠ ⊤ ∧ E₀ ≠ ⊤ ∧ ∀ (S : Set ℂ) (q : ℂ → ℕ) (V : ℂ → Set ℂ) (u : ℂ → ℂ → ℂ), TameFamily ρ S q V u → ∀ n : ℕ, ∀ c ∈ S,
    ∃ (p m : ℕ) (U V₂ : Set ℂ) (C : Set ℂ) (g : ℂ → ℂ), 2 ^ (n + 1) ≤ p ∧ 2 ≤ m ∧ (∃ E, Thick c p U 1 E) ∧ (∃ E, Thick c (p * m) V₂ 1 E) ∧
      ((∃ h : ℝ, 0 < h ∧ ENNReal.ofReal (1 / h) < Δ ^ n * E₀ ∧ C = strip h) ∨ C = Waves.upper) ∧ IsDiscCov g C (levelDomain c p m U V₂) ∧ ∀ w ∈ C, g (w + 1) = g w := by
  obtain ⟨Δ, E₀, hΔ, hE, HG⟩ := exists_separated_rings hρ0 hρ1
  refine ⟨Δ, E₀, hΔ, hE, fun S q V u hF n c hc => ?_⟩
  obtain ⟨p, m, U, V₂, φ, r, H, a, ψ, hp, hm, ⟨E, hU⟩, ⟨E', hV⟩, hsep, h1, h2, h3, h4, -, h5, h6, h7, h8, h9⟩ := HG S q V u hF n c hc
  obtain ⟨C, g, hC, hg, hg1⟩ := exists_level_cover (Nat.one_le_two_pow.trans hp) (by linarith) hU hV hsep h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨p, m, U, V₂, C, g, hp, hm, ⟨E, hU⟩, ⟨E', hV⟩, ?_, hg, hg1⟩
  rcases hC with ⟨h, hah, rfl⟩ | rfl
  · exact .inl ⟨h, h5.trans_le hah, (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le h5 hah)).trans_lt h9, rfl⟩
  · exact .inr rfl

end MLC.Qc

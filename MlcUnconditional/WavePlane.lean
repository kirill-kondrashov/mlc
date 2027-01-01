import MlcUnconditional.WaveRing
import Mlc.Foundations.FRiemMap
import Mlc.Research.YoccozTools
import TauCeti.Analysis.Complex.Conformal.SimplyConnected

/-!
# The Wave Lemma for a tree in the plane

Stage 3 of `docs/plans/bounded_satellites.md`: the hypothesis `Lift` of `WaveLemma.lean` for a compact connected full set `T ∋ 0` in the plane and an iterate `f` of degree `D` with `T ⊆ f⁻¹(T)`. Nothing of the external project is imported.

After the inversion `z ↦ 1/z` the complements of `T` and of `f⁻¹(T)` are conformal discs around `0`, with Riemann maps `k` and `k'`, and `f` becomes `s ↦ s^D` between them. The inclusion of the complements is `θ = k⁻¹ ∘ k'`: an injective holomorphic self-map of the unit disc with `θ(0) = 0`. This is all that the construction uses.

* **`exists_lift`**: so there is a `Lift` with the area `7 D h`, for every height `h`, if `G` has limits in `(a, b)` at the two intervals.
* **`exists_discMap_of_subset`**: `θ` exists for all compact connected full sets `T ⊆ T'` with `0 ∈ T`, by the Riemann mapping theorem; that the complements are simply connected is `isSimplyConnected_outside`.
* **`width_above_le_of_plane`**: finitely many sides, each of which contains two pieces that are mapped to sides, not both in one interval of length less than a period: the arcs above each of them have width at most `56 D + 3`. So the sides have a definite harmonic measure, with a bound that depends on the degree only.

This is the case of a polynomial in the whole plane, where the complement has width `0`. For the renormalizations the disc `V` is not the plane, and `θ` is a map between annuli.
-/

open Set Filter Topology MeasureTheory Complex Metric
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Foundations

noncomputable section

/-- An injective holomorphic self-map of the unit disc that fixes `0`, with a logarithm of `θ(s) / s`. -/
structure DiscMap (θ Λ : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ θ (ball 0 1)
  inj : InjOn θ (ball 0 1)
  maps : MapsTo θ (ball 0 1) (ball 0 1)
  zero : θ 0 = 0
  logHolo : DifferentiableOn ℂ Λ (ball 0 1)
  log : ∀ s ∈ ball (0 : ℂ) 1, s * exp (Λ s) = θ s

/-- The logarithm exists. -/
theorem exists_discMap {θ : ℂ → ℂ} (h1 : DifferentiableOn ℂ θ (ball 0 1)) (h2 : InjOn θ (ball 0 1)) (h3 : MapsTo θ (ball 0 1) (ball 0 1)) (h4 : θ 0 = 0) : ∃ Λ, DiscMap θ Λ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : DifferentiableOn ℂ (dslope θ 0) (ball 0 1) := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 h1
  have hne : ∀ s ∈ ball (0 : ℂ) 1, dslope θ 0 s ≠ 0 := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [dslope_same]
      exact TauCeti.deriv_ne_zero_of_injOn h1 isOpen_ball h2 h0
    · rw [dslope_of_ne _ hs0, slope_def_field, h4, sub_zero, sub_zero]
      exact div_ne_zero (fun h => hs0 (h2 hs h0 (h.trans h4.symm))) hs0
  obtain ⟨Λ, hΛ, hexp⟩ := Riem.exists_log_of_isSimplyConnected isOpen_ball (Riem.isSimplyConnected_of_convex (convex_ball (0 : ℂ) 1) ⟨0, h0⟩) hd hne
  refine ⟨Λ, h1, h2, h3, h4, hΛ, fun s hs => ?_⟩
  rw [hexp s hs]
  have := sub_smul_dslope θ 0 s
  rwa [sub_zero, h4, sub_zero, smul_eq_mul] at this

/-- A map of the disc is one of the punctured disc. -/
lemma DiscMap.ringMap {θ Λ : ℂ → ℂ} (T : DiscMap θ Λ) : RingMap 0 θ Λ := by
  have hsub : ring 0 ⊆ ball 0 1 := fun s hs => mem_ball_zero_iff.2 hs.2
  exact ⟨le_rfl, T.inj.mono hsub, fun s hs => mem_ball_zero_iff.1 (T.maps (hsub hs)), T.logHolo.mono hsub, fun s hs => T.log s (hsub hs)⟩

lemma coord_mem_zero {D : ℕ} (hD : 0 < D) {w : ℂ} (hw : 0 < w.im) : coord D w ∈ ring 0 := by
  refine ⟨norm_pos_iff.2 (exp_ne_zero _), norm_exp_lt_one ?_⟩
  rw [RingMap.im_div]
  positivity

/-- The height does not decrease, up to the factor `D` (Schwarz's lemma). -/
lemma DiscMap.le_line_im {θ Λ : ℂ → ℂ} (T : DiscMap θ Λ) {D : ℕ} (hD : 0 < D) {w : ℂ} (hw : 0 < w.im) : w.im / D ≤ (line Λ D w).im := by
  have hs : coord D w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (coord_mem_zero hD hw).2
  have h1 : ‖θ (coord D w)‖ ≤ ‖coord D w‖ := by
    have := Complex.norm_le_norm_of_mapsTo_ball T.holo (R := 1) (fun z hz => ball_subset_closedBall (T.maps hz)) T.zero (mem_ball_zero_iff.1 hs)
    simpa using this
  rw [← T.ringMap.exp_line (coord_mem_zero hD hw), coord, norm_exp_two_pi, norm_exp_two_pi, Real.exp_le_exp, RingMap.im_div] at h1
  have h2 : 2 * π * (w.im / D) ≤ 2 * π * (line Λ D w).im := by linarith
  exact le_of_mul_le_mul_left h2 Real.two_pi_pos

/-! ### The radius of the preimage -/

/-- The absolute value of the preimage under `θ`, and `1` off the image. -/
def radius (θ : ℂ → ℂ) (t : ℂ) : ℝ := by
  classical
  exact if t ∈ θ '' ball 0 1 then ‖Function.invFunOn θ (ball 0 1) t‖ else 1

namespace DiscMap

variable {θ Λ : ℂ → ℂ} (T : DiscMap θ Λ)
include T

lemma radius_image {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) : radius θ (θ s) = ‖s‖ := by
  rw [radius, ite_eq_left ⟨s, hs, rfl⟩, T.inj.leftInvOn_invFunOn hs]

omit T in
lemma radius_of_notMem {t : ℂ} (ht : t ∉ θ '' ball 0 1) : radius θ t = 1 := by rw [radius, ite_eq_right ht]

lemma radius_lt_iff {c : ℝ} (hc : c ≤ 1) {t : ℂ} : radius θ t < c ↔ t ∈ θ '' ball 0 c := by
  constructor
  · intro h
    by_cases ht : t ∈ θ '' ball 0 1
    · obtain ⟨s, hs, rfl⟩ := ht
      rw [T.radius_image hs] at h
      exact ⟨s, mem_ball_zero_iff.2 h, rfl⟩
    · rw [radius_of_notMem ht] at h
      linarith
  · rintro ⟨s, hs, rfl⟩
    rw [T.radius_image (ball_subset_ball hc hs)]
    exact mem_ball_zero_iff.1 hs

lemma radius_le_iff {c : ℝ} (hc : c < 1) {t : ℂ} : radius θ t ≤ c ↔ t ∈ θ '' closedBall 0 c := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := (T.radius_lt_iff le_rfl).1 (h.trans_lt hc)
    rw [T.radius_image hs] at h
    exact ⟨s, mem_closedBall_zero_iff.2 h, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    rw [T.radius_image (closedBall_subset_ball hc hs)]
    exact mem_closedBall_zero_iff.1 hs

lemma radius_le_one (t : ℂ) : radius θ t ≤ 1 := by
  by_contra h
  push Not at h
  by_cases ht : t ∈ θ '' ball 0 1
  · linarith [(T.radius_lt_iff le_rfl).2 ht]
  · rw [radius_of_notMem ht] at h
    exact lt_irrefl _ h

/-- The radius is a continuous function on the plane. -/
lemma continuous_radius : Continuous (radius θ) := by
  refine OrderTopology.continuous_iff.2 fun c => ⟨?_, ?_⟩
  · rcases lt_or_ge c 1 with hc | hc
    · have : radius θ ⁻¹' Ioi c = (θ '' closedBall 0 c)ᶜ := by
        ext t
        rw [mem_preimage, mem_Ioi, mem_compl_iff, ← T.radius_le_iff hc, not_le]
      rw [this]
      exact ((isCompact_closedBall 0 c).image_of_continuousOn (T.holo.continuousOn.mono (closedBall_subset_ball hc))).isClosed.isOpen_compl
    · have : radius θ ⁻¹' Ioi c = ∅ := eq_empty_of_forall_notMem fun t ht => absurd ((T.radius_le_one t).trans hc) (not_le.2 ht)
      rw [this]
      exact isOpen_empty
  · rcases le_or_gt c 1 with hc | hc
    · have : radius θ ⁻¹' Iio c = θ '' ball 0 c := by ext t; exact T.radius_lt_iff hc
      rw [this]
      exact TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball (T.holo.mono (ball_subset_ball hc)) (T.inj.mono (ball_subset_ball hc))
    · have : radius θ ⁻¹' Iio c = univ := eq_univ_of_forall fun t => (T.radius_le_one t).trans_lt hc
      rw [this]
      exact isOpen_univ

lemma radius_pos {t : ℂ} (ht : t ≠ 0) : 0 < radius θ t := by
  by_cases h : t ∈ θ '' ball 0 1
  · obtain ⟨s, hs, rfl⟩ := h
    rw [T.radius_image hs, norm_pos_iff]
    rintro rfl
    exact ht T.zero
  · rw [radius_of_notMem h]
    exact one_pos

end DiscMap

/-! ### The lift -/

/-- **The lift exists.** `θ` is the inclusion of the complements in the coordinates of the discs, `D` the degree. -/
theorem exists_lift {θ Λ : ℂ → ℂ} (T : DiscMap θ Λ) {D : ℕ} (hD : 0 < D) {κ h a b a₁ b₁ a₂ b₂ : ℝ} (hκ : 0 < κ) (hκh : κ < h) (hab : b ≤ a + 1)
    (land₁ : ∀ τ ∈ Ioo a₁ b₁, ∃ t ∈ Ioo a b, Tendsto (line Λ D) (𝓝[upper] (τ : ℂ)) (𝓝 (t : ℂ)))
    (land₂ : ∀ τ ∈ Ioo a₂ b₂, ∃ t ∈ Ioo a b, Tendsto (line Λ D) (𝓝[upper] (τ : ℂ)) (𝓝 (t : ℂ)))
    (hull : 1 ≤ max b₁ b₂ - min a₁ a₂) : Nonempty (Lift κ h (7 * (D * h)) a b a₁ b₁ a₂ b₂) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have R := T.ringMap
  have hS : MapsTo (coord D) upper (ring 0) := fun w hw => coord_mem_zero hD hw
  have hsu : strip h ⊆ upper := fun w hw => hw.1
  have hball : ∀ s ∈ ring 0, s ∈ ball (0 : ℂ) 1 := fun s hs => mem_ball_zero_iff.2 hs.2
  set v : ℂ → ℝ := fun z => -(D / (2 * π)) * Real.log (radius θ (exp (2 * π * I * z))) with hv
  have hvG : ∀ w ∈ upper, v (line Λ D w) = w.im := fun w hw => by
    simp only [hv]
    rw [R.exp_line (hS hw), T.radius_image (hball _ (hS hw)), coord, norm_exp_two_pi, Real.log_exp, RingMap.im_div]
    field_simp
  have hmem : ∀ t, t ≠ 0 → radius θ t < 1 → t ∈ θ '' ring 0 := fun t ht h1 => by
    obtain ⟨s, hs, rfl⟩ := (T.radius_lt_iff le_rfl).1 h1
    exact ⟨s, ⟨norm_pos_iff.2 fun h => ht (by rw [h, T.zero]), mem_ball_zero_iff.1 hs⟩, rfl⟩
  have hhi : {z | z ∈ upper ∧ κ < v z} = line Λ D '' {w | κ < w.im} := by
    ext z
    constructor
    · rintro ⟨-, hz⟩
      have h1 : radius θ (exp (2 * π * I * z)) < 1 := by
        by_contra hcon
        have h2 : radius θ (exp (2 * π * I * z)) = 1 := le_antisymm (T.radius_le_one _) (not_lt.1 hcon)
        simp only [hv, h2, Real.log_one, mul_zero] at hz
        linarith
      obtain ⟨s, hs, hst⟩ := hmem _ (exp_ne_zero _) h1
      obtain ⟨w, hw, rfl, -⟩ := R.exists_line_eq hD hs hst.symm
      exact ⟨w, by rw [hvG w hw] at hz; exact hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hw0 : w ∈ upper := hκ.trans hw
      exact ⟨R.line_im_pos (hS hw0), by rw [hvG w hw0]; exact hw⟩
  refine exists_lift_of_radius R hD hκh hab (Real.exp_pos _).le T.continuous_radius.continuousOn (fun t ht => T.radius_pos ht) (fun s hs => T.radius_image (hball s hs)) (fun t ht _ h1 => hmem t ht h1) (fun t ht => ?_) ?_ ?_
    (fun τ hτ => ?_) (fun τ hτ => ?_) hull
  · refine DiscMap.radius_of_notMem ?_
    rintro ⟨s, hs, rfl⟩
    exact absurd ht (mem_ball_zero_iff.1 (T.maps hs)).ne
  · have := (convex_halfSpace_im_gt κ).isPreconnected.image _ ((R.line_holo hS).continuousOn.mono fun w (hw : κ < w.im) => hκ.trans hw)
    exact hhi ▸ this
  · set w : ℂ := ((D * κ + 1 : ℝ) : ℂ) * I with hw
    have hwim : w.im = D * κ + 1 := by simp [hw]
    have hκw : κ < w.im := by rw [hwim]; nlinarith
    have hwu : w ∈ upper := hκ.trans hκw
    refine ⟨line Λ D w, R.line_im_pos (hS hwu), by have := hvG w hwu; simp only [hv] at this; rw [this]; exact hκw, lt_of_lt_of_le ?_ (T.le_line_im hD hwu)⟩
    rw [hwim, lt_div_iff₀ hD']
    linarith
  · obtain ⟨t, ht, hlt⟩ := land₁ τ hτ
    exact ⟨t, ht, hlt.mono_left (nhdsWithin_mono _ hsu)⟩
  · obtain ⟨t, ht, hlt⟩ := land₂ τ hτ
    exact ⟨t, ht, hlt.mono_left (nhdsWithin_mono _ hsu)⟩

/-- **Sides of a tree in the plane.** Finitely many sides `(a i, b i)`, at most one period long. Each contains the limits of the lift at the translates `(a (α i), b (α i)) + s i` and `(a (β i), b (β i)) + t i` of two sides, whose hull has length at least one period. Then the arcs above each side have width at most `56 D + 3`, a bound that depends on the
degree only. -/
theorem width_above_le_of_plane {ι : Type*} [Finite ι] {θ Λ : ℂ → ℂ} (T : DiscMap θ Λ) {D : ℕ} (hD : 0 < D) {a b s t : ι → ℝ} {α β : ι → ι} (hab : ∀ i, a i < b i) (hab' : ∀ i, b i ≤ a i + 1)
    (land₁ : ∀ i, ∀ τ ∈ Ioo (a (α i) + s i) (b (α i) + s i), ∃ x ∈ Ioo (a i) (b i), Tendsto (line Λ D) (𝓝[upper] (τ : ℂ)) (𝓝 (x : ℂ)))
    (land₂ : ∀ i, ∀ τ ∈ Ioo (a (β i) + t i) (b (β i) + t i), ∃ x ∈ Ioo (a i) (b i), Tendsto (line Λ D) (𝓝[upper] (τ : ℂ)) (𝓝 (x : ℂ)))
    (hull : ∀ i, 1 ≤ max (b (α i) + s i) (b (β i) + t i) - min (a (α i) + s i) (a (β i) + t i)) (i : ι) :
    width (above (1 / 2) (a i) (b i)) ≤ ENNReal.ofReal (56 * D + 3) := by
  have h := wave_lemma (κ := 1 / 2) (h := 1) (A := 7 * (D * 1)) (by norm_num) hab (fun i => exists_lift T hD (by norm_num) (by norm_num) (hab' i) (land₁ i) (land₂ i) (hull i)) i
  refine h.trans (le_of_eq ?_)
  have h2 : (ENNReal.ofReal (1 / 2))⁻¹ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [h2, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-! ### The disc map of a tree and its preimage -/

/-- The complement of `T ∋ 0` in the coordinate `1/z`, with the point `0` for infinity. -/
def outside (T : Set ℂ) : Set ℂ := {z | z = 0 ∨ z⁻¹ ∉ T}

lemma zero_mem_outside (T : Set ℂ) : (0 : ℂ) ∈ outside T := .inl rfl

lemma isOpen_outside {T : Set ℂ} (hT : IsCompact T) : IsOpen (outside T) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · obtain ⟨R, hR0, hR⟩ := hT.isBounded.subset_closedBall_lt 0 0
    filter_upwards [ball_mem_nhds (0 : ℂ) (inv_pos.2 hR0)] with w hw
    by_cases hw0 : w = 0
    · exact .inl hw0
    refine .inr fun h => ?_
    have h1 := mem_closedBall_zero_iff.1 (hR h)
    rw [norm_inv] at h1
    rw [mem_ball_zero_iff] at hw
    have h2 := (inv_le_comm₀ (norm_pos_iff.2 hw0) hR0).1 h1
    linarith
  · have h1 : z⁻¹ ∉ T := hz.resolve_left hz0
    filter_upwards [(continuousAt_inv₀ hz0).preimage_mem_nhds (hT.isClosed.isOpen_compl.mem_nhds h1)] with w hw using .inr hw

lemma isSimplyConnected_outside {T : Set ℂ} (hT : IsCompact T) (hTc : IsPreconnected T) (hfull : IsPreconnected Tᶜ) (h0 : (0 : ℂ) ∈ T) : IsSimplyConnected (outside T) := by
  have hinv0 : ∀ z ∈ Tᶜ, z ≠ 0 := fun z hz h => hz (h ▸ h0)
  have himg : outside T = insert 0 ((fun z : ℂ => z⁻¹) '' Tᶜ) := by
    ext z
    constructor
    · rintro (rfl | hz)
      · exact .inl rfl
      · exact .inr ⟨z⁻¹, hz, inv_inv z⟩
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact .inl rfl
      · exact .inr (by rwa [inv_inv])
  have hopen := isOpen_outside hT
  refine TauCeti.isSimplyConnected_of_filledHull_subset hopen ⟨⟨0, .inl rfl⟩, ?_⟩ fun z hz => ?_
  · have h1 : IsPreconnected ((fun z : ℂ => z⁻¹) '' Tᶜ) := hfull.image _ fun z hz => (continuousAt_inv₀ (hinv0 z hz)).continuousWithinAt
    have h2 : (0 : ℂ) ∈ closure ((fun z : ℂ => z⁻¹) '' Tᶜ) := by
      rw [mem_closure_iff_nhds]
      intro V hV
      have h3 : Tᶜ ∈ Bornology.cobounded ℂ := Bornology.isBounded_def.1 hT.isBounded
      obtain ⟨z, hz1, hz2⟩ := ((tendsto_inv₀_cobounded (α := ℂ)).eventually hV |>.and h3).exists
      exact ⟨z⁻¹, hz1, ⟨z, hz2, rfl⟩⟩
    rw [himg]
    exact h1.subset_closure (subset_insert _ _) (insert_subset h2 subset_closure)
  · -- a bounded hole would be a component of `T ∖ {0}` whose closure misses `0`
    by_contra hzo
    have hz0 : z ≠ 0 := fun h => hzo (.inl h)
    have hzT : z⁻¹ ∈ T := by_contra fun h => hzo (.inr h)
    rw [TauCeti.mem_filledHull_iff] at hz
    set C := connectedComponentIn (outside T)ᶜ z with hC
    obtain ⟨R, hR0, hR⟩ := hz.subset_closedBall_lt 0 0
    set r : ℝ := (2 * R)⁻¹ with hr
    have hr0 : 0 < r := by positivity
    have hrR : r < R⁻¹ := by rw [hr]; exact inv_strictAnti₀ hR0 (by linarith)
    set P : Set ℂ := {w | r < ‖w‖} with hP
    have hPo : IsOpen P := isOpen_lt continuous_const continuous_norm
    have hPc : closure P ⊆ {w | r ≤ ‖w‖} := closure_minimal (fun w (hw : r < ‖w‖) => hw.le) (isClosed_le continuous_const continuous_norm)
    have hPf : frontier P ⊆ {w | ‖w‖ ≤ r} := fun w hw => by
      have h1 : w ∉ P := by have := hw.2; rwa [hPo.interior_eq] at this
      exact (not_lt.1 (show ¬ r < ‖w‖ from h1) : ‖w‖ ≤ r)
    have hznorm : ∀ w : ℂ, w ≠ 0 → w⁻¹ ∈ C → r < ‖w‖ := fun w hw hwC => by
      have h1 := mem_closedBall_zero_iff.1 (hR hwC)
      rw [norm_inv] at h1
      exact hrR.trans_le ((inv_le_comm₀ (norm_pos_iff.2 hw) hR0).1 h1)
    have hzC : z ∈ C := mem_connectedComponentIn hzo
    have hzP : z⁻¹ ∈ P := hznorm _ (inv_ne_zero hz0) (by rwa [inv_inv])
    have hx : z⁻¹ ∈ T ∩ closure P := ⟨hzT, subset_closure hzP⟩
    set Q := connectedComponentIn (T ∩ closure P) z⁻¹ with hQ
    have hQs : Q ⊆ T ∩ closure P := connectedComponentIn_subset _ _
    have hQ0 : ∀ w ∈ Q, w ≠ 0 := fun w hw h => by
      have := hPc (hQs hw).2
      rw [h, mem_ofPred_eq, norm_zero] at this
      linarith
    have hQC : (fun w : ℂ => w⁻¹) '' Q ⊆ C := by
      refine (isPreconnected_connectedComponentIn.image _ fun w hw => (continuousAt_inv₀ (hQ0 w hw)).continuousWithinAt).subset_connectedComponentIn ⟨z⁻¹, mem_connectedComponentIn hx, inv_inv z⟩ ?_
      rintro _ ⟨w, hw, rfl⟩ (h | h)
      · exact inv_ne_zero (hQ0 w hw) h
      · rw [inv_inv] at h
        exact h (hQs hw).1
    have hT' := Quadratic.subset_of_component_disjoint_frontier hT hTc hPo hx (disjoint_left.2 fun w hw hwf => by
      have h1 := hznorm w (hQ0 w hw) (hQC ⟨w, hw, rfl⟩)
      have h2 : ‖w‖ ≤ r := hPf hwf
      linarith)
    have h1 : r < ‖(0 : ℂ)‖ := hT' h0
    rw [norm_zero] at h1
    linarith

/-- **The disc map of a tree and a larger one.** For compact connected full sets `T ⊆ T'` with `0 ∈ T`, not one point, there are conformal maps `k`, `k'` of the unit disc onto the complements of `T` and `T'` in the coordinate `1/z`, with `k 0 = k' 0 = 0`, and `θ` is the inclusion in these coordinates: `k ∘ θ = k'`. For a polynomial `f` one takes `T' = f⁻¹(T)`. -/
theorem exists_discMap_of_subset {T T' : Set ℂ} (hTT' : T ⊆ T') (hT : IsCompact T) (hT' : IsCompact T') (hTc : IsPreconnected T) (hTc' : IsPreconnected T') (hfull : IsPreconnected Tᶜ) (hfull' : IsPreconnected T'ᶜ)
    (h0 : (0 : ℂ) ∈ T) (hne : T.Nontrivial) :
    ∃ k k' θ Λ : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) ∧ BijOn k (ball 0 1) (outside T) ∧ k 0 = 0 ∧ DifferentiableOn ℂ k' (ball 0 1) ∧ BijOn k' (ball 0 1) (outside T') ∧ k' 0 = 0 ∧
      DiscMap θ Λ ∧ ∀ s ∈ ball (0 : ℂ) 1, k (θ s) = k' s := by
  have key : ∀ {S : Set ℂ}, IsCompact S → IsPreconnected S → IsPreconnected Sᶜ → (0 : ℂ) ∈ S → S.Nontrivial →
      ∃ F G : ℂ → ℂ, DifferentiableOn ℂ F (outside S) ∧ InjOn F (outside S) ∧ MapsTo F (outside S) (ball 0 1) ∧ F 0 = 0 ∧ DifferentiableOn ℂ G (ball 0 1) ∧ BijOn G (ball 0 1) (outside S) ∧ G 0 = 0 ∧ LeftInvOn G F (outside S) := by
    intro S h1 h2 h3 h4 h5
    have hu : outside S ≠ univ := by
      obtain ⟨w, hw, hw0⟩ := h5.exists_ne 0
      intro h
      rcases (h ▸ mem_univ w⁻¹ : w⁻¹ ∈ outside S) with h6 | h6
      · exact inv_ne_zero hw0 h6
      · exact h6 (by rwa [inv_inv])
    obtain ⟨F, hF, hFi, hFim, hF0, -, G, hG, hGm, hGl, hGr⟩ := Riem.riemann_mapping (isOpen_outside h1) (isSimplyConnected_outside h1 h2 h3 h4) hu (zero_mem_outside S)
    have hFm : MapsTo F (outside S) (ball 0 1) := fun z hz => hFim ▸ mem_image_of_mem F hz
    refine ⟨F, G, hF, hFi, hFm, hF0, hG, ⟨hGm, hGr.injOn, fun z hz => ⟨F z, hFm hz, hGl hz⟩⟩, ?_, hGl⟩
    have := hGl (zero_mem_outside S)
    rwa [hF0] at this
  obtain ⟨F, k, hF, hFi, hFm, hF0, hk, hkb, hk0, hkl⟩ := key hT hTc hfull h0 hne
  obtain ⟨-, k', -, -, -, -, hk', hkb', hk0', -⟩ := key hT' hTc' hfull' (hTT' h0) (hne.mono hTT')
  have hsub : outside T' ⊆ outside T := fun z hz => hz.imp_right fun h h' => h (hTT' h')
  have hm : MapsTo k' (ball 0 1) (outside T) := fun s hs => hsub (hkb'.mapsTo hs)
  obtain ⟨Λ, hΛ⟩ := exists_discMap (θ := F ∘ k') (hF.comp hk' hm) (hFi.comp hkb'.injOn hm) (hFm.comp hm) (by rw [Function.comp_apply, hk0', hF0])
  exact ⟨k, k', F ∘ k', Λ, hk, hkb, hk0, hk', hkb', hk0', hΛ, fun s hs => hkl (hm hs)⟩

end

end MLC.Waves

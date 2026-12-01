import Mlc.Foundations.FNewSlitBound
import Mlc.Research.QuasiInvariance
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Collars from a modulus bound for simply connected targets (register entry R59)

Let `φ : V → 𝔻` be a conformal bijection (holomorphic with nonvanishing derivative, with a
continuous inverse `ψ : 𝔻 → V`; a Riemann map of `V`), `E ⊆ V`, and `φ(z₀) = 0` for some
`z₀ ∈ E`. If the modulus of `V ∖ E` (the extremal width of the `C¹` loops of `V ∖ E` that separate
`E` from `ℂ ∖ V`) is at least `m₀ > 0`, then (`norm_le_of_modulus_ge`)

  `φ(E) ⊆ closedBall 0 ρ(m₀)`,  `ρ(m₀) = 1 - exp (-2π/m₀) < 1`,

so `E ⊆ ψ(closedBall 0 ρ(m₀))` (`subset_image_closedBall`): `ψ` is a collar chart of dilatation
`1` around `E`, with the explicit radius `ρ(m₀)` depending on `m₀` only.

The steps: (1) the modulus does not decrease under `φ` (`extWidth_le_disc`): a loop `γ` of
`V ∖ E` separating `E` from `ℂ ∖ V` lies in `ψ(closedBall 0 t)` for some `t < 1`, separates `E`
from the complement of the relatively compact `ψ(ball 0 s)`, `t < s < 1` (every point of
`V ∖ ψ(ball 0 s)` escapes to `ℂ ∖ V` avoiding `γ`: through the annulus `t < |u| < 1` and a short
segment to a boundary point of `V`), and the repository's `Separates.image` and
`extWidth_le_of_qcEmbedding` (conformal maps have dilatation `1`) transport it; (2) the
Grötzsch-type bound of `FNewSlitBound`.

The existence of the Riemann map (the data `φ, ψ`) is the Riemann mapping theorem, built by
another agent; here it is quantified over. Measurability of `φ` on all of `ℂ` is a normalization of
its values off `V`.
-/

namespace MLC.Foundations.New

open MeasureTheory ENNReal Set Real Metric MLC.Research

/-- A conformal bijection `φ : V → 𝔻` with inverse `ψ` (a Riemann map of `V`). -/
structure ConformalDiscChart (V : Set ℂ) (φ ψ : ℂ → ℂ) : Prop where
  isOpen : IsOpen V
  differentiableOn : DifferentiableOn ℂ φ V
  deriv_ne : ∀ z ∈ V, deriv φ z ≠ 0
  mapsTo : MapsTo φ V (ball 0 1)
  mapsTo_inv : MapsTo ψ (ball 0 1) V
  continuousOn_inv : ContinuousOn ψ (ball 0 1)
  left_inv : ∀ z ∈ V, ψ (φ z) = z
  right_inv : ∀ w ∈ ball (0 : ℂ) 1, φ (ψ w) = w
  measurable : Measurable φ

/-- Non-vacuity: the identity is a conformal disc chart of `𝔻`. -/
theorem conformalDiscChart_id : ConformalDiscChart (ball 0 1) id id where
  isOpen := isOpen_ball
  differentiableOn := differentiableOn_id
  deriv_ne z _ := by simp
  mapsTo := mapsTo_id _
  mapsTo_inv := mapsTo_id _
  continuousOn_inv := continuousOn_id
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  measurable := measurable_id

/-- Two points of the annulus `t < |u| < 1` are joined inside it. -/
theorem joinedIn_annulus {t : ℝ} (ht : 0 ≤ t) {u₁ u₂ : ℂ} (h₁ : t < ‖u₁‖) (h₁' : ‖u₁‖ < 1)
    (h₂ : t < ‖u₂‖) (h₂' : ‖u₂‖ < 1) : JoinedIn {u : ℂ | t < ‖u‖ ∧ ‖u‖ < 1} u₁ u₂ := by
  set P : Set (ℝ × ℝ) := Ioo t 1 ×ˢ univ
  have hconv : Convex ℝ P := (convex_Ioo t 1).prod convex_univ
  set F : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)
  have hF : Continuous F := by fun_prop
  have hmem : ∀ u : ℂ, t < ‖u‖ → ‖u‖ < 1 → u ∈ F '' P := fun u h h' =>
    ⟨(‖u‖, Complex.arg u), ⟨⟨h, h'⟩, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I u⟩
  have hpc : IsPathConnected (F '' P) :=
    (hconv.isPathConnected ⟨(‖u₁‖, 0), ⟨h₁, h₁'⟩, mem_univ _⟩).image hF
  have hsub : F '' P ⊆ {u : ℂ | t < ‖u‖ ∧ ‖u‖ < 1} := by
    rintro _ ⟨q, ⟨⟨hq1, hq2⟩, -⟩, rfl⟩
    have : ‖F q‖ = q.1 := by
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
        mul_one]
      exact abs_of_pos (ht.trans_lt hq1)
    simp only [mem_setOf_eq, this]
    exact ⟨hq1, hq2⟩
  exact (hpc.joinedIn _ (hmem _ h₁ h₁') _ (hmem _ h₂ h₂')).mono hsub

/-- **Escaping a separating loop.** If `F` avoids the loop `γ`, and `w` is joined in `F` to a
point outside `O`, then every path from a point of `K` to `w` meets `γ`. -/
theorem separates_meets_of_joinedIn {γ : ℝ → ℂ} {K O : Set ℂ} (hsep : Separates γ K O)
    {F : Set ℂ} (hF : ∀ x ∈ F, ∀ σ, γ σ ≠ x) {w x' : ℂ} (hw : JoinedIn F w x') (hx' : x' ∉ O)
    {z : ℂ} (hz : z ∈ K) {a b : ℝ} {p : ℝ → ℂ} (hab : a ≤ b) (hp : ContinuousOn p (Icc a b))
    (hpa : p a = z) (hpb : p b = w) : ∃ t ∈ Icc a b, ∃ σ, p t = γ σ := by
  by_contra hcon
  push_neg at hcon
  set f : ℝ → ℂ := fun τ => p (a + τ * (b - a)) with hfdef
  have hmaps : MapsTo (fun τ : ℝ => a + τ * (b - a)) (Icc 0 1) (Icc a b) := by
    intro τ hτ
    exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hf : ContinuousOn f (Icc 0 1) := hp.comp (by fun_prop) hmaps
  set P1 : Path z w := Path.ofLine hf (by simp [hfdef, hpa]) (by simp [hfdef, hpb])
  set Q := hw.somePath
  set P := P1.trans Q
  obtain ⟨t, ht, σ, hσ⟩ := hsep z hz x' hx' 0 1 P.extend zero_le_one
    P.continuous_extend.continuousOn P.extend_zero P.extend_one
  have hmem : P.extend t ∈ range P1 ∪ range Q := by
    rw [← Path.trans_range, ← Path.extend_range]; exact mem_range_self t
  rcases hmem with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
  · have hτ' : P1 τ = p (a + τ * (b - a)) := rfl
    exact hcon _ (hmaps τ.2) σ (by rw [← hτ', hτ, hσ])
  · exact hF _ (hw.somePath_mem τ) σ (by rw [← hσ, ← hτ])

namespace ConformalDiscChart

variable {V : Set ℂ} {φ ψ : ℂ → ℂ} (h : ConformalDiscChart V φ ψ)
include h

theorem injOn : InjOn φ V := fun z hz w hw hzw => by
  rw [← h.left_inv z hz, hzw, h.left_inv w hw]

theorem continuousOn : ContinuousOn φ V := h.differentiableOn.continuousOn

/-- `V` is a proper subset of `ℂ` (Liouville). -/
theorem exists_not_mem : ∃ x, x ∉ V := by
  by_contra hcon
  push_neg at hcon
  have hd : Differentiable ℂ φ := fun z =>
    h.differentiableOn.differentiableAt (h.isOpen.mem_nhds (hcon z))
  have hb : Bornology.IsBounded (range φ) := (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset
    (by rintro _ ⟨z, rfl⟩; exact h.mapsTo (hcon z))
  have := hd.apply_eq_apply_of_bounded hb 0 1
  have h01 : (0 : ℂ) = 1 := by rw [← h.left_inv 0 (hcon 0), this, h.left_inv 1 (hcon 1)]
  exact zero_ne_one h01

/-- The closed sub-discs `ψ(closedBall 0 t)`, `t < 1`. -/
theorem isCompact_image_closedBall {t : ℝ} (ht : t < 1) : IsCompact (ψ '' closedBall 0 t) :=
  (isCompact_closedBall 0 t).image_of_continuousOn
    (h.continuousOn_inv.mono (closedBall_subset_ball ht))

theorem mem_image_closedBall_iff {t : ℝ} (ht : t < 1) {y : ℂ} (hy : y ∈ V) :
    y ∈ ψ '' closedBall 0 t ↔ ‖φ y‖ ≤ t := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [h.right_inv u (closedBall_subset_ball ht hu)]
    exact mem_closedBall_zero_iff.1 hu
  · intro hn
    exact ⟨φ y, mem_closedBall_zero_iff.2 hn, h.left_inv y hy⟩

theorem image_closedBall_subset {t : ℝ} (ht : t < 1) : ψ '' closedBall 0 t ⊆ V :=
  image_subset_iff.2 fun _ hu => h.mapsTo_inv (closedBall_subset_ball ht hu)

/-- **Escape to the boundary.** A point `y ∈ V` with `|φ y| > t` is joined to a point outside `V`
by a path avoiding `ψ(closedBall 0 t)`. -/
theorem exists_joinedIn_escape {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) {y : ℂ} (hy : y ∈ V)
    (hyt : t < ‖φ y‖) : ∃ x', x' ∉ V ∧ JoinedIn (ψ '' closedBall 0 t)ᶜ y x' := by
  set C := ψ '' closedBall 0 t
  have hC := h.isCompact_image_closedBall ht
  obtain ⟨x, hx⟩ : (frontier V).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨ψ 0, h.mapsTo_inv (mem_ball_self one_pos)⟩,
      fun hV => by obtain ⟨x, hx⟩ := h.exists_not_mem; exact hx (hV ▸ mem_univ x)⟩
  have hxV : x ∉ V := fun hxV => (h.isOpen.frontier_eq ▸ hx).2 hxV
  have hxC : x ∉ C := fun hxC => hxV (h.image_closedBall_subset ht hxC)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl x hxC
  obtain ⟨v, hvV, hvx⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hx) δ hδ
  have hvball : v ∈ ball x δ := by rw [mem_ball, dist_comm]; exact hvx
  have hvC : v ∉ C := hball hvball
  have hvt : t < ‖φ v‖ := by
    by_contra hle; exact hvC ((h.mem_image_closedBall_iff ht hvV).2 (not_lt.1 hle))
  have hy1 : ‖φ y‖ < 1 := mem_ball_zero_iff.1 (h.mapsTo hy)
  have hv1 : ‖φ v‖ < 1 := mem_ball_zero_iff.1 (h.mapsTo hvV)
  have hann := joinedIn_annulus ht0 hyt hy1 hvt hv1
  have hannψ := hann.map_continuousOn (f := ψ)
    (h.continuousOn_inv.mono fun u hu => mem_ball_zero_iff.2 hu.2)
  rw [h.left_inv y hy, h.left_inv v hvV] at hannψ
  have hsub : ψ '' {u : ℂ | t < ‖u‖ ∧ ‖u‖ < 1} ⊆ Cᶜ := by
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', he⟩
    have h1 : φ (ψ u') = u' := h.right_inv u' (closedBall_subset_ball ht hu')
    have h2 : φ (ψ u) = u := h.right_inv u (mem_ball_zero_iff.2 hu.2)
    rw [he] at h1
    rw [h1] at h2
    have := mem_closedBall_zero_iff.1 hu'
    rw [h2] at this
    linarith [hu.1]
  have hseg : JoinedIn (ball x δ) v x :=
    (convex_ball x δ).isPathConnected ⟨x, mem_ball_self hδ⟩ |>.joinedIn v hvball x
      (mem_ball_self hδ)
  exact ⟨x, hxV, (hannψ.mono hsub).trans (hseg.mono hball)⟩

/-- A loop of `V` lies in some `ψ(closedBall 0 t)`, `0 ≤ t < 1`. -/
theorem exists_bound_loop {γ : ℝ → ℂ} (hγ : IsLoop γ) (hγV : ∀ σ, γ σ ∈ V) :
    ∃ t, 0 ≤ t ∧ t < 1 ∧ ∀ σ, ‖φ (γ σ)‖ ≤ t := by
  have hc : ContinuousOn (fun σ => ‖φ (γ σ)‖) (Icc 0 1) :=
    (h.continuousOn.comp hγ.continuous.continuousOn fun σ _ => hγV σ).norm
  obtain ⟨σ₀, -, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hc
  refine ⟨‖φ (γ σ₀)‖, norm_nonneg _, mem_ball_zero_iff.1 (h.mapsTo (hγV σ₀)), fun σ => ?_⟩
  obtain ⟨σ', hσ', he⟩ := hγ.exists_mem_Icc σ
  rw [← he]
  exact hmax hσ'

/-- **The image of a separating loop separates.** -/
theorem separates_map {E : Set ℂ} (hE : E ⊆ V) {γ : ℝ → ℂ} (hγ : IsLoop γ)
    (hγA : ∀ σ, γ σ ∈ V \ E) (hsep : Separates γ E V) :
    Separates (φ ∘ γ) (φ '' E) (ball 0 1) := by
  obtain ⟨t, ht0, ht1, hbd⟩ := h.exists_bound_loop hγ fun σ => (hγA σ).1
  set C := ψ '' closedBall 0 t
  have hγC : ∀ x ∈ Cᶜ, ∀ σ, γ σ ≠ x := fun x hx σ he =>
    hx (he ▸ (h.mem_image_closedBall_iff ht1 (hγA σ).1).2 (hbd σ))
  set s := (1 + t) / 2
  have hts : t < s := by simp only [s]; linarith
  have hs1 : s < 1 := by simp only [s]; linarith
  set O := ψ '' ball 0 s
  -- `E` lies in `O`
  have hEO : E ⊆ O := by
    intro e he
    by_contra hneg
    have het : t < ‖φ e‖ := by
      by_contra hle
      exact hneg ⟨φ e, mem_ball_zero_iff.2 (lt_of_le_of_lt (not_lt.1 hle) hts),
        h.left_inv e (hE he)⟩
    obtain ⟨x', hx', hj⟩ := h.exists_joinedIn_escape ht0 ht1 (hE he) het
    obtain ⟨τ, -, σ, hσ⟩ := separates_meets_of_joinedIn hsep hγC hj hx' he (a := 0) (b := 0)
      (p := fun _ => e) le_rfl continuousOn_const rfl rfl
    exact (hγA σ).2 (hσ ▸ he)
  -- `γ` separates `E` from the complement of `O`
  have hsepO : Separates γ E O := by
    intro z hz w hw a b p hab hp hpa hpb
    by_cases hwV : w ∈ V
    · have hwt : t < ‖φ w‖ := by
        by_contra hle
        exact hw ⟨φ w, mem_ball_zero_iff.2 (lt_of_le_of_lt (not_lt.1 hle) hts),
          h.left_inv w hwV⟩
      obtain ⟨x', hx', hj⟩ := h.exists_joinedIn_escape ht0 ht1 hwV hwt
      exact separates_meets_of_joinedIn hsep hγC hj hx' hz hab hp hpa hpb
    · exact hsep z hz w hwV a b p hab hp hpa hpb
  have hclos : closure O ⊆ ψ '' closedBall 0 s :=
    closure_minimal (image_mono ball_subset_closedBall) (h.isCompact_image_closedBall hs1).isClosed
  have hclosV : closure O ⊆ V := hclos.trans (h.image_closedBall_subset hs1)
  have himg : φ '' O = ball 0 s := by
    ext u
    constructor
    · rintro ⟨_, ⟨u', hu', rfl⟩, rfl⟩
      rwa [h.right_inv u' (ball_subset_ball hs1.le hu')]
    · intro hu
      exact ⟨ψ u, ⟨u, hu, rfl⟩, h.right_inv u (ball_subset_ball hs1.le hu)⟩
  have hmap := hsepO.image hEO (h.continuousOn.mono hclosV) (h.injOn.mono hclosV)
    ((h.isCompact_image_closedBall hs1).of_isClosed_subset isClosed_closure hclos)
    (himg ▸ isOpen_ball)
  rw [himg] at hmap
  exact hmap.mono subset_rfl (ball_subset_ball hs1.le)

/-- **The modulus does not decrease under the Riemann map.** -/
theorem extWidth_le_disc {E : Set ℂ} (hE : E ⊆ V) :
    extWidth volume (loopFamily (V \ E) E V) ≤
      extWidth volume (loopFamily (ball 0 1 \ φ '' E) (φ '' E) (ball 0 1)) := by
  have hq := QcEmbedding.of_holomorphic h.isOpen h.differentiableOn h.injOn h.deriv_ne
  have := extWidth_le_of_qcEmbedding hq one_pos h.measurable
    (ΓX := loopFamily (V \ E) E V)
    (ΓY := loopFamily (ball 0 1 \ φ '' E) (φ '' E) (ball 0 1))
    (fun μ hμ => by
      obtain ⟨γ, hγ, hA, -, rfl⟩ := hμ
      exact loopMeasure_compl_eq_zero hγ h.isOpen.measurableSet fun t => (hA t).1)
    (fun μ hμ => by
      obtain ⟨γ, hγ, hA, hsep, rfl⟩ := hμ
      refine ⟨loopMeasure (φ ∘ γ), ⟨φ ∘ γ, hγ.comp_contDiffOn hq.contDiffOn fun t => (hA t).1,
        fun t => ⟨h.mapsTo (hA t).1, ?_⟩, h.separates_map hE hγ hA hsep, rfl⟩,
        loopMeasure_comp_le hq.isOpen hq.contDiffOn h.measurable hγ fun t => (hA t).1⟩
      rintro ⟨e, he, hee⟩
      exact (hA t).2 (h.injOn (hE he) (hA t).1 hee ▸ he))
  rwa [ENNReal.ofReal_one, one_mul] at this

/-- **Register entry R59: collar from a modulus bound.** If `φ : V → 𝔻` is a conformal bijection
with `φ z₀ = 0`, `z₀ ∈ E ⊆ V`, and `mod(V ∖ E) ≥ m₀ > 0`, then `|φ z| ≤ 1 - exp(-2π/m₀)` on `E`. -/
theorem norm_le_of_modulus_ge {E : Set ℂ} (hE : E ⊆ V) {z₀ : ℂ} (hz₀ : z₀ ∈ E)
    (hφz₀ : φ z₀ = 0) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hmod : ENNReal.ofReal m₀ ≤ extWidth volume (loopFamily (V \ E) E V)) :
    ∀ z ∈ E, ‖φ z‖ ≤ 1 - Real.exp (-(2 * π / m₀)) := by
  intro z hz
  exact norm_le_of_extWidth_ge (A := ball 0 1 \ φ '' E) (K := φ '' E) diff_subset ⟨z₀, hz₀, hφz₀⟩
    (image_subset_iff.2 fun e he => h.mapsTo (hE he)) hm₀ (hmod.trans (h.extWidth_le_disc hE))
    (φ z) ⟨z, hz, rfl⟩

/-- **The collar.** Under the hypotheses of `norm_le_of_modulus_ge`,
`E ⊆ ψ(closedBall 0 ρ(m₀))` with `ρ(m₀) = 1 - exp(-2π/m₀) < 1`. -/
theorem subset_image_closedBall {E : Set ℂ} (hE : E ⊆ V) {z₀ : ℂ} (hz₀ : z₀ ∈ E)
    (hφz₀ : φ z₀ = 0) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hmod : ENNReal.ofReal m₀ ≤ extWidth volume (loopFamily (V \ E) E V)) :
    E ⊆ ψ '' closedBall 0 (1 - Real.exp (-(2 * π / m₀))) := fun z hz =>
  ⟨φ z, mem_closedBall_zero_iff.2 (h.norm_le_of_modulus_ge hE hz₀ hφz₀ hm₀ hmod z hz),
    h.left_inv z (hE hz)⟩

end ConformalDiscChart

/-- Non-vacuity of the whole statement: for `V = 𝔻`, `φ = ψ = id` and `E` the closed disc of
radius `ρ ∈ (0,1)`, the hypotheses hold with `m₀ = log (1/ρ) / 2π`. -/
theorem collar_example {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    closedBall (0 : ℂ) ρ ⊆
      id '' closedBall 0 (1 - Real.exp (-(2 * π / (Real.log (1 / ρ) / (2 * π))))) :=
  conformalDiscChart_id.subset_image_closedBall (closedBall_subset_ball hρ1)
    (mem_closedBall_self hρ.le) rfl
    (div_pos (Real.log_pos (by rw [lt_div_iff₀ hρ]; linarith)) (by positivity))
    (extWidth_round_example hρ hρ1)

end MLC.Foundations.New

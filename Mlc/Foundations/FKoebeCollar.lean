import Mlc.Foundations.FKoebeDistortion
import Mlc.Research.Collar

/-!
# Koebe estimates for a conformal map of the disc, and collars

Let `ψ` be a conformal bijection of the unit disc onto a domain `V` (holomorphic and injective on
`𝔻` with `ψ(𝔻) = V`; the Riemann mapping theorem provides one for every simply connected
`V ≠ ℂ`, and the statements here quantify over it). With `c = ψ(0)` and the conformal radius
`a = |ψ'(0)| > 0`:

* **Theorem `ball_subset_of_conformal`** (Koebe): `B(c, a/4) ⊆ V`.
* **Theorem `image_closedBall_subset`** (growth): `ψ(B̄(0, ρ)) ⊆ B̄(c, a ρ/(1 - ρ)²)` for `ρ < 1`.
* **Theorem `isCollar_of_conformal`**: if `E ⊆ ψ(B̄(0, ρ))`, then for every `ρ < R < 1` the set `E`
  has a collar of dilatation `1` and modulus `log(R/ρ)/2π` in `V` (the repository's
  `MLC.Research.IsCollar`, with the chart `ψ` itself), hence
  (`modulus_ge_of_conformal`) the loop width of `V ∖ E` is at least `log(R/ρ)/2π`.
* **Theorem `isCollar_round_of_conformal`** (a *round* collar, with explicit constants): if
  `E ⊆ ψ(B̄(0, ρ))` and `ρ/(1 - ρ)² < 1/4` (that is `ρ < 3 - 2√2`), then `E` lies in the round disc
  `B̄(c, aρ/(1 - ρ)²)` and the concentric disc of every radius `R₂ < a/4` lies in `V`: a collar of
  dilatation `1` (the identity chart) and modulus `log(R₂ (1 - ρ)²/(a ρ))/2π`, which tends to
  `log((1 - ρ)²/(4ρ))/2π` as `R₂ → a/4`.

These are the conformal-geometry parts of register entry R59 (a collar of a full continuum in a
simply connected domain); the bound `ρ ≤ ρ(m₀)` in terms of the modulus `m₀` of `V ∖ E` needs the
Grötzsch extremal problem and is not proved here.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology MeasureTheory

variable {ψ : ℂ → ℂ}

/-- The normalization `(ψ - ψ(0))/ψ'(0)` of a univalent map of the disc is of class `S`. -/
lemma isSchlicht_normalize_disc (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) : IsSchlicht fun z => (ψ z - ψ 0) / deriv ψ 0 := by
  simpa using isSchlicht_normalize (c := 0) one_pos hψ hinj

/-- **Koebe's theorem for a conformal map of the disc**: `B(ψ(0), |ψ'(0)|/4) ⊆ ψ(𝔻)`. -/
theorem ball_subset_of_conformal (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) : ball (ψ 0) (‖deriv ψ 0‖ / 4) ⊆ ψ '' ball 0 1 := by
  simpa using ball_subset_image (c := 0) one_pos hψ hinj

/-- **The growth theorem for a conformal map of the disc**:
`ψ(B̄(0, ρ)) ⊆ B̄(ψ(0), |ψ'(0)| ρ/(1 - ρ)²)`. -/
theorem image_closedBall_subset (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) {ρ : ℝ} (hρ1 : ρ < 1) :
    ψ '' closedBall 0 ρ ⊆ closedBall (ψ 0) (‖deriv ψ 0‖ * ρ / (1 - ρ) ^ 2) := by
  have hS := isSchlicht_normalize_disc hψ hinj
  have hd : deriv ψ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self one_pos)
  rintro _ ⟨z, hz, rfl⟩
  have hzn : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.1 hz
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hzn.trans_lt hρ1)
  have h := norm_le hS hzb
  simp only at h
  rw [norm_div] at h
  have hz1 : ‖z‖ < 1 := hzn.trans_lt hρ1
  have hmono : ‖z‖ / (1 - ‖z‖) ^ 2 ≤ ρ / (1 - ρ) ^ 2 := by
    have h1 : 0 < 1 - ρ := by linarith
    have h2 : (1 - ρ) ^ 2 ≤ (1 - ‖z‖) ^ 2 := by
      apply pow_le_pow_left₀ h1.le
      linarith
    calc ‖z‖ / (1 - ‖z‖) ^ 2 ≤ ρ / (1 - ‖z‖) ^ 2 := by gcongr
      _ ≤ ρ / (1 - ρ) ^ 2 := by
        apply div_le_div_of_nonneg_left (norm_nonneg z |>.trans hzn) (by positivity) h2
  rw [mem_closedBall, dist_eq_norm]
  have hpos : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 hd
  rw [div_le_iff₀ hpos] at h
  calc ‖ψ z - ψ 0‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 * ‖deriv ψ 0‖ := h
    _ ≤ ρ / (1 - ρ) ^ 2 * ‖deriv ψ 0‖ := by gcongr
    _ = ‖deriv ψ 0‖ * ρ / (1 - ρ) ^ 2 := by ring

/-- **A conformal map of the disc gives collars**: if `E ⊆ ψ(B̄(0, ρ))`, then `E` has a collar of
dilatation `1` and modulus `log(R/ρ)/2π` in `V = ψ(𝔻)` for every `ρ < R < 1`. -/
theorem isCollar_of_conformal (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) {V E : Set ℂ} (hV : ψ '' ball 0 1 = V) {ρ R : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) (hR1 : R < 1) (hE : E ⊆ ψ '' closedBall 0 ρ) :
    MLC.Research.IsCollar E V 1 ρ R := by
  classical
  set ψ' : ℂ → ℂ := (ball (0 : ℂ) 1).piecewise ψ fun _ => 0 with hψ'
  have heq : EqOn ψ' ψ (ball 0 1) := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hd' : DifferentiableOn ℂ ψ' (ball 0 1) := hψ.congr heq
  have hinj' : InjOn ψ' (ball 0 1) := hinj.congr heq.symm
  have hm : Measurable ψ' :=
    ContinuousOn.measurable_piecewise hψ.continuousOn continuousOn_const measurableSet_ball
  have hsub : ∀ s : ℝ, s < 1 → closedBall (0 : ℂ) s ⊆ ball 0 1 := fun s hs =>
    closedBall_subset_ball hs
  refine ⟨one_pos, hρ, hρR, ball 0 1, ψ', 0, qcEmbedding_of_injOn isOpen_ball hd' hinj', hm,
    hsub R hR1, ?_, ?_⟩
  · rw [(heq.mono (hsub ρ (hρR.trans hR1))).image_eq]
    exact hE
  · rw [(heq.mono (hsub R hR1)).image_eq, ← hV]
    exact image_mono (hsub R hR1)

/-- **The modulus of `V ∖ E` from a conformal map**: if `E ⊆ ψ(B̄(0, ρ))`, the loop width of
`V ∖ E` is at least `log(R/ρ)/2π` for every `ρ < R < 1`. -/
theorem modulus_ge_of_conformal (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) {V E : Set ℂ} (hV : ψ '' ball 0 1 = V) {ρ R : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) (hR1 : R < 1) (hE : E ⊆ ψ '' closedBall 0 ρ) :
    ENNReal.ofReal (Real.log (R / ρ) / (2 * Real.pi)) ≤
      MLC.Research.extWidth volume (MLC.Research.loopFamily (V \ E) E V) := by
  have h := (isCollar_of_conformal hψ hinj hV hρ hρR hR1 hE).ofReal_le_extWidth
  simpa using h

/-- **A round collar from Koebe's theorems**, with explicit constants: if `E ⊆ ψ(B̄(0, ρ))` with
`ρ/(1 - ρ)² < 1/4`, then for `a = |ψ'(0)|` and every `R₂` with `aρ/(1 - ρ)² < R₂ < a/4` the
identity chart is a collar of `E` in `V`: `E ⊆ B̄(ψ(0), aρ/(1 - ρ)²)` and `B̄(ψ(0), R₂) ⊆ V`. -/
theorem isCollar_round_of_conformal (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) {V E : Set ℂ} (hV : ψ '' ball 0 1 = V) {ρ R₂ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hE : E ⊆ ψ '' closedBall 0 ρ)
    (h₁ : ‖deriv ψ 0‖ * ρ / (1 - ρ) ^ 2 < R₂) (h₂ : R₂ < ‖deriv ψ 0‖ / 4) :
    MLC.Research.IsCollar E V 1 (‖deriv ψ 0‖ * ρ / (1 - ρ) ^ 2) R₂ := by
  have hd : deriv ψ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self one_pos)
  have hpos : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 hd
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨one_pos, by positivity, h₁, ball (ψ 0) (‖deriv ψ 0‖ / 4), id, ψ 0,
    qcEmbedding_of_injOn isOpen_ball differentiableOn_id (injOn_id _), measurable_id,
    closedBall_subset_ball h₂, ?_, ?_⟩
  · rw [image_id]
    exact hE.trans (image_closedBall_subset hψ hinj hρ1)
  · rw [image_id, ← hV]
    exact (closedBall_subset_ball h₂).trans (ball_subset_of_conformal hψ hinj)

/-- The round collar exists as soon as `ρ/(1 - ρ)² < 1/4`. -/
theorem exists_round_collar_of_conformal (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) {V E : Set ℂ} (hV : ψ '' ball 0 1 = V) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hρq : ρ / (1 - ρ) ^ 2 < 1 / 4) (hE : E ⊆ ψ '' closedBall 0 ρ) :
    ∃ R₂, MLC.Research.IsCollar E V 1 (‖deriv ψ 0‖ * ρ / (1 - ρ) ^ 2) R₂ := by
  have hd : deriv ψ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self one_pos)
  have hpos : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 hd
  have hlt : ‖deriv ψ 0‖ * ρ / (1 - ρ) ^ 2 < ‖deriv ψ 0‖ / 4 := by
    rw [mul_div_assoc]
    calc ‖deriv ψ 0‖ * (ρ / (1 - ρ) ^ 2) < ‖deriv ψ 0‖ * (1 / 4) :=
          mul_lt_mul_of_pos_left hρq hpos
      _ = ‖deriv ψ 0‖ / 4 := by ring
  obtain ⟨R₂, h₁, h₂⟩ := exists_between hlt
  exact ⟨R₂, isCollar_round_of_conformal hψ hinj hV hρ hρ1 hE h₁ h₂⟩

end MLC.Foundations.Koebe

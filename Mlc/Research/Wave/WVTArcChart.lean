import Mlc.Research.Wave.WVTChart
/-!
# A chart from any arc in the hull (no chord estimate)

`WVTChart.lean` builds a `VirtualPhaseParameter` from paths in the hulls that satisfy the chord
estimate `t ≤ λ · dist (arc t, arc 0)`.  This module removes the chord estimate: a chart exists as soon
as the `n`-th hull contains a path `γ n : [0, 1] → ℂ` that leaves the origin and never returns to it,
and the closure of the `n`-th piece lies within `Λ · dist (γ n 1, γ n 0)` of `c`, with `Λ` independent
of `n`.  The constant of the chart is `max 2 Λ`.

The construction, for one path `γ` with `γ 0 = o` and `γ s ≠ o` for `0 < s ≤ 1`, with
`f s = dist (γ s) o`:

* `fut γ s` is the minimum of `f` over `[s, 1]` (the future minimum): continuous, non-decreasing, `0` at
  `0`, positive on `(0, 1]`, and at most `f`;
* `Hfun γ s = fut γ s * (1 + s)` is a strictly increasing continuous bijection from `[0, 1]` onto
  `[0, 2 f 1]`, so it has a continuous inverse `σ` (`exists_continuous_right_inverse`);
* `fut γ (σ y) = y / (1 + σ y) ≥ y / 2`, hence `dist (γ (σ y), o) ≥ y / 2`
  (`half_le_dist_of_right_inverse`);
* the chart `z ↦ γ (σ (min (dist z c) (2 f 1)))` satisfies the estimate with `Cd = max 2 Λ`.

This shows that the chart carries nothing beyond the comparison of radii (`VirtualPhaseParameter.radius_le`
is the converse), under the single geometric hypothesis that every hull contains a path from its origin
that reaches a point at distance at least a fixed fraction of the radius of the piece.  Whether the
hulls of virtual Julia sets contain such paths is node `VT.3.2.5` of the tree; nothing here constructs
a path.
-/

namespace MLC.Research.WVT

open Set Metric Topology

noncomputable section

section ArcCore

variable {γ : ℝ → ℂ}

/-- The future minimum of the distance to the origin of the path: the minimum of
`dist (γ t, γ 0)` over `t ∈ [s, 1]`, written as a minimum over `u ∈ [0, 1]` of `dist (γ (max s u), γ 0)`. -/
def fut (γ : ℝ → ℂ) (s : ℝ) : ℝ :=
  sInf ((fun u => dist (γ (max s u)) (γ 0)) '' Icc (0 : ℝ) 1)

theorem bddBelow_fut (s : ℝ) :
    BddBelow ((fun u => dist (γ (max s u)) (γ 0)) '' Icc (0 : ℝ) 1) :=
  ⟨0, by rintro _ ⟨u, -, rfl⟩; exact dist_nonneg⟩

theorem fut_nonneg (s : ℝ) : 0 ≤ fut γ s :=
  Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact dist_nonneg)

theorem continuous_fut (hγ : Continuous γ) : Continuous (fut γ) :=
  IsCompact.continuous_sInf (f := fun s u => dist (γ (max s u)) (γ 0)) isCompact_Icc
    (Continuous.dist (hγ.comp (continuous_fst.max continuous_snd)) continuous_const)

theorem fut_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : fut γ s ≤ dist (γ s) (γ 0) :=
  csInf_le (bddBelow_fut s) ⟨s, hs, by simp⟩

theorem fut_mono {s s' : ℝ} (hs : 0 ≤ s) (hss' : s ≤ s') (hs' : s' ≤ 1) : fut γ s ≤ fut γ s' := by
  unfold fut
  refine le_csInf ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  refine csInf_le (bddBelow_fut s)
    ⟨max s' u, ⟨le_max_of_le_left (hs.trans hss'), max_le hs' hu.2⟩, ?_⟩
  simp only
  rw [max_eq_right (le_max_of_le_left hss')]

theorem fut_zero : fut γ 0 = 0 :=
  le_antisymm ((fut_le ⟨le_rfl, zero_le_one⟩).trans (by simp)) (fut_nonneg 0)

theorem fut_one : fut γ 1 = dist (γ 1) (γ 0) := by
  refine le_antisymm (fut_le ⟨zero_le_one, le_rfl⟩) ?_
  unfold fut
  refine le_csInf ((Set.nonempty_Icc.2 zero_le_one).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  simp only
  rw [max_eq_left hu.2]

theorem fut_pos (hγ : Continuous γ) (hne : ∀ s, 0 < s → s ≤ 1 → γ s ≠ γ 0) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) : 0 < fut γ s := by
  have hcpt : IsCompact ((fun u => dist (γ (max s u)) (γ 0)) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image
      (Continuous.dist (hγ.comp (continuous_const.max continuous_id)) continuous_const)
  obtain ⟨u, hu, hmin⟩ := hcpt.sInf_mem ((Set.nonempty_Icc.2 zero_le_one).image _)
  have hpos : 0 < dist (γ (max s u)) (γ 0) :=
    dist_pos.2 (hne _ (lt_of_lt_of_le hs0 (le_max_left _ _)) (max_le hs1 hu.2))
  have : fut γ s = dist (γ (max s u)) (γ 0) := hmin.symm
  rw [this]
  exact hpos

/-- `H s = fut s * (1 + s)`. -/
def Hfun (γ : ℝ → ℂ) (s : ℝ) : ℝ := fut γ s * (1 + s)

theorem continuous_Hfun (hγ : Continuous γ) : Continuous (Hfun γ) :=
  (continuous_fut hγ).mul (continuous_const.add continuous_id)

theorem Hfun_zero : Hfun γ 0 = 0 := by simp [Hfun, fut_zero]

theorem Hfun_one : Hfun γ 1 = 2 * dist (γ 1) (γ 0) := by
  simp only [Hfun, fut_one]
  ring

theorem Hfun_strictMonoOn (hγ : Continuous γ) (hne : ∀ s, 0 < s → s ≤ 1 → γ s ≠ γ 0) :
    StrictMonoOn (Hfun γ) (Icc 0 1) := by
  intro s hs s' hs' hlt
  have h1 := fut_mono (γ := γ) hs.1 hlt.le hs'.2
  have h2 := fut_pos hγ hne (lt_of_le_of_lt hs.1 hlt) hs'.2
  unfold Hfun
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0, fut_zero]
    simp only [zero_mul]
    exact mul_pos h2 (by linarith [hs'.1])
  · have h3 := fut_pos hγ hne h0 hs.2
    nlinarith [mul_pos h3 (sub_pos.2 hlt), mul_nonneg (sub_nonneg.2 h1) (by linarith [hs'.1] : 0 ≤ 1 + s')]

/-- **A continuous right inverse of `H`.** There is a continuous `σ` with values in `[0, 1]` such that
`H (σ y) = y` for every `y ∈ [0, H 1]`. -/
theorem exists_continuous_right_inverse (hγ : Continuous γ)
    (hne : ∀ s, 0 < s → s ≤ 1 → γ s ≠ γ 0) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ y, σ y ∈ Icc (0 : ℝ) 1) ∧
      ∀ y ∈ Icc (0 : ℝ) (Hfun γ 1), Hfun γ (σ y) = y := by
  have hmono := Hfun_strictMonoOn hγ hne
  have hT : (0 : ℝ) ≤ Hfun γ 1 := by
    rw [← Hfun_zero (γ := γ)]
    exact hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hmaps : MapsTo (Hfun γ) (Icc 0 1) (Icc 0 (Hfun γ 1)) := fun s hs =>
    ⟨by
      rw [← Hfun_zero (γ := γ)]
      exact hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1,
     hmono.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2⟩
  let Hs : Icc (0 : ℝ) 1 → Icc (0 : ℝ) (Hfun γ 1) := hmaps.restrict _ _ _
  have hHs : StrictMono Hs := fun a b hab => hmono a.2 b.2 hab
  have hsurj : Function.Surjective Hs := by
    intro p
    have hp : p.1 ∈ Icc (Hfun γ 0) (Hfun γ 1) := by
      rw [Hfun_zero]
      exact p.2
    obtain ⟨s, hs, hsp⟩ := intermediate_value_Icc zero_le_one (continuous_Hfun hγ).continuousOn hp
    exact ⟨⟨s, hs⟩, Subtype.ext hsp⟩
  let e := StrictMono.orderIsoOfSurjective Hs hHs hsurj
  refine ⟨fun y => (e.symm (Set.projIcc 0 (Hfun γ 1) hT y)).1, ?_, fun y => (e.symm _).2, ?_⟩
  · exact continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_projIcc (h := hT)))
  · intro y hy
    have h1 : Hs (e.symm ⟨y, hy⟩) = ⟨y, hy⟩ := e.apply_symm_apply _
    have h2 : Hfun γ (e.symm ⟨y, hy⟩).1 = y := congrArg Subtype.val h1
    show Hfun γ (e.symm (Set.projIcc 0 (Hfun γ 1) hT y)).1 = y
    rw [Set.projIcc_of_mem hT hy]
    exact h2

/-- **The lower bound `dist (γ (σ y), γ 0) ≥ y / 2`.** -/
theorem half_le_dist_of_right_inverse {σ : ℝ → ℝ}
    (hσ : ∀ y, σ y ∈ Icc (0 : ℝ) 1) (hH : ∀ y ∈ Icc (0 : ℝ) (Hfun γ 1), Hfun γ (σ y) = y) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) (Hfun γ 1)) : y / 2 ≤ dist (γ (σ y)) (γ 0) := by
  have h1 := fut_le (γ := γ) (hσ y)
  have h2 := hH y hy
  have h3 := fut_nonneg (γ := γ) (σ y)
  have hs := hσ y
  unfold Hfun at h2
  nlinarith [hs.2]

end ArcCore

/-- **A chart from any path in each hull.** Suppose that for every `n` the hull contains a path
`γ n` (on `[0, 1]`, continuous on the line) from the origin of the hull that never returns to it,
and every point of the closure of the `n`-th piece is within `Λ * dist (γ n 1, γ n 0)` of `c`. Then
there is a `VirtualPhaseParameter`, with constant `max 2 Λ`. -/
theorem VirtualPhaseParameter.nonempty_of_arcs {c : ℂ} {V : VirtualJuliaNest c}
    {D : ConnectedNest MLC.Quadratic.MandelbrotSet c} {Λ : ℝ} (hΛ : 0 < Λ) (γ : ℕ → ℝ → ℂ)
    (hγ : ∀ n, Continuous (γ n)) (h0 : ∀ n, γ n 0 = V.returns.origin c n)
    (hne : ∀ n s, 0 < s → s ≤ 1 → γ n s ≠ γ n 0)
    (hmem : ∀ n s, s ∈ Icc (0 : ℝ) 1 → γ n s ∈ V.carrier n)
    (hrad : ∀ n z, z ∈ closure (D.piece n) → dist z c ≤ Λ * dist (γ n 1) (γ n 0)) :
    Nonempty (MLC.Research.VirtualPhaseParameter c V D) := by
  choose σ hσc hσI hσH using fun n => exists_continuous_right_inverse (hγ n) (hne n)
  have hT : ∀ n, 0 ≤ Hfun (γ n) 1 := fun n => by
    rw [Hfun_one]; positivity
  have hmin : ∀ n z, min (dist z c) (Hfun (γ n) 1) ∈ Icc (0 : ℝ) (Hfun (γ n) 1) := fun n z =>
    ⟨le_min dist_nonneg (hT n), min_le_right _ _⟩
  have hσ0 : ∀ n, σ n 0 = 0 := fun n => by
    have h := hσH n 0 ⟨le_rfl, hT n⟩
    have hs := hσI n 0
    exact (Hfun_strictMonoOn (hγ n) (hne n)).injOn hs ⟨le_rfl, zero_le_one⟩
      (h.trans Hfun_zero.symm)
  refine ⟨
    { chart := fun n z => γ n (σ n (min (dist z c) (Hfun (γ n) 1)))
      continuous_chart := fun n => (hγ n).comp ((hσc n).comp
        (Continuous.min (continuous_id.dist continuous_const) continuous_const))
      mapsTo_carrier := fun n z _ => hmem n _ (hσI n _)
      chart_center := fun n => by
        simp only [dist_self]
        rw [min_eq_left (hT n), hσ0 n]
        exact h0 n
      parameterDistanceBound := max 2 Λ
      parameterDistanceBound_pos := lt_max_of_lt_left two_pos
      parameterDistance_le := fun n z hz => by
        have hlow := half_le_dist_of_right_inverse (hσI n) (hσH n) (hmin n z)
        have hrz := hrad n z hz
        have hf1 : 0 ≤ dist (γ n 1) (γ n 0) := dist_nonneg
        show dist z c ≤ max 2 Λ * dist (γ n (σ n (min (dist z c) (Hfun (γ n) 1)))) (V.returns.origin c n)
        rw [← h0 n]
        by_cases hcase : dist z c ≤ Hfun (γ n) 1
        · rw [min_eq_left hcase] at hlow ⊢
          have : dist z c ≤ 2 * dist (γ n (σ n (dist z c))) (γ n 0) := by linarith
          calc dist z c ≤ 2 * dist (γ n (σ n (dist z c))) (γ n 0) := this
            _ ≤ max 2 Λ * dist (γ n (σ n (dist z c))) (γ n 0) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
        · push_neg at hcase
          rw [min_eq_right hcase.le] at hlow ⊢
          rw [Hfun_one] at hlow ⊢
          have hlow' : dist (γ n 1) (γ n 0) ≤ dist (γ n (σ n (2 * dist (γ n 1) (γ n 0)))) (γ n 0) := by
            linarith
          calc dist z c ≤ Λ * dist (γ n 1) (γ n 0) := hrz
            _ ≤ Λ * dist (γ n (σ n (2 * dist (γ n 1) (γ n 0)))) (γ n 0) :=
              mul_le_mul_of_nonneg_left hlow' hΛ.le
            _ ≤ max 2 Λ * dist (γ n (σ n (2 * dist (γ n 1) (γ n 0)))) (γ n 0) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg }⟩

end

end MLC.Research.WVT

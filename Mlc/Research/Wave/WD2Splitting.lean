import Mlc.Research.Stacking

/-!
# Splitting a collar into `p` concentric sub-annuli

Node D.1.4 of the tree of Lemma D asks when the stacked annuli of `Mlc/Research/Stacking.lean` are
more than a repackaging of the amplification. In the round model they are equivalent to the linear
dichotomy (`WidthTower.linearDichotomy_iff_stacked`). This module proves the same splitting for the
annulus of a level that contains a collar: the image of a round annulus under a `C¹` embedding of
dilatation at most `Kd` (`IsCollar`, `Mlc/Research/Collar.lean`).

* **`exists_disjoint_subannuli`**: if `E ⊆ ψ(B̄(w₀, r))` and `ψ(B̄(w₀, R)) ⊆ V` for such an embedding,
  then for every `p ≥ 1` the annulus `V ∖ E` contains `p` pairwise disjoint measurable sub-annuli
  `ψ(B̄(w₀, r_{i+1})) ∖ ψ(B̄(w₀, r_i))`, with the radii `r_i = r (R/r)^{i/p}` in geometric
  progression, and the extremal width of the loops of `V` that separate `E` from the complement of
  `V` and lie in the `i`-th sub-annulus is at least `log (R/r) / (2π Kd p)`.
* **`stackedAnnuli_of_collars`**: if every level of a `LevelTower` has a collar of dilatation at
  most `K₀` and modulus at least `μ₀/2π` (the hypothesis of `LevelTower.jumpCap_of_collars`), the
  stacked annuli exist for every threshold `C` and every `c' > 0` with the error `A' = c' · 2π K₀/μ₀`,
  with no jump alternative.

So the stacked annuli are exactly as informative as the collars: with collars at all levels
they are a restatement of a bound of the degeneration (`LevelTower.width_le_of_collar` bounds
`W_{k+n}` by `2π Kd / log (R/r)`), and they say nothing about a level without a collar. The splitting
of the annulus of a level that is not the image of a round annulus needs uniformization, which is
not formalized.
-/

namespace MLC.Research.WD2

open MLC.Research MeasureTheory ENNReal Set Real Metric

noncomputable section

/-- The radii `r (R/r)^{i/p}` of the `p` concentric sub-annuli of `{r < |z| < R}`. -/
def splitRadius (r R : ℝ) (p i : ℕ) : ℝ := r * (R / r) ^ ((i : ℝ) / p)

section Radii

variable {r R : ℝ}

lemma splitRadius_pos (hr : 0 < r) (hrR : r < R) (p i : ℕ) : 0 < splitRadius r R p i := by
  have hq : 0 < R / r := div_pos (hr.trans hrR) hr
  unfold splitRadius
  exact mul_pos hr (Real.rpow_pos_of_pos hq _)

lemma splitRadius_zero (p : ℕ) : splitRadius r R p 0 = r := by
  simp [splitRadius]

lemma splitRadius_self (hr : 0 < r) {p : ℕ} (hp : 0 < p) :
    splitRadius r R p p = R := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  unfold splitRadius
  rw [div_self hp', Real.rpow_one]
  field_simp

lemma splitRadius_mono (hr : 0 < r) (hrR : r < R) {p : ℕ} (hp : 0 < p) :
    Monotone (splitRadius r R p) := by
  intro i j hij
  have h1 : 1 ≤ R / r := (one_le_div hr).2 hrR.le
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  unfold splitRadius
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 ?_) hr.le
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hp'.le

lemma splitRadius_lt_succ (hr : 0 < r) (hrR : r < R) {p : ℕ} (hp : 0 < p) (i : ℕ) :
    splitRadius r R p i < splitRadius r R p (i + 1) := by
  have h1 : 1 < R / r := (one_lt_div hr).2 hrR
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  unfold splitRadius
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt h1 ?_) hr
  exact div_lt_div_of_pos_right (by push_cast; linarith) hp'

lemma splitRadius_le (hr : 0 < r) (hrR : r < R) {p : ℕ} (hp : 0 < p) {i : ℕ} (hi : i ≤ p) :
    splitRadius r R p i ≤ R :=
  (splitRadius_mono hr hrR hp hi).trans_eq (splitRadius_self hr hp)

lemma log_splitRadius (hr : 0 < r) (hrR : r < R) (p i : ℕ) :
    Real.log (splitRadius r R p i) = Real.log r + ((i : ℝ) / p) * Real.log (R / r) := by
  have hq : 0 < R / r := div_pos (hr.trans hrR) hr
  unfold splitRadius
  rw [Real.log_mul hr.ne' (Real.rpow_pos_of_pos hq _).ne', Real.log_rpow hq]

lemma log_splitRadius_succ_div (hr : 0 < r) (hrR : r < R) (p i : ℕ) :
    Real.log (splitRadius r R p (i + 1) / splitRadius r R p i) = Real.log (R / r) / p := by
  rw [Real.log_div (splitRadius_pos hr hrR p (i + 1)).ne' (splitRadius_pos hr hrR p i).ne',
    log_splitRadius hr hrR, log_splitRadius hr hrR]
  push_cast
  ring

end Radii

/-- **A collar splits into `p` disjoint sub-annuli of equal modulus.** If `h : IsCollar E V Kd r R`
and `p ≥ 1`, there are pairwise disjoint measurable sets `B i ⊆ V ∖ E`, `i < p`, such that the
loops of `B i` that separate `E` from the complement of `V` have extremal width at least
`log (R / r) / (2π Kd p)`. -/
theorem exists_disjoint_subannuli {E V : Set ℂ} {Kd r R : ℝ} (h : IsCollar E V Kd r R) {p : ℕ}
    (hp : 0 < p) :
    ∃ B : Fin p → Set ℂ, (∀ i, MeasurableSet (B i)) ∧ Pairwise (Function.onFun Disjoint B) ∧
      (∀ i, B i ⊆ V \ E) ∧
      ∀ i, ENNReal.ofReal (Real.log (R / r) / (2 * π) / Kd / p) ≤
        extWidth volume (loopFamily (B i) E V) := by
  obtain ⟨hKd, hr, hrR, Ω, ψ, w₀, hψ, hψm, hΩ, hE, hV⟩ := h
  set ρ : ℕ → ℝ := splitRadius r R p with hρ
  have hρpos : ∀ i, 0 < ρ i := splitRadius_pos hr hrR p
  have hρmono : Monotone ρ := splitRadius_mono hr hrR hp
  have hρlt : ∀ i, ρ i < ρ (i + 1) := splitRadius_lt_succ hr hrR hp
  have hρR : ∀ i, i ≤ p → ρ i ≤ R := fun i hi => splitRadius_le hr hrR hp hi
  have hρ0 : ρ 0 = r := splitRadius_zero p
  -- the closed images `Bar i = ψ(B̄(w₀, ρ i))` are compact, nested, and lie in the range of the collar
  set Bar : ℕ → Set ℂ := fun i => ψ '' closedBall w₀ (ρ i) with hBar
  have hΩi : ∀ i, i ≤ p → closedBall w₀ (ρ i) ⊆ Ω := fun i hi =>
    (closedBall_subset_closedBall (hρR i hi)).trans hΩ
  have hBarc : ∀ i, i ≤ p → IsCompact (Bar i) := fun i hi =>
    (isCompact_closedBall w₀ (ρ i)).image_of_continuousOn
      ((hψ.contDiffOn.continuousOn).mono (hΩi i hi))
  have hBarmono : ∀ i j, i ≤ j → Bar i ⊆ Bar j := fun i j hij =>
    image_mono (closedBall_subset_closedBall (hρmono hij))
  have hBarV : ∀ i, i ≤ p → Bar i ⊆ V := fun i hi =>
    (image_mono (closedBall_subset_closedBall (hρR i hi))).trans hV
  have hEBar : ∀ i, E ⊆ Bar i := fun i =>
    hE.trans (by
      have := hBarmono 0 i (Nat.zero_le i)
      simpa [hBar, hρ0] using this)
  refine ⟨fun i => Bar (i + 1) \ Bar i, fun i => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · exact (hBarc (i + 1) (by omega)).isClosed.measurableSet.diff
      (hBarc i (by omega)).isClosed.measurableSet
  · intro i j hij
    have key : ∀ a b : Fin p, a < b →
        Disjoint (Bar (a + 1) \ Bar a) (Bar (b + 1) \ Bar b) := by
      intro a b hab
      refine Set.disjoint_left.2 fun x hxa hxb => ?_
      have h1 : Bar (a + 1) ⊆ Bar b := hBarmono _ _ (by omega)
      exact hxb.2 (h1 hxa.1)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact key i j hlt
    · exact (key j i hgt).symm
  · intro x hx
    exact ⟨hBarV (i + 1) (by omega) hx.1, fun hxE => hx.2 (hEBar i hxE)⟩
  · have hcol : IsCollar (Bar i) (Bar (i + 1)) Kd (ρ i) (ρ (i + 1)) :=
      ⟨hKd, hρpos i, hρlt i, Ω, ψ, w₀, hψ, hψm, hΩi (i + 1) (by omega), subset_rfl, subset_rfl⟩
    have h1 := hcol.ofReal_le_extWidth
    have h2 : extWidth volume (loopFamily (Bar (i + 1) \ Bar i) (Bar i) (Bar (i + 1))) ≤
        extWidth volume (loopFamily (Bar (i + 1) \ Bar i) E V) :=
      extWidth_mono (loopFamily_mono subset_rfl (hEBar i) (hBarV (i + 1) (by omega)))
    have h3 : Real.log (ρ (i + 1) / ρ i) = Real.log (R / r) / p :=
      log_splitRadius_succ_div hr hrR p i
    rw [h3] at h1
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    congr 1
    ring

/-- **Stacked annuli from collars at all levels.** If every level `m` of a `LevelTower` has a
collar of dilatation at most `K₀` and modulus at least `μ₀ / 2π`, then for every threshold `C` and
every `c' > 0` the stacked annuli exist with the error `A' = c' · 2π K₀ / μ₀` (and no jump
alternative): the sub-annuli of the collar have modulus at least `μ₀ / (2π K₀ p)`, which is at least
`c' / (W_k + A' p)`. -/
theorem stackedAnnuli_of_collars (L : LevelTower) {K₀ μ₀ : ℝ} (hK₀ : 0 < K₀) (hμ₀ : 0 < μ₀)
    (h : ∀ m, ∃ Kd r R : ℝ, Kd ≤ K₀ ∧ μ₀ ≤ Real.log (R / r) ∧
      IsCollar (L.filled m) (L.target m) Kd r R)
    (C : ℝ) {c' : ℝ} (hc' : 0 < c') : L.StackedAnnuli C c' (c' * (2 * π * K₀ / μ₀)) := by
  intro k n
  right
  have hp1 : 1 ≤ L.period k n := (Nat.one_le_two_pow).trans (L.two_pow_le_period k n)
  have hp : (0 : ℝ) < L.period k n := by exact_mod_cast hp1
  obtain ⟨Kd, r, R, hKd, hμ, hcol⟩ := h (k + n)
  obtain ⟨B, hmeas, hdisj, hsub, hmod⟩ := exists_disjoint_subannuli hcol (Nat.succ_le_iff.1 hp1)
  refine ⟨B, hmeas, hdisj, hsub, fun i => (ENNReal.ofReal_le_ofReal ?_).trans (hmod i)⟩
  have hKd0 : 0 < Kd := hcol.1
  have hWk := L.width_pos k
  set P : ℝ := (L.period k n : ℝ) with hP
  have hA : 0 < c' * (2 * π * K₀ / μ₀) := by positivity
  -- `μ₀ / (2π K₀ p) ≤ log (R/r) / (2π Kd p)`
  have h1 : μ₀ / (2 * π * K₀) ≤ Real.log (R / r) / (2 * π) / Kd := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < π := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hKd this.le, mul_le_mul_of_nonneg_left hμ this.le]
  have h2 : c' / (L.width k + c' * (2 * π * K₀ / μ₀) * P) ≤ μ₀ / (2 * π * K₀) / P := by
    rw [div_le_div_iff₀ (by positivity) hp]
    have e : μ₀ / (2 * π * K₀) * (L.width k + c' * (2 * π * K₀ / μ₀) * P) =
        μ₀ / (2 * π * K₀) * L.width k + c' * P := by
      field_simp
    nlinarith [mul_pos (by positivity : 0 < μ₀ / (2 * π * K₀)) hWk]
  calc c' / (L.width k + c' * (2 * π * K₀ / μ₀) * P) ≤ μ₀ / (2 * π * K₀) / P := h2
    _ ≤ Real.log (R / r) / (2 * π) / Kd / P := by gcongr

end

end MLC.Research.WD2

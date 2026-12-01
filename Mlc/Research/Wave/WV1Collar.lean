import Mlc.Research.CollarCriterion
import Mlc.Research.RoundTower
import Mlc.Research.Wave.WV1ChainBound
/-!
# Collars, regularization and the exponential bound

`Mlc/Research/LevelTower.lean` proves that collars of bounded dilatation at the levels that follow
a jump cap the jumps (`LevelTower.jumpCap_of_collars`, `largePeriodJumpCap_of_collars`). This module
adds four statements around it.

* **`isCollar_mono`**: a collar of a larger inner set in a smaller range domain is a collar of the
  smaller inner set in the larger domain.
* **`width_le_of_filled_subset`, `Regularizes`**: in the model of `LevelTower` (the degeneration is
  the reciprocal modulus of the annulus between the filled set and the range domain) a *larger*
  filled set gives a *larger* width. So a pseudo-Siegel regularization `Ẑ` that contains the filled
  set of the level can only increase the width, and a bound for the regularized levels bounds the
  original ones (`Regularizes.aPrioriBounds`, `Regularizes.expGrowth`). The converse direction would
  contradict the published unboundedness of the quadratic-like degeneration at non-locally
  connected parameters (Sørensen; Cheraghi–Shishikura): hence in a faithful dictionary the
  regularized set of a pseudo-Siegel level does *not* contain the filled Julia set of the level
  (`not_regularizes_of_unbounded`).
* **`expGrowth_of_collars`**: collars whose dilatation grows like `K Δ^n` and whose modulus is
  bounded below give the exponential bound `W_n ≤ (2π K / μ) Δ^n`: the form of the contraction in
  terms of collars.
* **`jumpCap_iff_collars_round`**: in the round model the collar form of the cap is equivalent to
  the cap, as `WidthTower.linearDichotomy_iff_stacked` for the stacked annuli. So the collar
  hypothesis carries information about the dynamics only through the sets of the levels.
* **`cap_of_collars_below`, `chain_bound_of_collars`**: the cap at the levels below a length `L`, and
  the chain bound of `WV1ChainBound.lean` with the cap supplied by collars.
* **`cap_of_collars`** (exact `V.4.1`): collars of dilatation `≤ K₀` and modulus `≥ μ₀/2π` at the
  levels that follow a jump by `C₀` at a level of relative period above `P₀` give
  `LargePeriodJumpCap P₀ C₀ (2π K₀/μ₀)`. **`UniformCollars`, `UniformCollars.aPrioriBounds`**:
  collars of bounded dilatation and modulus at *every* level bound every width (`V.4.1.5`).

Not proved: that the levels of any tower have collars; the passage from a uniformly quasiconformal
disk to a collar. `IsCollar` needs a `C¹` chart, a `K`-quasidisk (the boundary of a pseudo-Siegel
disk) is the image of a disk by a quasiconformal map that is not `C¹`, and the regularization of such
a chart to a `C¹` one with a bounded dilatation is classical but not formalized (Mathlib has no
quasiconformal maps).
-/

namespace MLC.Research.WV1

open MeasureTheory ENNReal Set Real Metric

noncomputable section

/-- A collar of a larger inner set in a smaller range domain is a collar of the smaller inner set in
the larger domain, with the same constants. -/
theorem isCollar_mono {E E' V V' : Set ℂ} {Kd r R : ℝ} (h : IsCollar E' V' Kd r R)
    (hE : E ⊆ E') (hV : V' ⊆ V) : IsCollar E V Kd r R := by
  obtain ⟨hKd, hr, hrR, Ω, ψ, w₀, hψ, hψm, hΩ, hE', hV'⟩ := h
  exact ⟨hKd, hr, hrR, Ω, ψ, w₀, hψ, hψm, hΩ, hE.trans hE', hV'.trans hV⟩

/-- **A larger filled set gives a larger width.** If the filled set of the level `k` of `L` is
contained in that of `L'` and the range domains agree, the annulus of `L'` is thinner: the loops
that separate the larger set from the complement of the domain separate the smaller one, so the
modulus of `L'` is at most that of `L`, and the degeneration at most the converse. -/
theorem width_le_of_filled_subset (L L' : LevelTower) {k : ℕ} (hf : L.filled k ⊆ L'.filled k)
    (ht : L.target k = L'.target k) : L.width k ≤ L'.width k := by
  have hsub : loopFamily (L'.target k \ L'.filled k) (L'.filled k) (L'.target k) ⊆
      loopFamily (L.target k \ L.filled k) (L.filled k) (L.target k) := by
    refine loopFamily_mono ?_ hf ?_
    · intro x hx
      exact ⟨ht ▸ hx.1, fun h => hx.2 (hf h)⟩
    · exact ht ▸ subset_rfl
  have hmod : L'.modulus k ≤ L.modulus k := extWidth_mono hsub
  rw [L'.modulus_eq k, L.modulus_eq k] at hmod
  have h1 : ENNReal.ofReal (L.width k) ≤ ENNReal.ofReal (L'.width k) := ENNReal.inv_le_inv.1 hmod
  exact (ENNReal.ofReal_le_ofReal_iff (L'.width_pos k).le).1 h1

/-- **`L'` regularizes `L`**: the same relative periods and range domains, and larger filled sets
(the pseudo-Siegel disk contains the filled set of the level). -/
structure Regularizes (L L' : LevelTower) : Prop where
  rel_eq : ∀ k, L.rel k = L'.rel k
  target_eq : ∀ k, L.target k = L'.target k
  filled_subset : ∀ k, L.filled k ⊆ L'.filled k

namespace Regularizes

variable {L L' : LevelTower}

/-- The regularized width is at least the original one at every level. -/
theorem width_le (h : Regularizes L L') (k : ℕ) : L.width k ≤ L'.width k :=
  width_le_of_filled_subset L L' (h.filled_subset k) (h.target_eq k)

/-- A priori bounds for the regularized levels give a priori bounds for the original ones. -/
theorem aPrioriBounds (h : Regularizes L L') (hL' : L'.APrioriBounds) : L.APrioriBounds := by
  obtain ⟨B, hB⟩ := hL'
  exact ⟨B, fun k => (h.width_le k).trans (hB k)⟩

/-- The exponential bound for the regularized levels gives it for the original ones. -/
theorem expGrowth (h : Regularizes L L') (hL' : L'.ExpGrowth) : L.ExpGrowth := by
  obtain ⟨A, Δ, hΔ, hA⟩ := hL'
  exact ⟨A, Δ, hΔ, fun k => (h.width_le k).trans (hA k)⟩

end Regularizes

/-- **The regularized set of a pseudo-Siegel level does not contain the filled Julia set.** If the
original levels have unbounded degeneration, no regularization in the sense of `Regularizes` has
bounded degeneration: so a dictionary whose pseudo-Siegel levels have bounded width at the
parameters where the quadratic-like degeneration is unbounded (non-locally connected satellite
parameters) must take regularized sets that omit part of the filled Julia set. -/
theorem not_regularizes_of_unbounded {L : LevelTower} (hL : ¬ L.APrioriBounds) (L' : LevelTower) :
    Regularizes L L' → ¬ L'.APrioriBounds :=
  fun h h' => hL (h.aPrioriBounds h')

/-! ### Collars and the exponential bound -/

/-- **Exponential bound from collars of growing dilatation.** If the annulus of the level `n` has a
collar of dilatation at most `K Δ^n` and modulus at least `μ / 2π`, the degeneration is at most
`(2π K / μ) Δ^n`: the form of the Teichmüller contraction in which the hybrid conjugacy to a model
of bounded width, of dilatation at most `Δ^n`, is a collar. -/
theorem expGrowth_of_collars (L : LevelTower) {K Δ μ : ℝ} (hK : 0 < K) (hΔ : 0 < Δ) (hμ : 0 < μ)
    (h : ∀ n, ∃ Kd r R : ℝ, Kd ≤ K * Δ ^ n ∧ μ ≤ Real.log (R / r) ∧
      IsCollar (L.filled n) (L.target n) Kd r R) : L.toWidthTower.ExpGrowth := by
  refine ⟨2 * π * K / μ, Δ, hΔ, fun n => ?_⟩
  obtain ⟨Kd, r, R, hKd, hμ', hcol⟩ := h n
  refine (L.width_le_of_collar hcol).trans ?_
  have hKd0 : 0 < Kd := hcol.1
  have hlog : 0 < Real.log (R / r) := hμ.trans_le hμ'
  have hKn : 0 < K * Δ ^ n := by positivity
  calc 2 * π * Kd / Real.log (R / r) ≤ 2 * π * (K * Δ ^ n) / Real.log (R / r) := by gcongr
    _ ≤ 2 * π * (K * Δ ^ n) / μ := by gcongr
    _ = 2 * π * K / μ * Δ ^ n := by ring

/-! ### The collar form of the cap is exact in the round model -/

/-- **In the round model the collar form of the cap is equivalent to the cap.** For the level tower
of round annuli of a width tower, a cap on the jumps by the factor `C₀` holds exactly when the
levels that follow a jump by `C₀` have collars of bounded dilatation and definite modulus (each
round annulus is its own collar). -/
theorem jumpCap_iff_collars_round (T : WidthTower) {C₀ : ℝ} :
    (∃ B₀ : ℝ, T.JumpCap C₀ B₀) ↔ ∃ K₀ μ₀ : ℝ, 0 < K₀ ∧ 0 < μ₀ ∧
      ∀ m, T.Jumps C₀ m → ∃ Kd r R : ℝ, Kd ≤ K₀ ∧ μ₀ ≤ Real.log (R / r) ∧
        IsCollar (T.toLevelTower.filled (m + 1)) (T.toLevelTower.target (m + 1)) Kd r R := by
  constructor
  · rintro ⟨B₀, hB₀⟩
    set B : ℝ := max B₀ 1 with hB
    have hBpos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨1, π / B, one_pos, by positivity, fun m hm => ?_⟩
    have hW : T.width (m + 1) ≤ B := (hB₀ m hm).trans (le_max_left _ _)
    have hWpos := T.width_pos (m + 1)
    have h1 : π / B < 2 * π / T.width (m + 1) := by
      have : 2 * π / B ≤ 2 * π / T.width (m + 1) :=
        div_le_div_of_nonneg_left (by positivity) hWpos hW
      have h2 : π / B < 2 * π / B := by
        rw [div_lt_div_iff_of_pos_right hBpos]
        linarith [Real.pi_pos]
      linarith
    refine ⟨1, 1, Real.exp (π / B), le_rfl, by rw [div_one, Real.log_exp], ?_⟩
    exact IsCollar.round (c := 0) one_pos (Real.one_lt_exp_iff.2 (by positivity))
      (Real.exp_lt_exp.2 h1)
  · rintro ⟨K₀, μ₀, hK₀, hμ₀, h⟩
    exact ⟨2 * π * K₀ / μ₀, T.toLevelTower.jumpCap_of_collars hK₀ hμ₀ h⟩

/-! ### The cap below a length, from collars -/

/-- **The cap at the levels below a length `Lmax`, from collars.** If the annulus of the level
`m + 1` has a collar of dilatation at most `K₀` and modulus at least `μ₀ / 2π` whenever `m < Lmax`
has relative period above `P₀` and the degeneration jumps by `C₀` at `m`, the jump lands below
`2π K₀ / μ₀`. -/
theorem cap_of_collars_below (L : LevelTower) {Lmax P₀ : ℕ} {C₀ K₀ μ₀ : ℝ} (hK₀ : 0 < K₀)
    (hμ₀ : 0 < μ₀)
    (h : ∀ m, m < Lmax → P₀ < L.rel m → L.Jumps C₀ m → ∃ Kd r R : ℝ, Kd ≤ K₀ ∧
      μ₀ ≤ Real.log (R / r) ∧ IsCollar (L.filled (m + 1)) (L.target (m + 1)) Kd r R) :
    ∀ m, m < Lmax → P₀ < L.rel m → L.Jumps C₀ m → L.width (m + 1) ≤ 2 * π * K₀ / μ₀ := by
  intro m hm hP hj
  obtain ⟨Kd, r, R, hKd, hμ, hcol⟩ := h m hm hP hj
  refine (L.width_le_of_collar hcol).trans ?_
  have hKd0 : 0 < Kd := hcol.1
  have hlog : 0 < Real.log (R / r) := hμ₀.trans_le hμ
  calc 2 * π * Kd / Real.log (R / r) ≤ 2 * π * K₀ / Real.log (R / r) := by gcongr
    _ ≤ 2 * π * K₀ / μ₀ := by gcongr

/-- **Collars at the jumps cap the jumps (V.4.1, exact form).** If at every level `m + 1` that follows
a jump by `C₀` at a level `m` of relative period above `P₀` the annulus has a collar of dilatation at
most `K₀` and modulus at least `μ₀ / 2π`, the jumps at the levels of large relative period are capped
by `2π K₀ / μ₀`. -/
theorem cap_of_collars (L : LevelTower) {P₀ : ℕ} {C₀ K₀ μ₀ : ℝ} (hK₀ : 0 < K₀) (hμ₀ : 0 < μ₀)
    (h : ∀ m, P₀ < L.rel m → L.Jumps C₀ m → ∃ Kd r R : ℝ, Kd ≤ K₀ ∧
      μ₀ ≤ Real.log (R / r) ∧ IsCollar (L.filled (m + 1)) (L.target (m + 1)) Kd r R) :
    L.LargePeriodJumpCap P₀ C₀ (2 * π * K₀ / μ₀) :=
  fun m hP hj => cap_of_collars_below L (Lmax := m + 1) hK₀ hμ₀ (fun m' _ hP' hj' => h m' hP' hj')
    m (Nat.lt_succ_self m) hP hj

/-- **Uniformly quasi-round levels.** The annulus of every level has a collar of dilatation at most
`K₀` and modulus at least `μ₀ / 2π`: the form that the uniform quasiconformality of the regularized
disks of every level (in the coordinates of the level) takes in the model of `LevelTower`. -/
def UniformCollars (L : LevelTower) (K₀ μ₀ : ℝ) : Prop :=
  ∀ m, ∃ Kd r R : ℝ, Kd ≤ K₀ ∧ μ₀ ≤ Real.log (R / r) ∧
    IsCollar (L.filled m) (L.target m) Kd r R

/-- **Uniform collars give a priori bounds.** -/
theorem UniformCollars.aPrioriBounds {L : LevelTower} {K₀ μ₀ : ℝ} (hK₀ : 0 < K₀) (hμ₀ : 0 < μ₀)
    (h : UniformCollars L K₀ μ₀) : L.APrioriBounds := by
  refine ⟨2 * π * K₀ / μ₀, fun m => ?_⟩
  obtain ⟨Kd, r, R, hKd, hμ, hcol⟩ := h m
  refine (L.width_le_of_collar hcol).trans ?_
  have hKd0 : 0 < Kd := hcol.1
  have hlog : 0 < Real.log (R / r) := hμ₀.trans_le hμ
  calc 2 * π * Kd / Real.log (R / r) ≤ 2 * π * K₀ / Real.log (R / r) := by gcongr
    _ ≤ 2 * π * K₀ / μ₀ := by gcongr

/-- **The chain bound with the cap from collars.** The relative exponential bound on the stretches
of relative period at most `P₀`, collars of bounded dilatation and definite modulus at the jumps at
the levels of larger relative period, and the halving or jump alternative at one distance give the
bound of `chain_bound` along the chain of length `Lmax`, with the ceiling `2π K₀ / μ₀`. -/
theorem chain_bound_of_collars (L : LevelTower) {Lmax n₀ j₀ P₀ : ℕ} {C₀ K₀ μ₀ K Δ C E₁ : ℝ}
    (hC₀ : 0 < C₀) (hK₀ : 0 < K₀) (hμ₀ : 0 < μ₀) (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hn₀ : 0 < n₀)
    (hC : max C₀ 2 ≤ C) (hCΔ : Δ < C) (hj₀ : 2 * K < (C / Δ) ^ j₀)
    (hexp : ∀ s s' : ℕ, s ≤ s' → s' ≤ Lmax → (∀ i, s ≤ i → i < s' → L.rel i ≤ P₀) →
      L.width s' ≤ K * (1 + L.width s) * Δ ^ (s' - s))
    (hcol : ∀ m, m < Lmax → P₀ < L.rel m → L.Jumps C₀ m → ∃ Kd r R : ℝ, Kd ≤ K₀ ∧
      μ₀ ≤ Real.log (R / r) ∧ IsCollar (L.filled (m + 1)) (L.target (m + 1)) Kd r R)
    (hhalf : HalvingOrJump L.toWidthTower C E₁ n₀ Lmax) :
    ∀ s, s ≤ Lmax → L.width s ≤
      chainBound (chainM L.toWidthTower n₀ E₁ (2 * π * K₀ / μ₀) C)
        (chainB₁ (chainM L.toWidthTower n₀ E₁ (2 * π * K₀ / μ₀) C) C₀ (2 * π * K₀ / μ₀) K Δ)
        K Δ j₀ :=
  chain_bound L.toWidthTower hC₀ hK hΔ hn₀ hC hCΔ hj₀ hexp
    (cap_of_collars_below L hK₀ hμ₀ hcol) hhalf

end

end MLC.Research.WV1

import Mlc.Research.RoundTower

/-!
# Monotonicity of the degeneration of a level

The degeneration `W_k = 1 / mod(V_k ∖ K_k)` of a level of a `LevelTower`
(`Mlc/Research/LevelTower.lean`) depends on the pair of sets `K_k ⊆ V_k`. This module proves how
it depends on them, in the form that decides what a *pseudo-Siegel degeneration* can be.

* **Monotonicity in the inner set** (`extWidth_loopFamily_anti_inner`): if `K ⊆ K'`, the loops that
  separate `K'` from the complement of `V` also separate `K`, so the modulus of `V ∖ K'` is at most
  that of `V ∖ K`, and the degeneration is at least as large (`levelWidth_le_of_filled`).
* **Monotonicity in the outer set** (`extWidth_loopFamily_mono_outer`): the larger the domain, the
  larger the modulus, the smaller the degeneration (`levelWidth_le_of_target`). This is the form of
  the *Sup-Chain Rule* of Dudko–Lyubich (arXiv:2309.02107, §3.5): nested domains of
  correspondences give nested widths.
* **The domain trap** (`aPrioriBounds_of_regularization`): a regularization that enlarges the
  filled sets inside the *same* range domains (adding the fjords of a pseudo-Siegel disk to the
  filled Julia set of a quadratic-like level) cannot make an unbounded tower bounded. So for a
  class of towers whose quadratic-like degeneration is unbounded (Sørensen; the class `QG_N` of
  Cheraghi–Shishikura), a bounded pseudo-Siegel degeneration is possible only if the domains also
  change, as they do for a `ψ`-quadratic-like level, whose range is a covering annulus of the
  complement of the little Julia sets and need not embed in the plane
  (`exists_bounded_over_unbounded`, in the round model: the same filled sets, an unbounded tower
  and a bounded one with larger domains).
* **Comparison** (`aPrioriBounds_of_comparison`): a bound of the `ψ`-degeneration in terms of a
  monotone function of the quadratic-like one (Kahn's Lemma 2.4 reads `W_ql ≤ 1/μ(W_ψ)`) transfers
  a priori bounds from one tower to the other.

Nothing here is dynamical: the sets are those of the dictionary, and the statements say what
the widths of the dictionary may and may not be.
-/

namespace MLC.Research.WD2

open MLC.Research MeasureTheory ENNReal Set Real Metric

noncomputable section

/-- **Monotonicity in the inner set.** If `K ⊆ K'`, the extremal width of the loops of `V ∖ K'`
that separate `K'` from the complement of `V` is at most that of the loops of `V ∖ K` that
separate `K` from it: the modulus decreases when the inner set grows. -/
theorem extWidth_loopFamily_anti_inner {K K' V : Set ℂ} (h : K ⊆ K') :
    extWidth volume (loopFamily (V \ K') K' V) ≤ extWidth volume (loopFamily (V \ K) K V) :=
  extWidth_mono (loopFamily_mono (Set.sdiff_subset_sdiff_right h) h subset_rfl)

/-- **Monotonicity in the outer set.** If `V ⊆ V'`, the modulus of `V ∖ K` is at most the modulus
of `V' ∖ K`: the modulus increases when the domain grows. -/
theorem extWidth_loopFamily_mono_outer {K V V' : Set ℂ} (h : V ⊆ V') :
    extWidth volume (loopFamily (V \ K) K V) ≤ extWidth volume (loopFamily (V' \ K) K V') :=
  extWidth_mono (loopFamily_mono (Set.sdiff_subset_sdiff_left h) subset_rfl h)

/-- The degeneration is the inverse of the modulus: a smaller modulus is a larger degeneration. -/
lemma width_le_of_modulus_le {L L' : LevelTower} {k : ℕ} (h : L'.modulus k ≤ L.modulus k) :
    L.width k ≤ L'.width k := by
  rw [L.modulus_eq k, L'.modulus_eq k] at h
  have h1 : ENNReal.ofReal (L.width k) ≤ ENNReal.ofReal (L'.width k) := ENNReal.inv_le_inv.1 h
  exact (ENNReal.ofReal_le_ofReal_iff (L'.width_pos k).le).1 h1

/-- **A larger filled set means a larger degeneration** in the same range domain. -/
theorem levelWidth_le_of_filled {L L' : LevelTower} {k : ℕ} (ht : L'.target k = L.target k)
    (hf : L.filled k ⊆ L'.filled k) : L.width k ≤ L'.width k := by
  refine width_le_of_modulus_le ?_
  unfold LevelTower.modulus
  rw [ht]
  exact extWidth_loopFamily_anti_inner hf

/-- **A larger range domain means a smaller degeneration** for the same filled set. -/
theorem levelWidth_le_of_target {L L' : LevelTower} {k : ℕ} (hf : L'.filled k = L.filled k)
    (ht : L'.target k ⊆ L.target k) : L.width k ≤ L'.width k := by
  refine width_le_of_modulus_le ?_
  unfold LevelTower.modulus
  rw [hf]
  exact extWidth_loopFamily_mono_outer ht

/-- **The domain trap.** If the filled sets of `L'` contain those of `L` in the same range domains
at every level, a priori bounds for `L'` give a priori bounds for `L`. Equivalently, if `L` has
unbounded degeneration, so has every regularization of its filled sets in the same domains. -/
theorem aPrioriBounds_of_regularization {L L' : LevelTower} (ht : ∀ k, L'.target k = L.target k)
    (hf : ∀ k, L.filled k ⊆ L'.filled k) (hb : L'.toWidthTower.APrioriBounds) :
    L.toWidthTower.APrioriBounds := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨B, fun k => (levelWidth_le_of_filled (ht k) (hf k)).trans (hB k)⟩

/-- **Enlarging the domains can bound an unbounded tower.** In the round model there are two level
towers with the same filled sets, the first with the unbounded degeneration `W_k = k + 1` and the
second with domains that contain those of the first and the constant degeneration `1`. -/
theorem exists_bounded_over_unbounded :
    ∃ L L' : LevelTower, (∀ k, L'.filled k = L.filled k) ∧ (∀ k, L.target k ⊆ L'.target k) ∧
      ¬ L.toWidthTower.APrioriBounds ∧ L'.toWidthTower.APrioriBounds := by
  let T : WidthTower :=
    { rel := fun _ => 2
      two_le := fun _ => le_rfl
      kind := fun _ => LevelKind.satellite
      width := fun k => (k : ℝ) + 1
      width_pos := fun k => by positivity }
  let T' : WidthTower :=
    { rel := fun _ => 2
      two_le := fun _ => le_rfl
      kind := fun _ => LevelKind.satellite
      width := fun _ => 1
      width_pos := fun _ => one_pos }
  refine ⟨T.toLevelTower, T'.toLevelTower, fun k => rfl, fun k => ?_, ?_, ⟨1, fun k => le_rfl⟩⟩
  · show ball (0 : ℂ) (Real.exp (2 * π / ((k : ℝ) + 1))) ⊆ ball (0 : ℂ) (Real.exp (2 * π / 1))
    refine ball_subset_ball (Real.exp_le_exp.2 ?_)
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact div_le_div_of_nonneg_left (by positivity) one_pos h1
  · rintro ⟨B, hB⟩
    obtain ⟨k, hk⟩ := exists_nat_gt B
    have h2 : (k : ℝ) + 1 ≤ B := hB k
    linarith

/-- **Comparison of two towers.** If the degeneration of `T` is at most a monotone function of the
degeneration of `T'` at every level (for `ψ`-widths against quadratic-like widths, Kahn's
Lemma 2.4: `W_ql ≤ 1 / μ(W_ψ)`), a priori bounds for `T'` give a priori bounds for `T`. -/
theorem aPrioriBounds_of_comparison {T T' : WidthTower} {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hcmp : ∀ k, T.width k ≤ φ (T'.width k)) (hb : T'.APrioriBounds) : T.APrioriBounds := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨φ B, fun k => (hcmp k).trans (hφ (hB k))⟩

end

end MLC.Research.WD2

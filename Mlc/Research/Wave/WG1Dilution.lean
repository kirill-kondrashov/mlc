import Mlc.Research.RecordArgument
import Mlc.Research.ExtremalLength

/-!
# Dilution: why the cap on the jumps is the dilution of the degeneration by the relative period

In the primitive case the survey (arXiv:2512.24171, (4.2)) and Kahn–Kapiamba–Lyubich
(arXiv:2606.27272, (1.1)–(1.2)) bound the degeneration of the level `m` from below by the vertical
part of the thin–thick decomposition of `V ∖ ⋃ K_i` around the `q = rel m` small Julia sets,
`W_m ≥ W^ver`, and the total weight around them by `q W_{m+1} − O(q)`. If the vertical part is a
definite proportion of the total, then `q W_{m+1} ≲ W_m + O(q)`: the degeneration of the next level
is the degeneration of this one divided by `q`, plus a constant. For a satellite flower the
horizontal weight in the periodic rectangles between neighbouring petals is invariant, so the
proportion fails (alternative (ii) of §4.3), and the pseudo-Siegel disks are meant to absorb it.

This module proves the arithmetic of that mechanism in the model of the width towers.

* `Dilutes T a b P₀`: for every level of relative period above `P₀`, `W_{m+1} ≤ a W_m / rel m + b`.
* `jumpCap_of_dilutes`: dilution at the large periods gives the cap G for every jump factor
  `C₀ > 0` (Lemma G in its strongest form), with ceiling `2 b` and period threshold `2 a / C₀`.
  The ceiling of G is thus the additive constant of the dilution.
* `dilutes_iff_amplifies_one`: dilution with constants `a, b` is the amplification
  `c q W_{m+1} − A q ≤ W_m` at distance one (the estimate (4.2)), with `c = 1/a`, `A = b/a`.
* `dilution_of_equidistribution`: if the degeneration is equidistributed among the `q` petals up to a
  multiplicative factor `λ` and an additive constant `E` (the equidistribution of Dudko–Luo–Lyubich,
  arXiv:2509.23031, Theorems 1.1–1.2, for Siegel disks), and the parts add up to at most the
  degeneration of the level (the parallel law, `sum_vertical_le`), then the degeneration of every
  petal is at most `λ W / q + E`.
* `ThinThick` and `ThinThick.dilutes`: the thin–thick bookkeeping. The total weight around the
  `q` small Julia sets is at least `c q W_{m+1} − A q`, the vertical part is at most `W_m`, and the
  horizontal weight is *absorbed*: at most `H q`, that is, linear in the period. Then the dilution
  holds, hence the cap. What the pseudo-Siegel regularization has to prove is the linear bound
  `hor ≤ H q`; a bound independent of `q` is stronger and is not required.
* `sum_vertical_le`: the parallel law for the vertical families (1.1): families in pairwise disjoint
  regions that lie in the family of the level have total width at most the width of the level.

Not proved: that the pseudo-Siegel flower has the properties of `ThinThick`, or the equidistribution
for satellite flowers.
-/

namespace MLC.Research.WG1

open Finset MeasureTheory ENNReal MLC.Research

noncomputable section

/-- **Dilution at the large periods.** At every level of relative period above `P₀` the degeneration
of the next level is at most `a` times the degeneration of this level divided by the relative period,
plus `b`. -/
def Dilutes (T : MLC.Research.WidthTower) (a b : ℝ) (P₀ : ℕ) : Prop :=
  ∀ m, P₀ < T.rel m → T.width (m + 1) ≤ a * (T.width m / T.rel m) + b

/-- **The cap G from the dilution.** If the degeneration of the next level is diluted by the relative
period at the levels of relative period above `P₀`, then for every jump factor `C₀ > 0` the jumps at
the levels of relative period above `max P₀ ⌈2a / C₀⌉` land below the ceiling `2 b`. -/
theorem jumpCap_of_dilutes (T : MLC.Research.WidthTower) {a b C₀ : ℝ} {P₀ : ℕ} (ha : 0 < a)
    (_hb : 0 ≤ b) (hC₀ : 0 < C₀) (h : Dilutes T a b P₀) :
    T.LargePeriodJumpCap (max P₀ ⌈2 * a / C₀⌉₊) C₀ (2 * b) := by
  intro m hm hj
  have hP₀ : P₀ < T.rel m := lt_of_le_of_lt (le_max_left _ _) hm
  have hP₁ : ⌈2 * a / C₀⌉₊ < T.rel m := lt_of_le_of_lt (le_max_right _ _) hm
  have hq : 2 * a / C₀ < (T.rel m : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hP₁)
  have hqpos : 0 < (T.rel m : ℝ) := lt_of_le_of_lt (by positivity) hq
  have hw := T.width_pos m
  have hw' := T.width_pos (m + 1)
  have h1 := h m hP₀
  unfold MLC.Research.WidthTower.Jumps at hj
  -- `W_m ≤ W_{m+1} / C₀`
  have h2 : T.width m ≤ T.width (m + 1) / C₀ := by
    rw [le_div_iff₀ hC₀, mul_comm]
    exact hj
  have h3 : T.width m / T.rel m ≤ T.width (m + 1) / C₀ / T.rel m :=
    div_le_div_of_nonneg_right h2 hqpos.le
  have h4 : a * (T.width m / T.rel m) ≤ a * (T.width (m + 1) / C₀ / T.rel m) :=
    mul_le_mul_of_nonneg_left h3 ha.le
  -- `a W_{m+1} / (C₀ q) ≤ W_{m+1} / 2` because `C₀ q > 2 a`
  have h5 : a * (T.width (m + 1) / C₀ / T.rel m) ≤ T.width (m + 1) / 2 := by
    have hCq : 2 * a < C₀ * T.rel m := by
      rw [div_lt_iff₀ hC₀] at hq
      linarith
    have : a * (T.width (m + 1) / C₀ / T.rel m) = a * T.width (m + 1) / (C₀ * T.rel m) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The period of the level `m` over one step is its relative period. -/
theorem period_one (T : MLC.Research.WidthTower) (m : ℕ) : T.period m 1 = T.rel m := by
  simp [MLC.Research.WidthTower.period]

/-- **Dilution is amplification at distance one.** The estimate (4.2) in its form at one step,
`c q W_{m+1} − A q ≤ W_m` with `q = rel m`, is the dilution `W_{m+1} ≤ (1/c) W_m / q + A / c`. -/
theorem dilutes_iff_amplifies_one (T : MLC.Research.WidthTower) {c A : ℝ} (hc : 0 < c) (m : ℕ) :
    T.Amplifies c (fun p => A * p) m 1 ↔
      T.width (m + 1) ≤ (1 / c) * (T.width m / T.rel m) + A / c := by
  have hq : (0 : ℝ) < T.rel m := by
    have := T.two_le m
    positivity
  unfold MLC.Research.WidthTower.Amplifies
  rw [period_one]
  simp only
  constructor
  · intro h
    have e : (1 / c) * (T.width m / T.rel m) + A / c =
        (T.width m + A * T.rel m) / (c * T.rel m) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith
  · intro h
    have e : (1 / c) * (T.width m / T.rel m) + A / c =
        (T.width m + A * T.rel m) / (c * T.rel m) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)] at h
    nlinarith

/-- **Equidistribution gives dilution.** If the `q` petals carry degenerations `v i ≥ 0` that add up
to at most the degeneration `W` of the level (the parallel law) and are equidistributed in the sense
`v i ≤ λ v j + E` for all `i, j`, then every petal carries at most `λ W / q + E`. -/
theorem dilution_of_equidistribution {q : ℕ} (hq : 0 < q) (v : Fin q → ℝ) {W E lam : ℝ}
    (hlam : 0 ≤ lam) (hsum : ∑ i, v i ≤ W) (hE : ∀ i j, v i ≤ lam * v j + E) (i₀ : Fin q) :
    v i₀ ≤ lam * W / q + E := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) * v i₀ ≤ ∑ j, (lam * v j + E) := by
    calc (q : ℝ) * v i₀ = ∑ _j : Fin q, v i₀ := by simp
      _ ≤ ∑ j, (lam * v j + E) := Finset.sum_le_sum fun j _ => hE i₀ j
  have h2 : ∑ j, (lam * v j + E) = lam * ∑ j, v j + q * E := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have h3 : lam * ∑ j, v j ≤ lam * W := mul_le_mul_of_nonneg_left hsum hlam
  rw [h2] at h1
  have h4 : (q : ℝ) * v i₀ ≤ lam * W + q * E := by linarith
  have e : lam * W / q + E = (lam * W + q * E) / q := by field_simp
  rw [e, le_div_iff₀ hq']
  linarith

/-- **The next level is the critical petal.** At a level of relative period `q > P₀`, let the
degeneration of the next level be at most the degeneration `v i₀` of the critical petal plus `B`
(the identification of the degeneration of `f_{m+1}` with the outer width at the interval around the
critical point), and let the petals add up to at most `W_m` and be equidistributed. Then the
dilution holds with `a = λ`, `b = E + B`. -/
theorem dilutes_of_equidistribution (T : MLC.Research.WidthTower) {lam E B : ℝ} {P₀ : ℕ}
    (hlam : 0 ≤ lam)
    (hpet : ∀ m, P₀ < T.rel m → ∃ v : Fin (T.rel m) → ℝ, ∃ i₀ : Fin (T.rel m),
      ∑ i, v i ≤ T.width m ∧ (∀ i j, v i ≤ lam * v j + E) ∧ T.width (m + 1) ≤ v i₀ + B) :
    Dilutes T lam (E + B) P₀ := by
  intro m hm
  obtain ⟨v, i₀, hsum, hE, hid⟩ := hpet m hm
  have hq : 0 < T.rel m := by
    have := T.two_le m
    omega
  have h := dilution_of_equidistribution hq v hlam hsum hE i₀
  have e : lam * T.width m / T.rel m = lam * (T.width m / T.rel m) := by ring
  rw [e] at h
  linarith

/-- **The thin–thick bookkeeping of the pull-off at the large periods.** At every level of relative
period above `P₀`: the vertical weight is at most the degeneration of the level (1.1), the total
weight around the `q` small Julia sets is at least `c q W_{m+1} − A q` (1.2), and the horizontal
weight, the weight of the rectangles between neighbouring petals that the dynamics preserves, is
at most `H q`: *linear* in the relative period. -/
structure ThinThick (T : MLC.Research.WidthTower) (P₀ : ℕ) (c A H : ℝ) where
  ver : ℕ → ℝ
  hor : ℕ → ℝ
  ver_le : ∀ m, P₀ < T.rel m → ver m ≤ T.width m
  total_ge : ∀ m, P₀ < T.rel m →
    c * T.rel m * T.width (m + 1) - A * T.rel m ≤ ver m + hor m
  hor_le : ∀ m, P₀ < T.rel m → hor m ≤ H * T.rel m

/-- **Absorption of the invariant weight gives the dilution.** If the horizontal weight is at most
`H q`, the amplification `c q W_{m+1} − (A + H) q ≤ W_m` holds at the large periods, which is the
dilution `W_{m+1} ≤ (1/c) W_m / q + (A + H)/c`. -/
theorem ThinThick.dilutes {T : MLC.Research.WidthTower} {P₀ : ℕ} {c A H : ℝ} (hc : 0 < c)
    (S : ThinThick T P₀ c A H) : Dilutes T (1 / c) ((A + H) / c) P₀ := by
  intro m hm
  have := (dilutes_iff_amplifies_one T (A := A + H) hc m).1 (by
    unfold MLC.Research.WidthTower.Amplifies
    rw [period_one]
    simp only
    have h1 := S.ver_le m hm
    have h2 := S.total_ge m hm
    have h3 := S.hor_le m hm
    nlinarith)
  exact this

/-- **Lemma G from the absorption of the invariant weight.** With the thin–thick bookkeeping, for
every jump factor `C₀ > 0` the jumps at the levels of relative period above `max P₀ ⌈2 / (c C₀)⌉`
land below the ceiling `2 (A + H) / c`. -/
theorem ThinThick.jumpCap {T : MLC.Research.WidthTower} {P₀ : ℕ} {c A H C₀ : ℝ} (hc : 0 < c)
    (hAH : 0 ≤ A + H) (hC₀ : 0 < C₀) (S : ThinThick T P₀ c A H) :
    T.LargePeriodJumpCap (max P₀ ⌈2 * (1 / c) / C₀⌉₊) C₀ (2 * ((A + H) / c)) :=
  jumpCap_of_dilutes T (by positivity) (by positivity) hC₀ (S.dilutes hc)

/-- **A definite vertical proportion gives the amplification at distance one** (the chain (1.1),
(1.2), (1.5) of Dudko–Lyubich, arXiv:2309.02107, §1.3.1). If the total weight around the `q` small
Julia sets is at least `c q W_{m+1} − A q`, the vertical part is at least `ε` times the total and at
most `W_m`, then `ε c q W_{m+1} − ε A q ≤ W_m`. -/
theorem amplifies_of_vertical_proportion (T : MLC.Research.WidthTower) {c A ε : ℝ} (hε : 0 < ε)
    (m : ℕ) {ver tot : ℝ}
    (h1 : c * T.rel m * T.width (m + 1) - A * T.rel m ≤ tot) (h2 : ε * tot ≤ ver)
    (h3 : ver ≤ T.width m) : T.Amplifies (ε * c) (fun p => ε * A * p) m 1 := by
  unfold MLC.Research.WidthTower.Amplifies
  rw [period_one]
  simp only
  have := mul_le_mul_of_nonneg_left h1 hε.le
  nlinarith

/-- **Vertical proportion or horizontal dominance.** Splitting the total weight into a vertical
and a horizontal part, either the vertical part is at least the proportion `ε` of the total, or the
horizontal part is more than the proportion `1 − ε`: the dichotomy of the pull-off at the large
periods. In the second case most of the total degeneration sits in the horizontal rectangles, the
hypothesis of §4.3 "most of `W^tot` is within `G`". -/
theorem vertical_or_horizontal {ε ver hor tot : ℝ} (htot : ver + hor = tot) :
    ε * tot ≤ ver ∨ (1 - ε) * tot < hor := by
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  nlinarith

/-- **The parallel law for the vertical families** (the estimate (1.1) of Dudko–Lyubich, arXiv:2309.02107, §1.3.1):
families that lie in the family of the level and in pairwise disjoint regions have total width at
most the width of the level. -/
theorem sum_vertical_le {ι : Type*} {α : Type*} [MeasurableSpace α] {m : Measure α}
    (s : Finset ι) {Γ : ι → Set (Measure α)} {Ω : ι → Set α} {Γtot : Set (Measure α)}
    (hΩ : ∀ i ∈ s, MeasurableSet (Ω i)) (hdisj : (s : Set ι).PairwiseDisjoint Ω)
    (h : ∀ i ∈ s, ∀ μ ∈ Γ i, μ (Ω i)ᶜ = 0) (hsub : ∀ i ∈ s, Γ i ⊆ Γtot) :
    ∑ i ∈ s, extWidth m (Γ i) ≤ extWidth m Γtot := by
  refine le_trans (extWidth_parallel_finset s hΩ hdisj h) (extWidth_mono ?_)
  intro μ hμ
  obtain ⟨i, hi, hμi⟩ := Set.mem_iUnion₂.1 hμ
  exact hsub i hi hμi

end

end MLC.Research.WG1

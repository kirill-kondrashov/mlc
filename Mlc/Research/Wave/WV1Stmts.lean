import Mlc.Research.Problem44
import Mlc.Research.Wave.WV1ChainBound
import Mlc.Research.Wave.WV1Doubling
/-!
# The statements of the open lemmas of this cluster, in the language of the programme

This module gives Prop-valued statements to the open lemmas that the decomposition of `V.2.3` and
`V.4.2` isolates, and proves the implications that tie them to the lemmas of `Problem44.lean`.

* **`RelExpGrowth T P₀ K Δ`, `RelExpAll T`, `VirtualRelExp G`** (`V.2.3`, relative form): the
  degeneration of the virtual levels satisfies `W_{s'} ≤ K (1 + W_s) Δ^{s' - s}` on every stretch
  `s ≤ i < s'` of relative period at most `P₀`, for every bound `P₀`. `VirtualRelExp G` says this for
  every virtual tower of the dictionary `G`.
* **`VirtualRelExp.virtualTeichmuller`**: the relative form implies Lemma VT1 of the programme
  (`Geometry.VirtualTeichmuller`), which asks the exponential bound `W_k ≤ A Δ^k` for the virtual
  towers of bounded relative periods. So `V.2.3` in the relative form is at least as strong as VT1.
* **`aPrioriBounds_of_relExpAll`, `virtual_hasBound_of_relExp`**: the relative form, the cap at
  large periods (VG2) and the linear dichotomy (VD2) give a priori bounds for every tower whatever
  its relative periods, and the virtual lemmas of Problem 4.4 give a priori bounds for the virtual
  levels of every boundary parameter with no case split on bounded or unbounded periods
  (compare `Geometry.virtual_hasBound`, which splits).
* **`DeepDoubling w N K`** (`V.4.2`, abstract form): every level of the sequence `w` with
  `w_m ≥ K` has a deeper level within a window `N` with at least twice the value. With a
  qualitative bound it gives `w_m < K` for all `m` (`DeepDoubling.below`): the neutral argument of
  Dudko–Lyubich (arXiv:2210.09280, §1.6), with a threshold `K` that does not depend on the bound.

Not proved: any of the statements `VirtualRelExp G`, `DeepDoubling` for the virtual widths; they are
the open lemmas. The widths are abstract positive numbers.
-/

namespace MLC.Research.WV1

noncomputable section

/-- **Relative exponential growth on stretches of small relative period** (`V.2.3`, relative form).
On every stretch of levels `s ≤ i < s'` of relative period at most `P₀`, the degeneration grows at
most by the factor `K Δ^{s' - s}` from `1 + W_s`. -/
def RelExpGrowth (T : WidthTower) (P₀ : ℕ) (K Δ : ℝ) : Prop :=
  ∀ s s' : ℕ, s ≤ s' → (∀ i, s ≤ i → i < s' → T.rel i ≤ P₀) →
    T.width s' ≤ K * (1 + T.width s) * Δ ^ (s' - s)

/-- For every bound `P` of the relative periods there are constants `K, Δ ≥ 1` of the relative
exponential growth on the stretches of relative period at most `P`. -/
def RelExpAll (T : WidthTower) : Prop :=
  ∀ P : ℕ, ∃ K Δ : ℝ, 1 ≤ K ∧ 1 ≤ Δ ∧ RelExpGrowth T P K Δ

/-- **`V.2.3` for a dictionary**: every virtual tower of a boundary parameter of the virtual Molecule
has the relative exponential growth on the stretches of every bounded relative period. -/
def VirtualRelExp (G : Geometry) : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    G.IsVirtual c → ∀ T, G.vtower c = some T → RelExpAll T

/-- The relative form gives the exponential bound for a tower of bounded relative periods. -/
theorem RelExpGrowth.expGrowth_of_bounded {T : WidthTower} {P : ℕ} {K Δ : ℝ} (hΔ : 1 ≤ Δ)
    (hP : ∀ k, T.rel k ≤ P) (h : RelExpGrowth T P K Δ) : T.ExpGrowth := by
  refine ⟨K * (1 + T.width 0), Δ, by linarith, fun k => ?_⟩
  have := h 0 k (Nat.zero_le k) (fun i _ _ => hP i)
  simpa using this

/-- **`V.2.3` in the relative form implies Lemma VT1.** -/
theorem VirtualRelExp.virtualTeichmuller {G : Geometry} (h : VirtualRelExp G) :
    G.VirtualTeichmuller := by
  intro c hc hi hv T hT ⟨P, hP⟩
  obtain ⟨K, Δ, -, hΔ, hrel⟩ := h c hc hi hv T hT P
  exact hrel.expGrowth_of_bounded hΔ hP

/-- **A priori bounds for every tower from the relative form, the cap and the linear dichotomy.**
No case split on the relative periods: they may be bounded, unbounded, or alternate. -/
theorem aPrioriBounds_of_relExpAll (T : WidthTower) (hR : RelExpAll T)
    (hcap : ∃ (P₀ : ℕ) (C₀ B₀ : ℝ), 0 < C₀ ∧ T.LargePeriodJumpCap P₀ C₀ B₀)
    (hD : T.LinearDichotomy) : T.APrioriBounds := by
  obtain ⟨P₀, C₀, B₀, hC₀, hL⟩ := hcap
  obtain ⟨K, Δ, hK, hΔ, hrel⟩ := hR P₀
  set C : ℝ := max (max C₀ 2) (Δ + 1) with hCdef
  have hCΔ : Δ < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hC : max C₀ 2 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  have hΔpos : 0 < Δ := by linarith
  obtain ⟨n₀, E₁, hn₀, hhalf⟩ := halving_of_linearDichotomy hD hCpos
  have hr : 1 < C / Δ := by
    rw [one_lt_div hΔpos]
    exact hCΔ
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (2 * K) hr
  exact aPrioriBounds_of_relExp T hC₀ hK hΔ hn₀ hC hCΔ hj₀
    (fun s s' h1 h2 => hrel s s' h1 h2) (fun m h1 h2 => hL m h1 h2) hhalf

/-- **A priori bounds for a tower of bounded relative periods** from the relative form and the
dichotomy with a period-dependent error. -/
theorem aPrioriBounds_of_relExpAll_bounded (T : WidthTower) {P : ℕ} (hP : ∀ k, T.rel k ≤ P)
    (hR : RelExpAll T) (hD : T.Dichotomy) : T.APrioriBounds := by
  obtain ⟨K, Δ, -, hΔ, hrel⟩ := hR P
  exact T.aPrioriBounds_of_expGrowth hP hD (hrel.expGrowth_of_bounded hΔ hP)

/-- **The virtual levels have a priori bounds from the relative form and the virtual lemmas, with no
case split on the relative periods.** Lemma `V.2.3` in the relative form replaces VT1 in
`Geometry.virtual_hasBound`; in the second subcase the relative form, VG2 and VD2 suffice, whether
the virtual periods are bounded or not. -/
theorem virtual_hasBound_of_relExp (G : Geometry) (hR : VirtualRelExp G)
    (hD1 : G.VirtualDichotomy) (hG2 : G.VirtualJumpCap) (hD2 : G.VirtualLinearDichotomy) {c : ℂ}
    (hc : c ∈ MLC.Quadratic.MandelbrotSet) (hi : c ∉ interior MLC.Quadratic.MandelbrotSet)
    (hv : G.IsVirtual c) :
    ∃ B : ℝ, 0 < B ∧ ∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B := by
  rcases hv with h1 | h2
  · obtain ⟨T, hT, P, hP⟩ := G.virtualBounded_spec c h1
    obtain ⟨T2, hT2', hDich⟩ := hD1 c hc hi h1
    have e2 : T2 = T := Option.some.inj (hT2'.symm.trans hT)
    rw [e2] at hDich
    obtain ⟨B, hBd⟩ := aPrioriBounds_of_relExpAll_bounded T hP
      (hR c hc hi (Or.inl h1) T hT) hDich
    exact ⟨B, lt_of_lt_of_le (T.width_pos 0) (hBd 0), T, hT, hBd⟩
  · obtain ⟨T, hT, P₀, C₀, B₀, hC₀, hL⟩ := hG2 c hc hi h2
    obtain ⟨T2, hT2', hDich⟩ := hD2 c hc hi h2
    have e2 : T2 = T := Option.some.inj (hT2'.symm.trans hT)
    rw [e2] at hDich
    obtain ⟨B, hBd⟩ := aPrioriBounds_of_relExpAll T (hR c hc hi (Or.inr h2) T hT)
      ⟨P₀, C₀, B₀, hC₀, hL⟩ hDich
    exact ⟨B, lt_of_lt_of_le (T.width_pos 0) (hBd 0), T, hT, hBd⟩

/-! ### The abstract statement of the deep doubling -/

/-- **Absolute deep doubling** (`V.4.2`, abstract form). Every level `m` of the sequence `w` with
`w_m ≥ K` has a deeper level `n ∈ (m, m + N]` with `w_n ≥ 2 w_m`: if the degeneration is bad now, it
is at least twice as bad within `N` levels further down. -/
def DeepDoubling (w : ℕ → ℝ) (N : ℕ) (K : ℝ) : Prop :=
  ∀ m, K ≤ w m → ∃ n, m < n ∧ n ≤ m + N ∧ 2 * w m ≤ w n

/-- **Deep doubling and a qualitative bound give the uniform threshold.** The threshold `K` does not
depend on the bound `B`. -/
theorem DeepDoubling.below {w : ℕ → ℝ} {N : ℕ} {K B : ℝ} (hK : 0 < K) (hd : DeepDoubling w N K)
    (hB : ∀ s, w s ≤ B) : ∀ m, w m < K :=
  deep_doubling w hK hB hd

/-- **Deep doubling for the widths of a tower with a priori bounds.** If the tower has some bound `B`
and the doubling holds with the constants `N`, `K`, every width is below `K`. -/
theorem DeepDoubling.tower_below {T : WidthTower} {N : ℕ} {K : ℝ} (hK : 0 < K)
    (hd : DeepDoubling T.width N K) (hB : T.APrioriBounds) : ∀ m, T.width m < K := by
  obtain ⟨B, hB⟩ := hB
  exact hd.below hK hB

end

end MLC.Research.WV1

import Mlc.Research.CopyChains
import MLC.Main
import MlcUnconditional.Criterion

/-!
# The necklace statement holds for the Mandelbrot set

The two hypotheses of the criterion (`Criterion.lean`) are theorems of [KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc):

* `fat_primitive`, `fat_record` (`fatLevels`): after the preprints of Manvir Jaswal on the size of primitive and of satellite copies. Of the second one only the bound
  `diam(K_{n+1}) ≤ C · r(H_n)` is used, not its decay in the period;
* `rigidity`: an argument of the external project, in place of a theorem of Dudko and Lyubich.

So **`statement`**, `necklace` and **`mandelbrot_locallyConnected`** are *not* independent of the external proof. What does not depend on these estimates is in
`Criterion.lean` and `Implication.lean`.
-/

open Set Filter Topology MeasureTheory Metric

namespace MLC.Necklace

noncomputable section

/-- The facts and estimates of the external proof for these copies. -/
theorem facts : Bd.Out₀ T :=
  Bd.out₁_of Tn.dht (Ly.lyu417B_graphs (Lg.graphs Ly.mating Ly.uniqLine))
    fun F => Ly.transverseB (Lg.graphs Ly.mating Ly.uniqLine) F.renorm F.fin F.period

lemma pre_succ (l : ℕ → T.P) (n : ℕ) : T.pre l (n + 1) = T.pre l n ++ [l n] := by rw [T.pre_add]; simp [TuningData.pre]

/-- A set `A` in a disc of radius `D · r(H)`, where `r(H)` is the conformal radius of `H`, is not large compared with the area of `H`. -/
lemma fat_of_radius {A : Set M} {H : Set ℂ} {b : ℂ} {ψ : ℂ → ℂ} (hψ : Unif ψ H b) {D : ℝ} (hD : 0 < D) (a : ℂ) (h : ∀ x ∈ A, ‖(x : ℂ) - a‖ ≤ D * ‖deriv ψ 0‖) :
    ENNReal.ofReal (Real.pi / (4 * D ^ 2) * diam A ^ 2) ≤ volume H := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hψ.area
  set s := ‖deriv ψ 0‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hd : diam A ≤ 2 * D * s := diam_le_of_forall_dist_le (by positivity) fun x hx y hy => by
    have h1 := h x hx
    have h2 := h y hy
    rw [← dist_eq_norm] at h1 h2
    rw [Subtype.dist_eq]
    linarith [dist_triangle_right (x : ℂ) y a]
  have h0 : (0 : ℝ) ≤ diam A := diam_nonneg
  calc _ ≤ Real.pi / (4 * D ^ 2) * (2 * D * s) ^ 2 := by gcongr
    _ = Real.pi * s ^ 2 := by field_simp; ring

/-- **Primitive levels are fat** (Jaswal, the size of primitive copies). -/
theorem fat_primitive : ∃ κ > 0, ∀ (l : ℕ → T.P) (n : ℕ), ¬ T.satellite (l n) → Fat κ l n := by
  obtain ⟨C, hC⟩ := facts.primitive
  have hD : 0 < |C| + 1 := by positivity
  refine ⟨Real.pi / (4 * (|C| + 1) ^ 2), by positivity, fun l n hn => ?_⟩
  obtain ⟨ψ, hψ⟩ := tuning.unif (T.pre l (n + 1))
  refine (fat_of_radius hψ hD (T.center (T.pre l (n + 1))) fun x hx => ?_).trans le_add_self
  rw [pre_succ] at hψ hx ⊢
  refine (hC _ _ hn ψ hψ x hx).trans ?_
  gcongr
  linarith [le_abs_self C]

/-- **Satellite levels at weak records are fat** (Jaswal, the size of satellite copies): the period is `≥ p₀` and not smaller than any earlier one. -/
theorem fat_record : ∃ κ > 0, ∃ p₀ : ℕ, ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → ∀ n, 1 ≤ n → p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) → Fat κ l n := by
  obtain ⟨rot, θ, C, p₀, hθ, -, hrec⟩ := facts.record
  have hD : 0 < |C| + 1 := by positivity
  refine ⟨Real.pi / (4 * (|C| + 1) ^ 2), by positivity, p₀, fun l hs n hn hp hr => ?_⟩
  obtain ⟨ψ, hψ⟩ := tuning.unif (T.pre l n)
  obtain ⟨ha, hb⟩ := hrec l hs n hn hp hr ψ hψ
  have hs0 : 0 ≤ ‖deriv ψ 0‖ := norm_nonneg _
  have hp1 : (1 : ℝ) ≤ T.period (l n) := by have := T.two_le_period (l n); exact_mod_cast (by omega : 1 ≤ T.period (l n))
  refine le_trans ?_ (le_self_add (b := volume (T.main (T.pre l (n + 1)))))
  by_cases hc : (T.period (l (n - 1)) : ℝ) < (T.period (l n) : ℝ) ^ θ ∨ (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|
  · refine fat_of_radius hψ hD (T.root (T.pre l (n + 1))) fun x hx => (ha hc x hx).trans ?_
    gcongr
    exact (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)).trans (by linarith [abs_nonneg C])
  · push Not at hc
    refine fat_of_radius hψ hD ((T.comp (T.pre l (n + 1)) ⟨0, zero_mem_M⟩ : M) : ℂ) fun x hx => (hb hc x hx _ ⟨_, rfl⟩).trans ?_
    have hfl : (1 : ℝ) ≤ ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ := by
      exact_mod_cast Nat.le_floor (by simpa using Real.one_le_rpow hp1 (by linarith) : ((1 : ℕ) : ℝ) ≤ _)
    calc C * ‖deriv ψ 0‖ / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ ≤ (|C| + 1) * ‖deriv ψ 0‖ / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ := by gcongr; linarith [le_abs_self C]
      _ ≤ (|C| + 1) * ‖deriv ψ 0‖ := div_le_self (by positivity) hfl

/-! ## The necklace statement -/

/-- **Fat levels** (Jaswal). -/
theorem fatLevels : ∃ p₀, FatLevels p₀ := by
  obtain ⟨κ₁, h1, hprim⟩ := fat_primitive
  obtain ⟨κ₂, h2, p₀, hrec⟩ := fat_record
  exact ⟨p₀, ⟨κ₁, h1, hprim⟩, κ₂, h2, hrec⟩

/-- **Rigidity** (Kurik; Dudko and Lyubich on paper): a satellite nest with bounded periods has at most one common point. -/
theorem rigidity (b : ℕ) : Rigidity b := fun l hl c c' hc hc' => by
  have S := Tn.sys Tn.dht
  have O := facts
  exact Bus.dlfib_of_wave waveBd b c c' (Wr.satFrom_zero S Tn.dht O.ren hc fun n => (hl n).1) (T.feigType_of_bounded (O.level_mem c _ hc) (fun n => (hl n).2) fun m hm => hm.1.le)
    ((Wr.sameCopies_iff S Tn.dht O.ren hc).2 hc')

/-- **The necklace statement holds for `M`.** -/
theorem statement : Statement := by
  obtain ⟨p₀, h⟩ := fatLevels
  exact statement_of_fat_of_rigid h (rigidity p₀)

/-- **The necklace statement in full.** Along every nest of little copies the diameters tend to `0`, the copies have exactly one common point `Z`, and the centers
converge to `Z`. -/
theorem necklace (l : ℕ → T.P) :
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) ∧
      ∃ Z : M, (⋂ n, T.copy (T.pre l n)) = {Z} ∧
        Tendsto (fun n => T.center (T.pre l n)) atTop (𝓝 (Z : ℂ)) := by
  have hz : ∀ n, T.comp (T.pre l n) ⟨0, zero_mem_M⟩ ∈ T.copy (T.pre l n) := fun n => ⟨_, rfl⟩
  obtain ⟨Z, h1, h2⟩ := Research.Nest.exists_unique_limit (fun n => isCompact_copy _) (fun n => ⟨_, hz n⟩) (antitone_copy l) (statement l) hz
  exact ⟨statement l, Z, h1, (continuous_subtype_val.tendsto Z).comp h2⟩

/-- **The Mandelbrot set is locally connected**, by way of the necklace statement. -/
theorem mandelbrot_locallyConnected : LocallyConnectedSpace M := locallyConnected_of_necklace statement

/-! ## Large primitive copies -/

/-- **Finitely many large primitive copies.** The hypothesis of our area argument (the area of the main component is at least a constant times the square of the
diameter of the copy) holds for the primitive copies, by the external estimate. -/
theorem finite_large_primitive : ∀ ε > 0,
    {w : {w : List T.P // ∃ v i, ¬ T.satellite i ∧ w = v ++ [i]} |
      ε ≤ diam ((↑) '' T.copy w.1 : Set ℂ)}.Finite := by
  obtain ⟨C, hC⟩ := facts.primitive
  set D := |C| + 1 with hD
  have hD0 : 0 < D := by positivity
  choose ψ hψ using tuning.unif
  refine Research.finite_large_of_fat_cores (core := fun w => T.main w.1) (fun w => (hψ w.1).measurable)
    (fun v w h => main_disjoint' fun e => h (Subtype.ext e)) isCompact_M.isBounded
    (fun w => T.main_subset_M _) (κ := Real.pi / (4 * D ^ 2)) (by positivity) ?_
  rintro ⟨_, v, i, hi, rfl⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hψ (v ++ [i])).area
  set s := ‖deriv (ψ (v ++ [i])) 0‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have hd : diam ((↑) '' T.copy (v ++ [i]) : Set ℂ) ≤ 2 * D * s := by
    refine diam_le_of_subset_closedBall (r := D * s) (by positivity) (x := T.center (v ++ [i])) ?_ |>.trans
      (by linarith)
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    refine (hC v i hi _ (hψ _) x hx).trans ?_
    have : C ≤ D := (le_abs_self C).trans (by linarith)
    gcongr
  have h2 : diam ((↑) '' T.copy (v ++ [i]) : Set ℂ) ^ 2 ≤ (2 * D * s) ^ 2 := by
    gcongr
  calc _ ≤ Real.pi / (4 * D ^ 2) * (2 * D * s) ^ 2 := by gcongr
    _ = Real.pi * s ^ 2 := by field_simp; ring

end

end MLC.Necklace

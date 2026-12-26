import Mlc.Research.CopyChains
import MLC.Main

/-!
# The necklace statement for the Mandelbrot set

The necklace statement of this repository (N1 of the progress report): along every chain of nested little copies of `M` the centers converge, that is, the copies
shrink to a point. It is equivalent to the local connectivity of `M`, and here it was a hypothesis or a goal, never a theorem about `M`.

This file proves it for the copies of `M` itself. The estimates are those of the external proof ([KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc),
after preprints of Manvir Jaswal); the conclusions are drawn by the theorems of `Mlc/Research/CopyChains.lean`, which were stated for abstract families of copies.

* `kernel_subsingleton`: the three cases of the external proof (infinitely many primitive levels; satellite levels with large periods; satellite levels with bounded periods).
* **`necklace`**: every nest of copies shrinks to a point `Z`, and the centers converge to `Z`.
* **`locallyConnected_of_necklace`**: this implies MLC, by the external theorems for the finitely renormalizable parameters and for the parameters alone in their copies.
* **`finite_large_primitive`**: only finitely many primitive copies have diameter at least `ε`: our area argument `finite_large_of_fat_cores`, whose hypothesis is
  the external estimate of the primitive copies. `tendsto_diam_of_frequently_primitive`: so a nest with infinitely many primitive levels shrinks.
-/

open Set Filter Topology MeasureTheory Metric

namespace MLC.Necklace

noncomputable section

/-- The tuning data of the external proof: the prime little copies of `M` and their tuning maps (Douady and Hubbard). -/
abbrev T : TuningData := Tn.TT Tn.dht

/-- The facts and estimates of the external proof for these copies. -/
theorem facts : Bd.Out₀ T :=
  Bd.out₁_of Tn.dht (Ly.lyu417B_graphs (Lg.graphs Ly.mating Ly.uniqLine))
    fun F => Ly.transverseB (Lg.graphs Ly.mating Ly.uniqLine) F.renorm F.fin F.period

/-- Two parameters in all copies of a nest are equal. -/
theorem kernel_subsingleton (l : ℕ → T.P) : ∀ c c' : M, T.Itin c l → T.Itin c' l → c' = c := by
  obtain ⟨b, hb⟩ := Bd.dich₀ facts
  intro c c' hl hc'
  rcases hb l with ⟨r, hr⟩ | hu
  · have S := Tn.sys Tn.dht
    have O := facts
    obtain ⟨d, rfl, hd⟩ := Wr.shift r hl
    obtain ⟨d', rfl, hd'⟩ := Wr.shift r hc'
    rw [Bus.dlfib_of_wave waveBd b d d' (Wr.satFrom_zero S Tn.dht O.ren hd fun n => (hr _ (by omega)).1)
      (T.feigType_of_bounded (O.level_mem d _ hd) (fun n => (hr _ (by omega)).2) fun m hm => hm.1.le)
      ((Wr.sameCopies_iff S Tn.dht O.ren hd).2 hd')]
  · exact hu c c' hl hc'

theorem isCompact_copy (w : List T.P) : IsCompact (T.copy w) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hc : ∀ w : List T.P, Continuous (T.comp w) := by
    intro w
    induction w with
    | nil => exact continuous_id
    | cons i w ih => exact (T.cont i).comp ih
  exact isCompact_range (hc w)

theorem antitone_copy (l : ℕ → T.P) : Antitone fun n => T.copy (T.pre l n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have e : T.pre l (n + 1) = T.pre l n ++ [l n] := by rw [T.pre_add]; simp [TuningData.pre]
  simp only [e]
  exact T.copy_append_subset _ _

/-- **The necklace statement for `M`.** Along every nest of little copies the diameters tend to `0`, the copies have exactly one common point `Z`, and the centers
converge to `Z`. -/
theorem necklace (l : ℕ → T.P) :
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) ∧
      ∃ Z : M, (⋂ n, T.copy (T.pre l n)) = {Z} ∧
        Tendsto (fun n => T.center (T.pre l n)) atTop (𝓝 (Z : ℂ)) := by
  have hK := fun n => isCompact_copy (T.pre l n)
  have hd := (Research.Nest.tendsto_diam_zero_iff hK (antitone_copy l)).2 fun c hc c' hc' =>
    (kernel_subsingleton l c c' (mem_iInter.1 hc) (mem_iInter.1 hc')).symm
  have hz : ∀ n, T.comp (T.pre l n) ⟨0, zero_mem_M⟩ ∈ T.copy (T.pre l n) := fun n => ⟨_, rfl⟩
  obtain ⟨Z, h1, h2⟩ := Research.Nest.exists_unique_limit hK (fun n => ⟨_, hz n⟩) (antitone_copy l) hd hz
  exact ⟨hd, Z, h1, (continuous_subtype_val.tendsto Z).comp h2⟩

/-- **The necklace statement implies MLC.** -/
theorem locallyConnected_of_necklace (h : ∀ l : ℕ → T.P, (⋂ n, T.copy (T.pre l n)).Subsingleton) :
    LocallyConnectedSpace M := by
  have O := facts
  obtain ⟨E, hE, hY⟩ := Bd.yoc_countable O.ren Yoc.core (Tr.ren Tn.dht O)
  refine locallyConnected_of_forall (Bd.lcAt_of_countable Btt.conn_M hE fun c hcE => ?_)
  by_cases hc : T.InfRen c
  · obtain ⟨l, hl⟩ := hc.exists_itin T
    exact O.fiber c l hl fun c' hc' => h l (mem_iInter.2 hc') (mem_iInter.2 hl)
  · exact hY c hcE hc

/-- The main components of different copies are disjoint. -/
theorem main_disjoint {v w : List T.P} (hvw : v ≠ w) : Disjoint (T.main v) (T.main w) := by
  have key : ∀ (v u : List T.P), u ≠ [] → Disjoint (T.main v) (T.main (v ++ u)) := by
    intro v u hu
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, -, rfl⟩, hy⟩
    rw [T.comp_append] at hy
    have h1 := T.comp_injective _ (Subtype.val_injective hy)
    obtain ⟨i, u, rfl⟩ := List.exists_cons_of_ne_nil hu
    refine facts.tuning.card_disj i (T.comp u y) ?_
    change ((T.comp (i :: u) y : M) : ℂ) ∈ Card
    rw [h1]; exact hx
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, e⟩
  have e' := Subtype.val_injective e
  rcases T.prefix_or_prefix (c := T.comp v x) ⟨x, rfl⟩ ⟨y, e'⟩ with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact Set.disjoint_left.1 (key v u (by rintro rfl; simp at hvw)) ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, e⟩
  · exact Set.disjoint_left.1 (key w u (by rintro rfl; simp at hvw)) ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, e.symm⟩

/-- **Finitely many large primitive copies.** The hypothesis of our area argument (the area of the main component is at least a constant times the square of the
diameter of the copy) holds for the primitive copies, by the external estimate. -/
theorem finite_large_primitive : ∀ ε > 0,
    {w : {w : List T.P // ∃ v i, ¬ T.satellite i ∧ w = v ++ [i]} |
      ε ≤ diam ((↑) '' T.copy w.1 : Set ℂ)}.Finite := by
  obtain ⟨C, hC⟩ := facts.primitive
  set D := |C| + 1 with hD
  have hD0 : 0 < D := by positivity
  choose ψ hψ using facts.tuning.unif
  refine Research.finite_large_of_fat_cores (core := fun w => T.main w.1) (fun w => (hψ w.1).measurable)
    (fun v w h => main_disjoint fun e => h (Subtype.ext e)) isCompact_M.isBounded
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

/-- A nest with infinitely many primitive levels shrinks: the first case, by our area argument. -/
theorem tendsto_diam_of_frequently_primitive (l : ℕ → T.P) (hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)) :
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  have e : ∀ n, T.pre l (n + 1) = T.pre l n ++ [l n] := fun n => by rw [T.pre_add]; simp [TuningData.pre]
  have hdiam : ∀ w : List T.P, diam ((↑) '' T.copy w : Set ℂ) = diam (T.copy w) := fun w => isometry_subtype_coe.diam_image _
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin := finite_large_primitive ε hε
  have hinf : {n | ¬ T.satellite (l n)}.Infinite := Nat.frequently_atTop_iff_infinite.1 hp
  have : ∃ n, ¬ T.satellite (l n) ∧ diam (T.copy (T.pre l (n + 1))) < ε := by
    by_contra! hno
    refine hinf ((hfin.preimage (f := fun n : {n // ¬ T.satellite (l n)} => (⟨T.pre l (n.1 + 1), T.pre l n.1, l n.1, n.2, e n.1⟩ :
      {w : List T.P // ∃ v i, ¬ T.satellite i ∧ w = v ++ [i]})) fun a _ b _ hab => ?_).image Subtype.val |>.subset fun n hn => ?_)
    · have := congrArg (fun w => w.1.length) hab
      simp only [T.pre_length] at this
      exact Subtype.ext (by omega)
    · exact ⟨⟨n, hn⟩, by simpa only [mem_preimage, mem_ofPred_eq, hdiam] using hno n hn, rfl⟩
  obtain ⟨n, -, hn⟩ := this
  refine ⟨n + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  exact (diam_mono (antitone_copy l hm) (isCompact_copy _).isBounded).trans_lt hn

end

end MLC.Necklace

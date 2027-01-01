import MlcUnconditional.TowerCovers
import MlcUnconditional.OuterRing

/-!
# A primitive level of a quadratic polynomial

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11, "Setting". No code of Kurik, no result of Jaswal.

* `isSimplyConnected_green`: the sublevel sets of the Green function are simply connected for `c ∈ M`.
* `tsurf_green`: the surfaces of the tower are `{G < 2 ^ (-t)}` without the bushes.
* **`nest_green`**: a primitive cycle of `z² + c`, `c ∈ M`, is one of a quadratic-like map in the sense of `Nest`. So the theorems on quadratic-like maps apply to polynomials.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

lemma isSimplyConnected_green {c : ℂ} (hc : c ∈ MandelbrotSet) {s : ℝ} (hs : 0 < s) : IsSimplyConnected {z | green_function c z < s} := by
  have hG0 : green_function c 0 < s := by rw [(green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)]; exact hs
  have hO : IsOpen {z | green_function c z < s} := isOpen_lt (continuous_green_function c) continuous_const
  refine TauCeti.isSimplyConnected_of_filledHull_subset hO ⟨⟨0, hG0⟩, isPreconnected_sublevel_green hG0⟩ fun z hz => ?_
  by_contra hzU
  have hE := isPreconnected_superlevel hc hs
  have e : {z | green_function c z < s}ᶜ = {z | s ≤ green_function c z} := by ext w; simp
  have h1 : {z | s ≤ green_function c z} ⊆ connectedComponentIn {z | green_function c z < s}ᶜ z := hE.subset_connectedComponentIn (show s ≤ green_function c z from not_lt.1 hzU) e.symm.subset
  have h2 : Bornology.IsBounded {z | s ≤ green_function c z} := Bornology.IsBounded.subset hz h1
  have h3 : (univ : Set ℂ) ⊆ {z | green_function c z < s} ∪ {z | s ≤ green_function c z} := fun w _ => (lt_or_ge (green_function c w) s : _)
  exact NormedSpace.unbounded_univ ℝ ℂ (((isBounded_sublevel (c := c) s).union h2).subset h3)

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

lemma green_orbit (n : ℕ) (hc : c ∈ MandelbrotSet) : green_function c ((fc c)^[n] c) = 0 := by
  have h1 : (fc c)^[n] c = (fc c)^[n + 1] 0 := by rw [Function.iterate_succ_apply]; congr 1; rw [fc_eq]; ring
  rw [h1, green_iterate, (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc), mul_zero]

/-- The tower of a polynomial. -/
theorem foldTower_green (hc : c ∈ MandelbrotSet) : FoldTower (Homeomorph.refl ℂ) c {z | green_function c z < 1} where
  isOpen := isOpen_lt (continuous_green_function c) continuous_const
  simply := isSimplyConnected_green hc one_pos
  bounded := isBounded_sublevel 1
  sub := fun z hz => by
    have h1 : green_function c (fc c z) < 1 := hz
    rw [green_function_functional_eq] at h1
    show green_function c z < 1
    linarith [green_function_nonneg c z]
  holo := differentiableOn_id
  crit := fun n => by
    show green_function c ((fc c)^[n] c) < 1
    rw [green_orbit n hc]; exact one_pos

lemma foldDisc_green (t : ℕ) : foldDisc (Homeomorph.refl ℂ) c {z | green_function c z < 1} t = {z | green_function c z < (1 / 2) ^ t} := by
  ext z
  show green_function c ((fc c)^[t] z) < 1 ↔ green_function c z < (1 / 2) ^ t
  rw [green_iterate, one_div, inv_pow, ← one_div, lt_div_iff₀' (by positivity)]

/-- **The surfaces of a polynomial.** -/
lemma tsurf_green (t : ℕ) : tsurf (Homeomorph.refl ℂ) c {z | green_function c z < 1} K t = surface c K ((1 / 2) ^ t) := by rw [tsurf, foldDisc_green]; rfl

lemma tsurf_green_zero : tsurf (Homeomorph.refl ℂ) c {z | green_function c z < 1} K 0 = surface c K 1 := by rw [tsurf_green, pow_zero]

/-- **A primitive level of a polynomial.** -/
theorem nest_green (H : PrimCycle (Homeomorph.refl ℂ) c K next) (hc : c ∈ MandelbrotSet) (h3 : 3 ≤ k) (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) (horb : ∀ i j, ∃ n, next^[n] i = j) : Nest (Homeomorph.refl ℂ) c {z | green_function c z < 1} (levelSet c 1) K next where
  tower := foldTower_green hc
  cyc := H
  three := h3
  inD := fun i z hz => by show green_function c z < 1; rw [(green_function_eq_zero_iff_mem_K c z).2 (hKJ i hz)]; exact one_pos
  orb := horb
  outC := isCompact_levelSet 1
  outN := by
    obtain ⟨ψ, h⟩ := exists_isInvBottcher hc
    refine ⟨ψ (exp (1 : ℝ)), ?_⟩
    have hn : ‖exp ((1 : ℝ) : ℂ)‖ = Real.exp 1 := by rw [norm_exp, ofReal_re]
    show green_function c _ = 1
    rw [h.green _ (by rw [hn]; exact Real.one_lt_exp_iff.2 one_pos), hn, Real.log_exp]
  outD := disjoint_left.2 fun z hz h => by
    have h1 : green_function c z = 1 := hz
    have h2 : green_function c z < 1 := h
    rw [h1] at h2; exact lt_irrefl _ h2
  outR := by rw [tsurf_green_zero]; exact exists_ringCov_outer hc (by omega) H.compact H.nontrivial hKJ one_pos
  inner := by
    have h1 : closure (fold (Homeomorph.refl ℂ) c ⁻¹' {z | green_function c z < 1}) ⊆ {z | green_function c z ≤ 1 / 2} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le (continuous_green_function c) continuous_const)
      have h2 : green_function c (fc c z) < 1 := hz
      rw [green_function_functional_eq] at h2
      show green_function c z ≤ 1 / 2
      linarith
    exact h1.trans fun z hz => lt_of_le_of_lt (show green_function c z ≤ 1 / 2 from hz) (by norm_num : (1 : ℝ) / 2 < 1)

/-- The preimages of the surface are in the surface. -/
lemma PrimCycle.mem_surface (H : PrimCycle (Homeomorph.refl ℂ) c K next) {w : ℂ} (hw : fc c w ∈ surface c K 1) : w ∈ surface c K 1 := by
  refine ⟨?_, fun h => hw.2 (H.mapsTo h)⟩
  have h1 : green_function c (fc c w) < 1 := hw.1
  rw [green_function_functional_eq] at h1
  show green_function c w < 1
  linarith

end

end MLC.Waves

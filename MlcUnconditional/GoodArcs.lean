import MlcUnconditional.GreenDomains

/-!
# Arcs that are good at a given time

For stage 7 of `docs/plans/bounded_satellites.md`; Lemma "good arcs" of `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

`f = z² + c`, `K i` are the bushes of a level, `D_t = {G < 2 ^ (-t)}`. The islands of the time `r` are the components of `f^{-r} (⋃ K i)`.

* `exists_islands_iterate`: there are at most `2 ^ r k` islands of the time `r`, and they are full continua.
* **`width_bad_green`**: the simple closed arcs in `D_t` that have a piece at the time `r` that is not trivial, and whose image under `f^r` belongs to a class of width at most `M` in `D_{t - r}`, have together width at most `27 · 2 ^ r k (M + 81 π)`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Quadratic MLC.Tiles

noncomputable section

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ}

/-- **The islands of the time `r`.** -/
theorem exists_islands_iterate (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (r : ℕ) :
    ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k), k ≤ k' ∧ k' ≤ 2 ^ r * k ∧ (∀ a, IsCompact (I a) ∧ IsPreconnected (I a) ∧ IsPreconnected (I a)ᶜ ∧ (I a).Nontrivial ∧ MapsTo (fc c)^[r] (I a) (K (b a))) ∧ (∀ a a', a ≠ a' → Disjoint (I a) (I a')) ∧ ∀ i y, (fc c)^[r] y ∈ K i → ∃ a, b a = i ∧ y ∈ I a := by
  induction r with
  | zero => exact ⟨k, K, id, le_rfl, by simp, fun a => ⟨hK a, hKc a, hKf a, hKn a, fun _ h => h⟩, hKd, fun i y h => ⟨i, rfl, h⟩⟩
  | succ r ih =>
    obtain ⟨k₁, I₁, b₁, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨k₂, I₂, b₂, g1, g2, g3, g4, g5⟩ := exists_islands (c := c) (fun a => (h3 a).1) (fun a => (h3 a).2.1) (fun a => (h3 a).2.2.1) (fun a => (h3 a).2.2.2.1) h4
    refine ⟨k₂, I₂, b₁ ∘ b₂, h1.trans g1, ?_, fun a => ⟨(g3 a).1, (g3 a).2.1, (g3 a).2.2.1, (g3 a).2.2.2.1, fun y hy => ?_⟩, g4, fun i y hy => ?_⟩
    · rw [pow_succ]; nlinarith
    · rw [Function.iterate_succ_apply]; exact (h3 _).2.2.2.2 ((g3 a).2.2.2.2 hy)
    · rw [Function.iterate_succ_apply] at hy
      obtain ⟨a, ha, hya⟩ := h5 i _ hy
      obtain ⟨a', ha', hya'⟩ := g5 a y hya
      exact ⟨a', by rw [Function.comp_apply, ha', ha], hya'⟩

/-- **The arcs that are not good at the time `r`.** `s` is the level of the disc of the images; the arcs are in any domain `Y₁` and between any sets `A` and `B`. -/
theorem width_bad_green (hc : c ∈ MandelbrotSet) (h3 : 3 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) (hinv : MapsTo (fc c) (⋃ i, K i) (⋃ i, K i)) (hcv : c ∈ ⋃ i, K i) (r : ℕ) :
    ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k), k' ≤ 2 ^ r * k ∧ (∀ a, IsCompact (I a) ∧ IsPreconnected (I a) ∧ IsPreconnected (I a)ᶜ ∧ (I a).Nontrivial ∧ MapsTo (fc c)^[r] (I a) (K (b a))) ∧ (∀ a a', a ≠ a' → Disjoint (I a) (I a')) ∧ (∀ i y, (fc c)^[r] y ∈ K i → ∃ a, b a = i ∧ y ∈ I a) ∧
      ∀ (s : ℝ) (Y₁ A B : Set ℂ) (M : ℝ≥0∞), 0 < s →
        width {T | ∃ γ, Bridge Y₁ A B γ ∧ T = γ '' Icc 0 1 ∧ ∃ (x u : ℝ) (a a' : Fin k'), 0 ≤ x ∧ x < u ∧ u ≤ 1 ∧ γ x ∈ I a ∧ γ u ∈ I a' ∧ MapsTo γ (Ioo x u) ((fc c)^[r] ⁻¹' surface c K s) ∧
          ¬ (a = a' ∧ Trivial ((fc c)^[r] ⁻¹' surface c K s) (I a) (piece γ x u)) ∧ pathWidth (surface c K s) (K (b a)) (K (b a')) ((fc c)^[r] ∘ piece γ x u) ≤ M} ≤ (27 * (2 ^ r * k) : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) := by
  classical
  obtain ⟨k', I, b, hk, hk', hI, hId, hfib⟩ := exists_islands_iterate (c := c) hK hKc hKf hKn hKd r
  refine ⟨k', I, b, hk', hI, hId, hfib, fun s Y₁ A B M hs => ?_⟩
  have hG0 : ∀ z ∈ MLC.Quadratic.K c, green_function c z = 0 := fun z hz => (green_function_eq_zero_iff_mem_K c z).2 hz
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hs' : 0 < s / 2 ^ r := div_pos hs h2r
  have hKs : ∀ i, K i ⊆ {z | green_function c z < s} := fun i z hz => by show green_function c z < s; rw [hG0 z (hKJ i hz)]; exact hs
  have hIs : ∀ a, I a ⊆ {z | green_function c z < s / 2 ^ r} := fun a z hz => by
    have h1 := hG0 _ (hKJ _ ((hI a).2.2.2.2 hz))
    rw [green_iterate] at h1
    show green_function c z < s / 2 ^ r
    rw [(mul_eq_zero.1 h1).resolve_left h2r.ne']; exact hs'
  have hIU : ∀ z, (fc c)^[r] z ∈ ⋃ i, K i ↔ z ∈ ⋃ a, I a := fun z => by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨a, -, ha⟩ := hfib i z hi
      exact mem_iUnion.2 ⟨a, ha⟩
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨b a, (hI a).2.2.2.2 ha⟩
  have hpre : (fc c)^[r] ⁻¹' surface c K s = surface c I (s / 2 ^ r) := by
    ext z
    show (green_function c ((fc c)^[r] z) < s ∧ (fc c)^[r] z ∉ ⋃ i, K i) ↔ (green_function c z < s / 2 ^ r ∧ z ∉ ⋃ a, I a)
    rw [hIU, green_iterate, lt_div_iff₀' h2r]
  obtain ⟨z₀, Pa, H⟩ := holedDomain_green hc h3 hK hKc hKf hKn hKd hs hKs
  obtain ⟨z₀', Pa', H'⟩ := holedDomain_green hc (h3.trans hk) (fun a => (hI a).1) (fun a => (hI a).2.1) (fun a => (hI a).2.2.1) (fun a => (hI a).2.2.2.1) hId hs' hIs
  have hinvn : ∀ n, MapsTo (fc c)^[n] (⋃ i, K i) (⋃ i, K i) := fun n => hinv.iterate n
  -- there are points in the surface
  by_cases hne : (surface c K s).Nonempty
  swap
  · -- no arc has such a piece
    refine le_trans (le_of_eq_of_le (b := width (∅ : Set (Set ℂ))) ?_ ?_) bot_le
    · congr 1
      rw [eq_empty_iff_forall_notMem]
      rintro T ⟨γ, -, -, x, u, a, a', -, hxu, -, -, -, hm, -⟩
      have h1 := hm (show (x + u) / 2 ∈ Ioo x u from ⟨by linarith, by linarith⟩)
      exact hne ⟨_, h1⟩
    · exact (width_le_rhoArea (𝒯 := ∅) (ρ := 0) measurable_const fun T hT => absurd hT (notMem_empty T)).trans (by simp [MLC.Research.rhoArea])
  obtain ⟨y, hy⟩ := hne
  obtain ⟨P, hPc, -⟩ := exists_discCov_at H.isOpen H.pieces.bounded hy
  have hP : Dom (surface c K s) P := ⟨H.isOpen, H.connY, hPc⟩
  obtain ⟨e1, e2, e3, e4⟩ : Differentiable ℂ (fc c)^[r] ∧ (∀ y, (fc c)^[r] y ∈ surface c K s → deriv (fc c)^[r] y ≠ 0) ∧ IsCoveringMapOn (fc c)^[r] (surface c K s) ∧ (fc c)^[r] ⁻¹' surface c K s ⊆ surface c K s := by
    have hfc0 : fc c 0 = c := by rw [fc_eq]; ring
    have horb : ∀ j, 1 ≤ j → (fc c)^[j] 0 ∈ ⋃ i, K i := fun j hj => by
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply, hfc0]; exact hinvn n hcv
    refine ⟨(differentiable_fc c).iterate r, fun y hy h0 => ?_, isCoveringMapOn_iterate c r H.isOpen fun j hj _ h => h.2 (horb j hj), fun z hz => ⟨?_, fun h => hz.2 (hinvn r h)⟩⟩
    · obtain ⟨j, hj, h1⟩ := (Research.WDY.deriv_iterate_fc_eq_zero_iff c r y).1 h0
      have h2 : (fc c)^[r] y = (fc c)^[r - j] 0 := by rw [← h1, ← Function.iterate_add_apply]; congr 2; omega
      exact hy.2 (h2 ▸ horb (r - j) (by omega))
    · have h1 : green_function c ((fc c)^[r] z) < s := hz.1
      rw [green_iterate] at h1
      have h2 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      show green_function c z < s
      nlinarith [green_function_nonneg c z]
  have hsurj : Function.Surjective (fc c)^[r] := (show Function.Surjective (fc c) from fun w => exists_fc_eq c w).iterate r
  obtain ⟨P', h1, h2⟩ := exists_cover_preimage hP e1 hsurj e2 e3 e4
  rw [hpre] at h1 ⊢
  refine (width_bad_le H' ⟨H'.isOpen, H'.connY, h1⟩ hP H.ringCov e1.continuous h2 (fun a => (hI a).2.2.2.2) M).trans ?_
  gcongr

end

end MLC.Waves

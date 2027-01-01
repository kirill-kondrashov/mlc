import MlcUnconditional.DiscCapacity
import MlcUnconditional.BushArcs

/-!
# Discs around the bushes of a primitive level

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, the corollary on discs. No code of Kurik, no result of Jaswal.

* **`Nest.exists_discs`**: there is an absolute constant `A`, and for every `k ≥ 3` a constant `C`, such that for every primitive cycle of `k` bushes of a quadratic-like map there are disjoint discs around the bushes in its range in which the capacities of the bushes are at most `A V + C`, where `V` bounds the widths of the vertical arcs.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering

noncomputable section

variable {k : ℕ}

/-- The constant of the discs. -/
def discError (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (96 * Real.pi) * ((27 * k : ℕ) * (primM k (27 * k) + ENNReal.ofReal (81 * Real.pi)) + 100 * primError k (3166 * k) (primM k (27 * k))) + ENNReal.ofReal (128 * Real.pi ^ 2 * k ^ 2)

lemma discError_ne_top (k : ℕ) : discError k ≠ ⊤ := by
  have h1 : primM k (27 * k) + ENNReal.ofReal (81 * Real.pi) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨primM_ne_top _ _, ENNReal.ofReal_ne_top⟩
  have h2 : primError k (3166 * k) (primM k (27 * k)) ≠ ⊤ := by
    unfold primError
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h1, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h1, ENNReal.mul_ne_top (by norm_num) h2⟩), ENNReal.ofReal_ne_top⟩

/-- **Discs around the bushes of a primitive level.** -/
theorem Nest.exists_discs : ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ), 3 ≤ k → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Δ Γ : Set ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k), Nest ω c Δ Γ K next →
    ∃ O : Fin k → Set ℂ, (∀ i, IsOpen (O i) ∧ IsSimplyConnected (O i) ∧ K i ⊆ O i ∧ O i ⊆ Δ) ∧ (∀ i j, i ≠ j → Disjoint (O i) (O j)) ∧
      ∃ t ≤ 27 * k, ∀ (t₁ : ℕ) (V : ℝ≥0∞), t + 3166 * k ≤ t₁ → (∀ i, width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K i)) ≤ V) → ∀ i, cap (K i) (O i) ≤ ENNReal.ofReal A * V + C ∧ ∀ g, AnnGen (tsurf ω c Δ K 0) (K i) g → ENNReal.ofReal (Real.log g) ≤ ENNReal.ofReal A * V + C := by
  obtain ⟨A, hA, hcap⟩ := cap_bushDisc_le
  have hpi := Real.pi_pos
  refine ⟨2 * (A + 1) * (96 * Real.pi * 43), by positivity, fun k h3 => ⟨ENNReal.ofReal (2 * (A + 1)) * discError k, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (discError_ne_top k), fun ω c Δ Γ K next N' => ?_⟩⟩
  have hmono := primM_mono (k := k) (by omega)
  have H := N'.cyc
  obtain ⟨P₀, P₁, Pa, l, S, hR, h⟩ := N'.exists_frame
  obtain ⟨t, ht, n, q, L, N, xs, ys, W, hr, hX⟩ := h (primM k) le_rfl (fun t => le_rfl) hmono
  have hDt : ∀ t₁, ∃ (E : Set ℂ) (U : Bool → Set ℂ) (e : ZMod k → Fin k), PrimLevel ω c Δ Γ K next P₀ P₁ Pa l t (primM k t) q L N xs ys t₁ E U e := fun t₁ => by
    obtain ⟨E, U, e, X⟩ := hX t₁
    exact ⟨E, U, e, N', S, W, hr, X⟩
  obtain ⟨E, U, e, D₀⟩ := hDt 0
  obtain ⟨z₀, HD⟩ := D₀.exists_holed_one
  have hYo : IsOpen (tsurf ω c Δ K 0) := HD.isOpen
  -- the annular coverings
  have hcov : ∀ i, IsDiscCov (Pa i) (ball 0 1) (tsurf ω c Δ K 0) := fun i => (hR i).cov
  have hex : ∀ i, ∃ g, RingEnd (Pa i ∘ uncayley) (tsurf ω c Δ K 0) (K i) g ∧ IsGen (Pa i ∘ uncayley) g := fun i => by
    obtain ⟨l', hl'⟩ := (hR i).ring
    exact exists_generator (hcov i) hl'
  choose g hg hgen using hex
  have hS : ∀ i : Fin k, (Fin.cons P₁ Pa : Fin (k + 1) → ℂ → ℂ) i.succ = Pa i := fun i => rfl
  have hmeet : ∀ i j : Fin k, ∀ z ∈ quad, ∀ w ∈ quad, (Pa i ∘ uncayley) z = (Pa j ∘ uncayley) w → i = j ∧ ∃ c : ℝ, 0 < c ∧ w = c * z ∧ ∀ y ∈ upper, (Pa i ∘ uncayley) (c * y) = (Pa i ∘ uncayley) y := fun i j z hz w hw he => by
    obtain ⟨h1, h2⟩ := quad_meet S (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) hz hw he
    exact ⟨Fin.succ_injective _ h1, h2⟩
  have hKY : ∀ i, IsOpen (K i ∪ tsurf ω c Δ K 0) := fun i => by
    have e1 : K i ∪ tsurf ω c Δ K 0 = Δ \ ⋃ j : {j // j ≠ i}, K j := by
      ext z; constructor
      · rintro (hz | ⟨h1, h2⟩)
        · refine ⟨N'.inD i hz, fun h4 => ?_⟩
          obtain ⟨⟨j, hj⟩, h5⟩ := mem_iUnion.1 h4
          exact disjoint_left.1 (H.disj j i hj) h5 hz
        · exact ⟨h1, fun h4 => by obtain ⟨⟨j, hj⟩, h5⟩ := mem_iUnion.1 h4; exact h2 (mem_iUnion.2 ⟨j, h5⟩)⟩
      · rintro ⟨h1, h2⟩
        by_cases hz : z ∈ K i
        · exact .inl hz
        · refine .inr ⟨h1, fun h4 => ?_⟩
          obtain ⟨j, hj⟩ := mem_iUnion.1 h4
          by_cases hji : j = i
          · exact hz (hji ▸ hj)
          · exact h2 (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
    rw [e1]
    exact N'.tower.isOpen.sdiff (isClosed_iUnion_of_finite fun j => (H.compact j).isClosed)
  have hpi2 : 0 < Real.pi / 2 := by positivity
  have hRm : ∀ i, MapsTo (Pa i ∘ uncayley) upper (tsurf ω c Δ K 0) := fun i => (hcov i).halfPlane.2.1
  refine ⟨fun i => bushDisc (Pa i ∘ uncayley) (K i) (Real.pi / 2), fun i => ⟨isOpen_bushDisc (hcov i) (hg i) (hKY i) hpi2, isSimplyConnected_bushDisc (hcov i) (hg i) (hKY i) (HD.off i) (H.compact i) (H.conn i) (H.full i) (H.nonempty i) fun z hz w hw he => (hmeet i i z hz w hw he).2, subset_union_left, ?_⟩, fun i j hij => ?_, t, ht, fun t₁ V ht₁ hV i => ?_⟩
  · rintro _ (hz | ⟨z, hz, rfl⟩)
    · exact N'.inD i hz
    · exact (hRm i hz.1).1
  · rw [disjoint_left]
    rintro y (hy | ⟨z, hz, rfl⟩) (hy' | ⟨w, hw, e'⟩)
    · exact disjoint_left.1 (H.disj i j hij) hy hy'
    · exact disjoint_left.1 (HD.off i) hy (e' ▸ hRm j hw.1)
    · exact disjoint_left.1 (HD.off j) hy' (hRm i hz.1)
    · have hql : quad = low (Real.pi / 2) := quad_eq
      exact hij (hmeet i j z (hql ▸ hz) w (hql ▸ hw) e'.symm).1
  -- the capacities
  obtain ⟨E, U, e, D⟩ := hDt t₁
  obtain ⟨i₀, hi₀⟩ := exists_narrow HD N'.tower.isOpen.isClosed_compl D.frame.dom H.conn H.nontrivial
  have h1 : ENNReal.ofReal (Real.log (g i₀)) ≤ ENNReal.ofReal (96 * Real.pi) * width (leaving (tsurf ω c Δ K 0) Δᶜ K i₀) + ENNReal.ofReal (128 * Real.pi ^ 2 * k ^ 2) := hi₀ _ (hg i₀) (hgen i₀)
  have h2 : width (leaving (tsurf ω c Δ K 0) Δᶜ K i₀) ≤ 43 * V + ((27 * k : ℕ) * (primM k (27 * k) + ENNReal.ofReal (81 * Real.pi)) + 100 * primError k (3166 * k) (primM k (27 * k))) := by
    have h3' := D.leaving_le (by omega : t ≤ t₁) (by omega) i₀
    have h4 := D.horizontal_le ht₁ le_rfl (primM_ne_top _ _) hV i₀
    have h5 : primError k (3166 * k) (primM k t) ≤ primError k (3166 * k) (primM k (27 * k)) := by
      unfold primError; gcongr; exact hmono ht
    calc _ ≤ V + ((27 * k : ℕ) * (primM k (27 * k) + ENNReal.ofReal (81 * Real.pi)) + (42 * V + 100 * primError k (3166 * k) (primM k (27 * k)))) := by
          refine h3'.trans (add_le_add (hV i₀) (add_le_add ?_ (h4.trans ?_)))
          · gcongr; exact hmono ht
          · gcongr
      _ = _ := by ring
  have h3' : ENNReal.ofReal (Real.log (g i₀)) ≤ ENNReal.ofReal (96 * Real.pi * 43) * V + discError k := by
    calc _ ≤ ENNReal.ofReal (96 * Real.pi) * (43 * V + ((27 * k : ℕ) * (primM k (27 * k) + ENNReal.ofReal (81 * Real.pi)) + 100 * primError k (3166 * k) (primM k (27 * k)))) + ENNReal.ofReal (128 * Real.pi ^ 2 * k ^ 2) := h1.trans (by gcongr)
      _ = _ := by
        rw [discError, mul_add, ← mul_assoc, add_assoc]
        congr 2
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 96 * Real.pi by positivity), ENNReal.ofReal_ofNat]
  have h4 : Real.log (g i) ≤ 2 * Real.log (g i₀) := by
    have h5 := gen_all N' HD.connY hcov hg hgen i i₀
    have h6 := Real.log_le_log (one_pos.trans (hg i).one_lt) h5
    rwa [Real.log_pow, Nat.cast_ofNat] at h6
  have h5 := hcap (hcov i) (hg i) (hKY i) (HD.off i) HD.pieces.bounded (H.compact i) (H.nonempty i) (fun z hz w hw he => (hmeet i i z hz w hw he).2) (hgen i)
  have h6 : 0 < Real.log (g i₀) := Real.log_pos (hg i₀).one_lt
  -- both bounds
  have key : ∀ x : ℝ, x ≤ 2 * (A + 1) * Real.log (g i₀) → ENNReal.ofReal x ≤ ENNReal.ofReal (2 * (A + 1) * (96 * Real.pi * 43)) * V + ENNReal.ofReal (2 * (A + 1)) * discError k := fun x hx => by
    calc ENNReal.ofReal x ≤ ENNReal.ofReal (2 * (A + 1) * Real.log (g i₀)) := ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal (2 * (A + 1)) * ENNReal.ofReal (Real.log (g i₀)) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (2 * (A + 1)) * (ENNReal.ofReal (96 * Real.pi * 43) * V + discError k) := by gcongr
      _ = _ := by rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨h5.trans (key _ (by nlinarith)), fun g' hg' => key _ ?_⟩
  rw [hg'.unique ⟨Pa i, hcov i, hg i, hgen i⟩ HD.isOpen HD.connY]
  nlinarith

end

end MLC.Waves

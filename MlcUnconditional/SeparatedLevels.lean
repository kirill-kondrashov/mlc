import MlcUnconditional.TameTypes
import MlcUnconditional.LevelRings

/-!
# Levels whose range avoids the other small Julia sets

For stage 9 of `docs/plans/bounded_satellites.md`: part (II) of Proposition 2.7 of Dudko and Lyubich. No code of Kurik, no result of Jaswal; the measurable Riemann mapping theorem is that of `NoWanderingDomains` (Li and Luo).

At a satellite level the small Julia sets of one level touch each other, so the range of the level cannot avoid the others. It can avoid the images of the small Julia set of the *next* level (the bushes of the paper).

* `TameFamily ρ S q V u`: a set `S` of parameters closed under straightening, with a first level chosen for each, with one bound `ρ`, and such that the range of the first level avoids the images `f^j(L)`, `q ∤ j`, of the small Julia set `L` of the second level.
* **`exists_separated_growth`**: then at every level `n` the range avoids the images `f^j(L)`, `p ∤ j`, of the small Julia set `L` of the next level, and the energy is at most `Δⁿ E₀`.
* **`exists_separated_rings`**: so the range contains a ring around the small Julia set of width less than `Δⁿ E₀`.

That the parameters of bounded type are in such a family is open here (compactness).
-/

open Set Filter Topology Metric
open MLC.Quadratic MLC.Foundations.Riem MLC.Waves
open scoped ENNReal

namespace MLC.Qc

/-- **A tame family**, with second levels that are separated. -/
structure TameFamily (ρ : ℝ) (S : Set ℂ) (q : ℂ → ℕ) (V : ℂ → Set ℂ) (u : ℂ → ℂ → ℂ) : Prop where
  first : ∀ c ∈ S, FirstLevel ρ c (q c) (V c) (u c)
  next : ∀ c ∈ S, ∀ c' h, c' ∈ MandelbrotSet → StraightBy c c' (q c) (V c) h → c' ∈ S ∧ ∀ j, ¬ q c ∣ j → ∀ z ∈ V c, h z ∈ stay c' (q c') (V c') → (fc c)^[j] z ∉ V c

/-- **Growth with separation.** -/
theorem exists_separated_growth {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ∃ Δ E₀ : ℝ≥0∞, Δ ≠ ⊤ ∧ E₀ ≠ ⊤ ∧ ∀ (S : Set ℂ) (q : ℂ → ℕ) (V : ℂ → Set ℂ) (u : ℂ → ℂ → ℂ), TameFamily ρ S q V u → ∀ n : ℕ, ∀ c ∈ S,
    ∃ (p m : ℕ) (U V₂ : Set ℂ), 2 ^ (n + 1) ≤ p ∧ 2 ≤ m ∧ Thick c p U 1 (Δ ^ n * E₀) ∧ (∃ E, Thick c (p * m) V₂ 1 E) ∧ stay c (p * m) V₂ ⊆ stay c p U ∧ stay c (p * m) V₂ ⊆ stay c (q c) (V c) ∧
      ∀ j, ¬ p ∣ j → ∀ z ∈ stay c (p * m) V₂, (fc c)^[j] z ∉ U := by
  obtain ⟨Δ, hΔ, H⟩ := exists_step hρ0 hρ1
  obtain ⟨E₀, hE₀, hcap⟩ := exists_capLt_ball hρ0 hρ1
  refine ⟨Δ, E₀, hΔ, hE₀, fun S q V u hF n => ?_⟩
  -- the small Julia sets of a deeper level are in the one of the first level
  have hdeep : ∀ (c c' : ℂ) (h : ℂ → ℂ) (p' : ℕ) (V' : Set ℂ) (E' : ℝ≥0∞), 1 ≤ p' → StraightBy c c' (q c) (V c) h → Thick c' p' V' 1 E' → V c ∩ h ⁻¹' stay c' p' V' ⊆ stay c (q c) (V c) := by
    rintro c c' h p' V' E' hp' ⟨D, t₀, -, -, -, -, hK, -⟩ hT z ⟨hz, hz'⟩
    exact (hK z hz).mpr ((green_function_eq_zero_iff_mem_K c' _).mp (hT.green_eq_zero hp' hz'))
  induction n with
  | zero =>
    intro c hc
    have h1 := hF.first c hc
    obtain ⟨E, hT⟩ := h1.thick
    obtain ⟨c', h, hc', hs, hstep⟩ := H c (q c) (V c) 1 E (u c) (by linarith [h1.two_le]) hT h1.conformal h1.zero h1.small h1.crit
    obtain ⟨hcS, hsep⟩ := hF.next c hc c' h hc' hs
    have h2 := hF.first c' hcS
    obtain ⟨E', hT'⟩ := h2.thick
    have hq' : 1 ≤ q c' := by linarith [h2.two_le]
    obtain ⟨V₂, -, hV₂, hst⟩ := hstep (q c') (V c') E' hq' hT'
    have hd := hdeep c c' h (q c') (V c') E' hq' hs hT'
    refine ⟨q c, q c', V c, V₂, by simpa using h1.two_le, h2.two_le, by rw [pow_zero, one_mul]; exact h1.thick_of_cap hcap, ⟨_, hV₂⟩, hst ▸ hd, hst ▸ hd, fun j hj z hz => ?_⟩
    rw [hst] at hz
    exact hsep j hj z hz.1 hz.2
  | succ n ih =>
    intro c hc
    have h1 := hF.first c hc
    obtain ⟨E, hT⟩ := h1.thick
    have hq : 1 ≤ q c := by linarith [h1.two_le]
    obtain ⟨c', h, hc', hs, hstep⟩ := H c (q c) (V c) 1 E (u c) hq hT h1.conformal h1.zero h1.small h1.crit
    obtain ⟨hcS, hsep⟩ := hF.next c hc c' h hc' hs
    obtain ⟨p', m, U', V₂', hp', hm, hU', ⟨E', hV₂'⟩, hL1, hL2, hL3⟩ := ih c' hcS
    have hp1 : 1 ≤ p' := Nat.one_le_two_pow.trans hp'
    have hpm : 1 ≤ p' * m := Nat.mul_pos hp1 (by linarith)
    obtain ⟨U, hUs, hU, hUst⟩ := hstep p' U' _ hp1 hU'
    obtain ⟨V₂, -, hV₂, hst⟩ := hstep (p' * m) V₂' E' hpm hV₂'
    rw [← mul_assoc] at hV₂ hst
    refine ⟨q c * p', m, U, V₂, ?_, hm, ?_, ⟨_, hV₂⟩, ?_, ?_, fun j hj z hz hzU => ?_⟩
    · rw [pow_succ']; exact Nat.mul_le_mul h1.two_le hp'
    · rw [pow_succ', mul_assoc]; exact hU
    · rw [hst, hUst]; exact inter_subset_inter_right _ (preimage_mono hL1)
    · rw [hst]; exact hdeep c c' h (p' * m) V₂' E' hpm hs hV₂'
    · rw [hst] at hz
      by_cases hqj : q c ∣ j
      · obtain ⟨i, rfl⟩ := hqj
        obtain ⟨D, t₀, HC, -⟩ := hs
        have hG := hV₂'.green_eq_zero hpm hz.2
        have h2 := (HC.iterate_of_zero hz.1 hG i).2
        refine hL3 i (fun h3 => hj (Nat.mul_dvd_mul_left _ h3)) (h z) hz.2 ?_
        rw [← h2]; exact (hUs hzU).2
      · exact hsep j hqj z hz.1 (hL2 hz.2) (hUs hzU).1

/-- **The rings of the levels**: their widths grow at most exponentially, and they avoid the other small Julia sets of the next level. -/
theorem exists_separated_rings {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ∃ Δ E₀ : ℝ≥0∞, Δ ≠ ⊤ ∧ E₀ ≠ ⊤ ∧ ∀ (S : Set ℂ) (q : ℂ → ℕ) (V : ℂ → Set ℂ) (u : ℂ → ℂ → ℂ), TameFamily ρ S q V u → ∀ n : ℕ, ∀ c ∈ S,
    ∃ (p m : ℕ) (U V₂ : Set ℂ) (φ : ℂ → ℂ) (r : ℝ) (H : Set ℂ) (a : ℝ) (ψ : ℂ → ℂ), 2 ^ (n + 1) ≤ p ∧ 2 ≤ m ∧ (∃ E, Thick c p U 1 E) ∧ (∃ E, Thick c (p * m) V₂ 1 E) ∧ (∀ j, ¬ p ∣ j → ∀ z ∈ stay c (p * m) V₂, (fc c)^[j] z ∉ U) ∧
      IsConformalOntoDisc U φ ∧ φ 0 = 0 ∧ InnerSet r H ∧ φ '' stay c p U ⊆ H ∧ φ '' stay c (p * m) V₂ ⊆ H ∧
      0 < a ∧ DifferentiableOn ℂ ψ (cover H) ∧ BijOn ψ (cover H) (strip a) ∧ (∀ z ∈ cover H, ψ (z + 1) = ψ z + 1) ∧ ENNReal.ofReal (1 / a) < Δ ^ n * E₀ := by
  obtain ⟨Δ, E₀, hΔ, hE, HG⟩ := exists_separated_growth hρ0 hρ1
  refine ⟨Δ, E₀, hΔ, hE, fun S q V u hF n c hc => ?_⟩
  obtain ⟨p, m, U, V₂, hp, hm, hU, hV₂, hL, -, hsep⟩ := HG S q V u hF n c hc
  obtain ⟨φ, r, H, h1, h2, h3, h4, a, ψ, h5, h6, h7, h8, h9⟩ := hU.exists_ring_width (Nat.one_le_two_pow.trans hp)
  exact ⟨p, m, U, V₂, φ, r, H, a, ψ, hp, hm, ⟨_, hU⟩, hV₂, hsep, h1, h2, h3, h4, (image_mono hL).trans h4, h5, h6, h7, h8, h9⟩

end MLC.Qc

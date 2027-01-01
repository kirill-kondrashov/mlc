import MlcUnconditional.AnnularCover
import MlcUnconditional.DiscTranslation
import MlcUnconditional.GeodesicCores

/-!
# A bounded plane domain is covered by the half plane, with real Möbius maps

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* `exists_moebius`: in the coordinate `cayley 1` every automorphism of the disc is a real Möbius map; the matrix is explicit.
* **`exists_halfPlane_cover`**: a bounded plane domain `Y` has a holomorphic map `Q` of the upper half plane into it, through a given point, without critical points, such that two points with the same image are moved to each other by a real Möbius map `m` with `Q ∘ m = Q`, and `m` has no fixed point unless the two points are equal.

This is one part of a `MarkedCover` (`SurfaceCores.lean`). The other part, the intervals of the line that lie over the holes of `Y`, is in `MarkedIntervals.lean` and `HoleMarks.lean`.
-/

open Set Metric Complex
open scoped ComplexConjugate

namespace MLC.Waves

open MLC.Foundations MLC.Foundations.Riem

noncomputable section

/-- The inverse of `cayley 1`. -/
def uncayley (w : ℂ) : ℂ := (2 * I * w + 1) / (2 * I * w - 1)

lemma uncayley_den {w : ℂ} (hw : w ∈ upper) : 2 * I * w - 1 ≠ 0 := fun h => by
  have hw' : 0 < w.im := hw
  have := congrArg re h
  simp [mul_assoc] at this
  linarith

lemma cayley_uncayley {w : ℂ} (hw : w ∈ upper) : cayley 1 (uncayley w) = w := by
  have h := uncayley_den hw
  have e : uncayley w - 1 = 2 / (2 * I * w - 1) := by rw [uncayley, div_sub_one h]; congr 1; ring
  rw [cayley, e, one_div_div]
  linear_combination -w * I_mul_I

lemma uncayley_mem {w : ℂ} (hw : w ∈ upper) : uncayley w ∈ ball (0 : ℂ) 1 := by
  obtain ⟨z, hz, h⟩ := (bijOn_cayley (ζ₁ := 1) norm_one).surjOn hw
  have h1 : z - 1 ≠ 0 := fun h0 => by
    rw [sub_eq_zero.1 h0, mem_ball_zero_iff, norm_one] at hz; exact lt_irrefl _ hz
  have h2 := uncayley_den hw
  have : uncayley w = z := by
    rw [uncayley, div_eq_iff h2, ← h, cayley]
    field_simp
    linear_combination (z ^ 2 - 1) * I_sq
  rw [this]; exact hz

/-- **Automorphisms of the disc are real Möbius maps of the half plane.** -/
theorem exists_moebius {g : ℂ → ℂ} (hg : Hyp.IsDiscAut g) : ∃ m : Moebius, ∀ z ∈ ball (0 : ℂ) 1, cayley 1 (g z) = m.onPlane (cayley 1 z) := by
  obtain ⟨c, a, hc, ha, hgf⟩ := Hyp.isDiscAut_iff.1 hg
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
  have hen : ‖e‖ = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by rw [← norm_pow, he, hc]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 h1
  have hs : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set s := Real.sqrt (1 - ‖a‖ ^ 2) with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 hs
  have hs2 : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt hs.le
  set α : ℂ := e / s with hα
  set β : ℂ := -(a * e) / s with hβ
  have hdet : normSq α - normSq β = 1 := by
    rw [hα, hβ, normSq_div, normSq_div, normSq_neg, normSq_mul, normSq_ofReal, normSq_eq_norm_sq, normSq_eq_norm_sq, hen, ← pow_two, hs2]
    field_simp
  refine ⟨⟨α.re + β.re, (α.im - β.im) / 2, -2 * (α.im + β.im), α.re - β.re, ?_⟩, fun z hz => ?_⟩
  · rw [normSq_apply, normSq_apply] at hdet; linarith
  -- the map with the matrix `(α, β; conj β, conj α)`
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hee : e * conj e = 1 := by rw [mul_conj, normSq_eq_norm_sq, hen]; norm_num
  have he0 : conj e ≠ 0 := right_ne_zero_of_mul_eq_one hee
  have hd1 := one_sub_conj_mul_ne_zero ha hz1
  have eα : conj α = conj e / s := by rw [hα, map_div₀, conj_ofReal]
  have eβ : conj β = -(conj a * conj e) / s := by rw [hβ, map_div₀, conj_ofReal, map_neg, map_mul]
  have eD : conj β * z + conj α = conj e * (1 - conj a * z) / s := by rw [eα, eβ]; ring
  have hD : conj β * z + conj α ≠ 0 := by rw [eD]; exact div_ne_zero (mul_ne_zero he0 hd1) hsc
  have hgz : g z * (conj β * z + conj α) = α * z + β := by
    have h1 : g z * (1 - conj a * z) = c * (z - a) := by
      rw [hgf z hz1, mul_assoc]; congr 1; exact div_mul_cancel₀ _ hd1
    rw [eD, hα, hβ]
    field_simp
    linear_combination conj e * h1 - conj e * (z - a) * he + e * (z - a) * hee
  have hz2 : z - 1 ≠ 0 := fun h0 => by rw [sub_eq_zero.1 h0, norm_one] at hz1; exact lt_irrefl _ hz1
  have hg2 : g z - 1 ≠ 0 := fun h0 => by
    have := mem_ball_zero_iff.1 (hg.mapsTo hz)
    rw [sub_eq_zero.1 h0, norm_one] at this; exact lt_irrefl _ this
  have hN : (g z - 1) * (conj β * z + conj α) = (α - conj β) * z + (β - conj α) := by linear_combination hgz
  have hN0 : (α - conj β) * z + (β - conj α) ≠ 0 := hN ▸ mul_ne_zero hg2 hD
  have w1 : cayley 1 z * (z - 1) = -(I / 2) * (z + 1) := by rw [cayley]; field_simp; ring
  have w2 : cayley 1 (g z) * ((α - conj β) * z + (β - conj α)) = -(I / 2) * ((α + conj β) * z + (β + conj α)) := by
    rw [← hN]
    have h2 : cayley 1 (g z) * (g z - 1) = -(I / 2) * (g z + 1) := by rw [cayley]; field_simp; ring
    linear_combination (conj β * z + conj α) * h2 - (I / 2) * hgz
  -- the real coefficients
  have cp : ((α.re + β.re : ℝ) : ℂ) = (α + conj α + β + conj β) / 2 := by refine Complex.ext ?_ ?_ <;> simp; ring
  have cq : (((α.im - β.im) / 2 : ℝ) : ℂ) = -(I / 4) * (α - conj α - β + conj β) := by refine Complex.ext ?_ ?_ <;> simp; ring
  have cr : ((-2 * (α.im + β.im) : ℝ) : ℂ) = I * (α - conj α + β - conj β) := by refine Complex.ext ?_ ?_ <;> simp; ring
  have cs : ((α.re - β.re : ℝ) : ℂ) = (α + conj α - β - conj β) / 2 := by refine Complex.ext ?_ ?_ <;> simp; ring
  set w := cayley 1 z with hw
  have hden : ((-2 * (α.im + β.im) : ℝ) : ℂ) * w + ((α.re - β.re : ℝ) : ℂ) ≠ 0 := by
    intro h0
    refine hN0 ?_
    have : (((-2 * (α.im + β.im) : ℝ) : ℂ) * w + ((α.re - β.re : ℝ) : ℂ)) * (z - 1) = (α - conj β) * z + (β - conj α) := by
      rw [cr, cs]
      linear_combination I * (α - conj α + β - conj β) * w1 - (1 / 2) * (α - conj α + β - conj β) * (z + 1) * I_sq
    rw [← this, h0, zero_mul]
  rw [Moebius.onPlane, eq_div_iff hden, cp, cq, cr, cs]
  refine mul_right_cancel₀ hz2 ?_
  have h3 : (I * (α - conj α + β - conj β) * w + (α + conj α - β - conj β) / 2) * (z - 1) = (α - conj β) * z + (β - conj α) := by
    linear_combination I * (α - conj α + β - conj β) * w1 - (1 / 2) * (α - conj α + β - conj β) * (z + 1) * I_sq
  rw [mul_assoc, h3, w2]
  linear_combination -((α + conj α + β + conj β) / 2) * w1

lemma uncayley_cayley {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : uncayley (cayley 1 z) = z := by
  have h1 := (bijOn_cayley (ζ₁ := 1) norm_one).mapsTo hz
  exact (bijOn_cayley (ζ₁ := 1) norm_one).injOn (uncayley_mem h1) hz (cayley_uncayley h1)

/-- **A covering by the disc in the coordinate of the half plane.** -/
theorem IsDiscCov.halfPlane {P : ℂ → ℂ} {Y : Set ℂ} (hP : IsDiscCov P (ball 0 1) Y) :
    DifferentiableOn ℂ (P ∘ uncayley) upper ∧ MapsTo (P ∘ uncayley) upper Y ∧ (∀ w ∈ upper, deriv (P ∘ uncayley) w ≠ 0) ∧
      ∀ z ∈ upper, ∀ w ∈ upper, (P ∘ uncayley) z = (P ∘ uncayley) w → ∃ m : Moebius, m.onPlane z = w ∧ (∀ v ∈ upper, (P ∘ uncayley) (m.onPlane v) = (P ∘ uncayley) v) ∧ ((∃ v ∈ upper, m.onPlane v = v) → ∀ v ∈ upper, m.onPlane v = v) := by
  have hinv := fun z hz => uncayley_cayley (z := z) hz
  have hder : ∀ w ∈ upper, HasDerivAt uncayley (-(4 * I) / (2 * I * w - 1) ^ 2) w := fun w hw => by
    have h1 : HasDerivAt (fun w : ℂ => 2 * I * w + 1) (2 * I) w := by simpa using ((hasDerivAt_id w).const_mul (2 * I)).add_const 1
    have h2 : HasDerivAt (fun w : ℂ => 2 * I * w - 1) (2 * I) w := by simpa using ((hasDerivAt_id w).const_mul (2 * I)).sub_const 1
    refine (h1.div h2 (uncayley_den hw)).congr_deriv ?_
    congr 1; ring
  have hhol : DifferentiableOn ℂ uncayley upper := fun w hw => (hder w hw).differentiableAt.differentiableWithinAt
  refine ⟨hP.holo.comp hhol fun w hw => uncayley_mem hw, fun w hw => hP.maps (uncayley_mem hw), fun w hw => ?_, fun z hz w hw e => ?_⟩
  · have h1 := (hP.holo.differentiableAt (hP.isOpen.mem_nhds (uncayley_mem hw))).hasDerivAt.comp w (hder w hw)
    rw [h1.deriv]
    exact mul_ne_zero (hP.ne _ (uncayley_mem hw)) (div_ne_zero (neg_ne_zero.2 (mul_ne_zero (by norm_num) I_ne_zero)) (pow_ne_zero 2 (uncayley_den hw)))
  · obtain ⟨g, g1, g2, g3, g4⟩ := hP.exists_deck (uncayley_mem hz) (uncayley_mem hw) e
    obtain ⟨m, hm⟩ := exists_moebius g1
    have hm' : ∀ v ∈ upper, m.onPlane v = cayley 1 (g (uncayley v)) := fun v hv => by rw [hm _ (uncayley_mem hv), cayley_uncayley hv]
    refine ⟨m, by rw [hm' z hz, g3, cayley_uncayley hw], fun v hv => ?_, ?_⟩
    · rw [Function.comp_apply, Function.comp_apply, hm' v hv, hinv _ (g1.mapsTo (uncayley_mem hv)), g2 _ (uncayley_mem hv)]
    · rintro ⟨v, hv, hfix⟩ x hx
      have h1 : g (uncayley v) = uncayley v := by
        rw [hm' v hv] at hfix
        rw [← hinv _ (g1.mapsTo (uncayley_mem hv)), hfix]
      have h2 : uncayley z = uncayley w := by
        by_contra hne
        exact g4 hne _ (uncayley_mem hv) h1
      -- a deck transformation with a fixed point is the identity
      have h3 := hP.unique g1.differentiableOn differentiableOn_id g1.mapsTo (fun x hx => g2 x hx) (uncayley_mem hv) h1 (uncayley_mem hx)
      rw [hm' x hx, h3]; exact cayley_uncayley hx

/-- **A bounded plane domain is covered by the half plane.** -/
theorem exists_halfPlane_cover {Y : Set ℂ} (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) {y : ℂ} (hy : y ∈ Y) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q upper ∧ MapsTo Q upper Y ∧ (∃ w ∈ upper, Q w = y) ∧ (∀ w ∈ upper, deriv Q w ≠ 0) ∧
      ∀ z ∈ upper, ∀ w ∈ upper, Q z = Q w → ∃ m : Moebius, m.onPlane z = w ∧ (∀ v ∈ upper, Q (m.onPlane v) = Q v) ∧ ((∃ v ∈ upper, m.onPlane v = v) → ∀ v ∈ upper, m.onPlane v = v) := by
  obtain ⟨P, hP, hP0⟩ := exists_discCov_at hY hYb hy
  obtain ⟨h1, h2, h3, h4⟩ := hP.halfPlane
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  exact ⟨P ∘ uncayley, h1, h2, ⟨cayley 1 0, (bijOn_cayley (ζ₁ := 1) norm_one).mapsTo h0, by rw [Function.comp_apply, uncayley_cayley h0, hP0]⟩, h3, h4⟩

end

end MLC.Waves

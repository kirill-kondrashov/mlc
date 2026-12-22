import Mlc.Foundations.FWindJordan
/-!
# Jordan curves with a straight segment separate the plane

`windingNumber_jump_segment`: if a loop consists of the straight segment `[a, b]` followed by a
path `A` from `b` back to `a` avoiding the midpoint `m` of `[a, b]`, there are two points near `m`
off the loop whose winding numbers differ by one.

`jordan_segment_not_isPreconnected` (**easier half of the Jordan curve theorem** for Jordan curves
containing a straight segment, such as polygons): for a Jordan curve `[a, b] · A` (a loop injective
on `[0, 1)`), the complement of the curve is not preconnected, and some point of the complement
has nonzero winding number.
-/

open Complex Set Topology Metric
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- The straight segment from `a` to `b`. -/
def segPath (a b : ℂ) : Path a b where
  toFun t := a + (t : ℝ) * (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem segPath_apply (a b : ℂ) (t : 𝕀) : segPath a b t = a + (t : ℝ) * (b - a) := rfl

/-- **Winding numbers jump by one across a straight piece of a loop.** -/
theorem windingNumber_jump_segment {a b : ℂ} (hab : a ≠ b) (A : Path b a)
    (hA : ∀ t, A t ≠ (a + b) / 2) :
    ∃ p q : ℂ, (∀ t, ((segPath a b).trans A) t ≠ p) ∧ (∀ t, ((segPath a b).trans A) t ≠ q) ∧
      windingNumber ((segPath a b).trans A).toContinuousMap p =
        windingNumber ((segPath a b).trans A).toContinuousMap q + 1 := by
  set m := (a + b) / 2 with hm
  set h := (b - a) / 2 with hh
  have hh0 : h ≠ 0 := by
    rw [hh]; exact div_ne_zero (sub_ne_zero.mpr hab.symm) two_ne_zero
  have hφinv : Continuous fun w : ℂ => (w - m) / h := by fun_prop
  have h1 : (1 : ℂ) = (b - m) / h := by rw [eq_div_iff hh0, hm, hh]; ring
  have hm1 : (-1 : ℂ) = (a - m) / h := by rw [eq_div_iff hh0, hm, hh]; ring
  let A' : Path (1 : ℂ) (-1) := (A.map hφinv).cast h1 hm1
  have hA'_apply : ∀ t, A' t = (A t - m) / h := fun t => rfl
  have hA' : ∀ t, A' t ≠ 0 := fun t h0 => by
    rw [hA'_apply, div_eq_zero_iff, sub_eq_zero] at h0
    exact hA t (h0.resolve_right hh0)
  obtain ⟨ε, -, hp, hq, hw⟩ := windingNumber_jump_segUnit A' hA'
  have hΓ : ∀ t, ((segPath a b).trans A) t = m + h * (segUnit.trans A') t := by
    intro t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · change a + ((2 * (t : ℝ) : ℝ) : ℂ) * (b - a) = m + h * ((2 * (2 * (t : ℝ)) - 1 : ℝ) : ℂ)
      rw [hm, hh]; push_cast; ring
    · rw [hA'_apply]; field_simp; ring
  have hinj : ∀ z t, ((segPath a b).trans A) t = m + h * z → (segUnit.trans A') t = z :=
    fun z t ht => by
      rw [hΓ] at ht
      exact mul_left_cancel₀ hh0 (add_left_cancel ht)
  refine ⟨m + h * (ε * I), m + h * (-ε * I), fun t ht => hp t (hinj _ t ht),
    fun t ht => hq t (hinj _ t ht), ?_⟩
  rw [windingNumber_affine _ _ m hh0 _ hΓ, windingNumber_affine _ _ m hh0 _ hΓ, hw]

/-- **The easier half of the Jordan curve theorem for Jordan curves with a straight segment**:
if the loop `Γ = [a, b] · A` is injective on `[0, 1)` (a Jordan curve containing the segment
`[a, b]`), then `ℂ ∖ Γ` is not preconnected, and some point off `Γ` has nonzero winding number. -/
theorem jordan_segment_not_isPreconnected {a b : ℂ} (hab : a ≠ b) (A : Path b a)
    (hJ : InjOn ((segPath a b).trans A) (Ico 0 1)) :
    ¬ IsPreconnected (range ((segPath a b).trans A))ᶜ ∧
      ∃ z ∉ range ((segPath a b).trans A),
        windingNumber ((segPath a b).trans A).toContinuousMap z ≠ 0 := by
  set Γ := (segPath a b).trans A with hΓdef
  have hmid : ∀ t, A t ≠ (a + b) / 2 := by
    intro s hs
    have hq : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hΓq : Γ ⟨1 / 4, hq⟩ = (a + b) / 2 := by
      rw [hΓdef, Path.trans_apply, dite_eq_left (by norm_num)]
      change a + ((2 * (1 / 4) : ℝ) : ℂ) * (b - a) = _
      push_cast; ring
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · have : s = 0 := Subtype.ext h0.symm
      rw [this, A.source] at hs
      exact hab (by linear_combination -2 * hs)
    rcases eq_or_lt_of_le s.2.2 with h1 | h1
    · have : s = 1 := Subtype.ext h1
      rw [this, A.target] at hs
      exact hab (by linear_combination 2 * hs)
    have ht : ((1 + s) / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hΓt : Γ ⟨(1 + s) / 2, ht⟩ = A s := by
      rw [hΓdef, Path.trans_apply, dite_eq_right (by simp only; linarith)]
      congr 1; ext; simp only; ring
    have hmem : (⟨(1 + s) / 2, ht⟩ : 𝕀) ∈ Ico 0 1 := by
      rw [mem_Ico]; constructor
      · exact Subtype.mk_le_mk.mpr (by linarith)
      · exact Subtype.mk_lt_mk.mpr (by linarith)
    have hq' : (⟨1 / 4, hq⟩ : 𝕀) ∈ Ico 0 1 := by
      rw [mem_Ico]; constructor
      · exact Subtype.mk_le_mk.mpr (by norm_num)
      · exact Subtype.mk_lt_mk.mpr (by norm_num)
    have heq := hJ hmem hq' (by rw [hΓt, hΓq, hs])
    have := congrArg Subtype.val heq
    simp only at this
    linarith
  obtain ⟨p, q, hp, hq, hw⟩ := windingNumber_jump_segment hab A hmid
  have hpm : p ∉ range Γ := by rintro ⟨t, ht⟩; exact hp t ht
  have hqm : q ∉ range Γ := by rintro ⟨t, ht⟩; exact hq t ht
  refine ⟨fun hconn => ?_, ?_⟩
  · have := windingNumber_eq_of_isPreconnected Γ.toContinuousMap (by simp) hconn
      (fun z hz t ht => hz ⟨t, ht⟩) hpm hqm
    rw [this] at hw
    linarith
  · by_cases hq0 : windingNumber Γ.toContinuousMap q = 0
    · exact ⟨p, hpm, by rw [hw, hq0]; norm_num⟩
    · exact ⟨q, hqm, hq0⟩

end MLC.Foundations.Wind

import MlcUnconditional.NeighbourWidths
import MlcUnconditional.ClassCounts

/-!
# Half discs over the marks

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Disjoint half discs". No code of Kurik, no result of Jaswal.

* `quad`: the points of the half plane with positive real part. In the coordinate of a mark `(u, v)` this is the half disc with the diameter `(u, v)` (`re_mem_of_quad`).
* **`quad_meet`**: if the annular coverings at two holes take points of the quarter plane to the same point, the holes are equal, and the points differ by a dilation under which the covering is invariant.
-/

open Set Filter Topology Metric Complex MeasureTheory

namespace MLC.Waves

open MLC.Tiles

noncomputable section

/-- The quarter plane. -/
def quad : Set ℂ := {z | z ∈ upper ∧ 0 < z.re}

lemma quad_eq : quad = {z | z ∈ upper ∧ arg z < Real.pi / 2} := by
  ext z
  refine and_congr_right fun hz => ?_
  have hz' : 0 < z.im := hz
  have h0 := (arg_mem hz).1
  rw [← abs_of_pos h0, abs_arg_lt_pi_div_two_iff]
  exact ⟨.inl, fun h => h.resolve_right fun h => by rw [h] at hz'; simp at hz'⟩

lemma isOpen_quad : IsOpen quad := by
  have h : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  exact isOpen_upper.inter h

lemma convex_quad : Convex ℝ quad := (convex_halfSpace_im_gt 0).inter (convex_halfSpace_re_gt 0)

lemma quad_nonempty : quad.Nonempty := ⟨1 + I, by show 0 < (1 + I).im; simp, by simp⟩

lemma dil_quad {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ quad) : (c : ℂ) * z ∈ quad := ⟨dil_mem hc hz.1, by rw [re_ofReal_mul]; exact mul_pos hc hz.2⟩

/-- A Möbius map that fixes `0` and infinity is a dilation. -/
lemma onPlane_of_diag {h : Moebius} (hq : h.q = 0) (hr : h.r = 0) : 0 < h.p ^ 2 ∧ ∀ z, h.onPlane z = ((h.p ^ 2 : ℝ) : ℂ) * z := by
  have hd := h.det
  rw [hq, zero_mul, sub_zero] at hd
  have hs0 : h.s ≠ 0 := right_ne_zero_of_mul (hd.symm ▸ one_ne_zero)
  have hp0 : h.p ≠ 0 := left_ne_zero_of_mul (hd.symm ▸ one_ne_zero)
  refine ⟨by positivity, fun z => ?_⟩
  rw [Moebius.onPlane, hq, hr]
  have h4 : (h.s : ℂ) ≠ 0 := by exact_mod_cast hs0
  have h5 : (h.p : ℂ) * h.s = 1 := by exact_mod_cast hd
  rw [ofReal_zero, add_zero, zero_mul, zero_add, div_eq_iff h4]
  push_cast; linear_combination (-(h.p : ℂ) * z) * h5

/-- **The quarter plane is the half disc over the mark.** -/
lemma re_mem_of_quad {m : Moebius} (hrs : 0 < m.r * m.s) {L : Seg} (ha : L.a = m.onLine 0) (hb : L.b = m.p / m.r) {z : ℂ} (hz : z ∈ quad) : (m.onPlane z).re ∈ Ioo L.a L.b := by
  have hv : m.onPlane z ∈ upper := Moebius.onPlane_im hz.1
  have hv' : 0 < (m.onPlane z).im := hv
  have hz' : 0 < z.im := hz.1
  have h1 := gauge_eq hrs hv
  rw [Moebius.onPlane_inv hz.1, ← ha, ← hb] at h1
  have h2 : 0 < z.re / z.im := div_pos hz.2 hz'
  rw [h1] at h2
  have h3 : gauge L.a L.b (m.onPlane z) < 0 := by nlinarith
  rw [gauge, div_lt_iff₀ hv', zero_mul] at h3
  have hab := L.lt
  have h4 : ((m.onPlane z).re - L.a) * ((m.onPlane z).re - L.b) < 0 := by nlinarith [sq_nonneg (m.onPlane z).im]
  constructor <;> nlinarith

/-- The annular covering factors through the universal one. -/
lemma exists_coord {P P₁ : ℂ → ℂ} {Y : Set ℂ} (hP : IsDiscCov P (ball 0 1) Y) (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) : ∃ m, Coord P P₁ m := by
  obtain ⟨g, hg, hgP⟩ := exists_aut hP hP₁ hY hYc
  obtain ⟨m, hm⟩ := exists_moebius hg
  refine ⟨m, fun z hz => ?_⟩
  have h1 := hm _ (uncayley_mem hz)
  rw [cayley_uncayley hz] at h1
  show P (uncayley (m.onPlane z)) = P₁ (uncayley z)
  rw [← h1, uncayley_cayley (hg.mapsTo (uncayley_mem hz)), hgP _ (uncayley_mem hz)]

variable {ι : Type*} {Y : Set ℂ} {K : ι → Set ℂ} {P : ι → ℂ → ℂ} {l : ι → ℝ} {i₀ i j : ι} {P₀ : ℂ → ℂ}

/-- **Half discs over different marks are disjoint.** -/
theorem quad_meet (S : HoleSystem Y K P l i₀ P₀) (hi : i ≠ i₀) (hj : j ≠ i₀) {z w : ℂ} (hz : z ∈ quad) (hw : w ∈ quad) (e : (P i ∘ uncayley) z = (P j ∘ uncayley) w) :
    i = j ∧ ∃ c : ℝ, 0 < c ∧ w = c * z ∧ ∀ y ∈ upper, (P i ∘ uncayley) (c * y) = (P i ∘ uncayley) y := by
  obtain ⟨m, hm⟩ := exists_coord S.cover (S.cov i) S.isOpen S.conn
  obtain ⟨n, hn⟩ := exists_coord S.cover (S.cov j) S.isOpen S.conn
  obtain ⟨g, g1, -, g2, -⟩ := S.marked.deck _ (Moebius.onPlane_im hz.1 : m.onPlane z ∈ upper) _ (Moebius.onPlane_im hw.1 : n.onPlane w ∈ upper) (by rw [hm z hz.1, hn w hw.1]; exact e)
  -- the coordinate moved by the deck transformation
  set n' : Moebius := g.comp m with hn'
  have hc' : Coord P₀ (P i) n' := fun y hy => by rw [hn', Moebius.onPlane_comp hy, g2 _ (Moebius.onPlane_im hy)]; exact hm y hy
  have hv : n'.onPlane z = n.onPlane w := by rw [hn', Moebius.onPlane_comp hz.1, g1]
  obtain ⟨L, L1, L2, La, Lb⟩ := mark_of_overRay (S.ring i).toOverRay (mem_range_self i) hc' (S.rs i hi n' hc') S.pos
  obtain ⟨M, M1, M2, Ma, Mb⟩ := mark_of_overRay (S.ring j).toOverRay (mem_range_self j) hn (S.rs j hj n hn) S.pos
  have hL : L ∈ over₁ (P₀ ∘ uncayley) K i := ⟨L1, L2⟩
  have hM : M ∈ over₁ (P₀ ∘ uncayley) K j := ⟨M1, M2⟩
  have r1 := S.rs i hi n' hc'
  have r2 := S.rs j hj n hn
  have h1 := re_mem_of_quad r1 La Lb hz
  have h2 := re_mem_of_quad r2 Ma Mb hw
  rw [← hv] at h2
  have hLM : L = M := by
    rcases S.sep L hL.1 M hM.1 with h | h | h
    · exact h
    · exact absurd (show L.b < M.a from h) (by linarith [h1.2, h2.1])
    · exact absurd (show M.b < L.a from h) (by linarith [h1.1, h2.2])
  subst hLM
  have hij : i = j := by
    by_contra hij
    have hx : (L.a + L.b) / 2 ∈ Ioo L.a L.b := ⟨by linarith [L.lt], by linarith [L.lt]⟩
    exact not_both (S.compact _) (S.nonempty _) (S.compact _) (S.nonempty _) (S.disj _ _ hij) (interior_subset (hL.2 hx)) (interior_subset (hM.2 hx))
  subst hij
  refine ⟨rfl, ?_⟩
  -- the two coordinates differ by a dilation
  set h : Moebius := n.inv.comp n' with hh
  have a1 : n'.r ≠ 0 := left_ne_zero_of_mul r1.ne'
  have a2 : n'.s ≠ 0 := right_ne_zero_of_mul r1.ne'
  have b1 : n.r ≠ 0 := left_ne_zero_of_mul r2.ne'
  have b2 : n.s ≠ 0 := right_ne_zero_of_mul r2.ne'
  have e0 : ∀ m : Moebius, m.onLine 0 = m.q / m.s := fun m => by simp [Moebius.onLine, Moebius.den]
  have hq : h.q = 0 := by
    have h3 : n'.q / n'.s = n.q / n.s := by rw [← e0, ← e0, ← La, ← Ma]
    rw [div_eq_div_iff a2 b2] at h3
    show n.s * n'.q + -n.q * n'.s = 0; linarith
  have hr : h.r = 0 := by
    have h3 : n'.p / n'.r = n.p / n.r := by rw [← Lb, ← Mb]
    rw [div_eq_div_iff a1 b1] at h3
    show -n.r * n'.p + n.p * n'.r = 0; linarith
  obtain ⟨c1, c2⟩ := onPlane_of_diag hq hr
  have h4 : ∀ y ∈ upper, h.onPlane y = n.inv.onPlane (n'.onPlane y) := fun y hy => Moebius.onPlane_comp hy
  have hinv : ∀ y ∈ upper, n.onPlane (n.inv.onPlane y) = y := fun y hy => by
    have := Moebius.onPlane_inv (g := n.inv) (z := y) hy; rwa [Moebius.inv_inv] at this
  refine ⟨h.p ^ 2, c1, ?_, fun y hy => ?_⟩
  · rw [← c2, h4 z hz.1, hv, Moebius.onPlane_inv hw.1]
  · have h5 : n'.onPlane y ∈ upper := Moebius.onPlane_im hy
    rw [← c2, h4 y hy, ← hn _ (Moebius.onPlane_im h5), hinv _ h5]; exact hc' y hy

end

end MLC.Waves

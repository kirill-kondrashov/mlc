import Mlc.Foundations.FDynRepelling
import Mlc.Foundations.FDynLinearize
import Mlc.Foundations.FKoebeTorusArea
import Mlc.Research.YoccozInequality

/-!
# The inequality for an invariant strip at a repelling fixed point

**`strip_inequality`.** Let `F` be entire, `F(z) = z`, `F'(z) = e^L`, `Re L > 0`. Let `E` be holomorphic on the half strip `Re s < X`, `a < Im s < b`, with values `≠ z`, and let `E(s) → z` for `Re s → -∞`. Suppose that
`F^m(E(s - T)) = E(s)`, and that `E` is one-to-one modulo the iterates of `F`. Then there is a `w` with `e^w = e^{mL}` and

  `(b - a) |w|² ≤ 2π T Re L`.

There are no rays, no polynomials and no parameters in it. It is what is common to the inequalities of this kind:

* rays of a connected Julia set: `T = m q log 2` and `b - a = π`, which gives the inequality of Pommerenke, Levin and Yoccoz (`Mlc/Research/YoccozInequality.lean`);
* a ray that is broken on one side: the same `T` and a smaller width, see `BrokenRays.lean`. This is Levin's inequality for parameters off the Mandelbrot set;
* in the proof of MLC of Jaswal and Kurik (Proposition 3.7 of the preprint on satellite nests, `MLC.Lin.CycleData.prop_3_7`) the polynomial is replaced near a small Julia set by a map `A` of the circle, and `T` is the logarithm of the derivative of an
  iterate of `A`. A bound of `T` by the length of a loop replaces the period there. The step from the strip to the multiplier is the same.

We compared the two proofs. Nothing of the external project is used here: the area on the torus and the length and area inequality are in our library.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- A repelling fixed point of an entire function has a contracting inverse branch. As `exists_repelling_branch`, which is for the iterates of `f_c`. -/
theorem exists_repBranch_of_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z : ℂ} (hz : F z = z) (hrep : 1 < ‖deriv F z‖) : ∃ g R κ, RepBranch F g z R κ := by
  set μ := (1 + ‖deriv F z‖) / 2 with hμd
  have hμ : 1 < μ := by rw [hμd]; linarith
  have hμ0 : 0 < μ := by linarith
  -- the expansion near `z`
  have hs : HasStrictDerivAt F (deriv F z) z := (hF.analyticAt z).hasStrictDerivAt
  have h1 := hs.hasStrictFDerivAt.isLittleO.def (show 0 < (‖deriv F z‖ - 1) / 2 by linarith)
  obtain ⟨ρ', hρ', h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set ρ := ρ' / 2 with hρd
  have hρ : 0 < ρ := by positivity
  have hexp : ∀ x y : ℂ, ‖x - z‖ ≤ ρ → ‖y - z‖ ≤ ρ → μ * ‖x - y‖ ≤ ‖F x - F y‖ := fun x y hx hy => by
    have h3 := h2 (x, y) (by rw [mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt (by simp only; linarith) (by simp only; linarith))
    have e : (ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)) (x - y) = (x - y) * deriv F z := by simp
    simp only at h3
    rw [e] at h3
    have h4 := norm_sub_norm_le ((x - y) * deriv F z) (F x - F y)
    rw [norm_sub_rev ((x - y) * deriv F z), norm_mul] at h4
    rw [hμd]; linarith
  have hop : IsOpenMap F := by
    rcases (hF.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
    · have : F = fun _ => w := funext fun x => hw x (mem_univ x)
      rw [this, deriv_const, norm_zero] at hrep; linarith
    · exact fun s hs => h s (subset_univ s) hs
  have himg := ball_subset_image_of_expanding hop hF.continuous hρ hμ0 fun x hx => hexp x z hx (by simpa using hρ.le)
  rw [hz] at himg
  have hex : ∀ x ∈ ball z ρ, ∃ y ∈ ball z ρ, F y = x := fun x hx => himg (ball_subset_ball (by nlinarith) hx)
  choose! g hg1 hg2 using hex
  have hle : ∀ x ∈ ball z ρ, ‖x - z‖ ≤ ρ := fun x hx => by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le
  have hinj : InjOn F (ball z ρ) := fun x hx y hy h => by
    have := hexp x y (hle x hx) (hle y hy)
    rw [h, sub_self, norm_zero] at this
    have h2 : ‖x - y‖ ≤ 0 := by by_contra h3; push Not at h3; nlinarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hzb := mem_ball_self (x := z) hρ
  refine ⟨g, ρ, μ⁻¹, hρ, by positivity, inv_lt_one_of_one_lt₀ hμ, hg1, hg2, hinj, fun x hx y hy => ?_, hinj (hg1 z hzb) hzb (by rw [hg2 z hzb, hz])⟩
  have := hexp (g x) (g y) (hle _ (hg1 x hx)) (hle _ (hg1 y hy))
  rw [hg2 x hx, hg2 y hy] at this
  rw [inv_mul_eq_div, le_div_iff₀ hμ0]; linarith

/-- **The inequality for an invariant strip.** -/
theorem strip_inequality {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z L : ℂ} (hz : F z = z) (hL : exp L = deriv F z) (hLre : 0 < L.re) {m : ℕ} {E : ℂ → ℂ} {X T a b : ℝ} (hT : 0 < T) (hab : a < b)
    (hE : DifferentiableOn ℂ E {s | s.re < X ∧ a < s.im ∧ s.im < b}) (hne : ∀ s, s.re < X → a < s.im → s.im < b → E s ≠ z)
    (hlim : ∀ V ∈ 𝓝 z, ∃ Y, ∀ s : ℂ, s.re < Y → a < s.im → s.im < b → E s ∈ V) (hshift : ∀ s, s.re < X → a < s.im → s.im < b → F^[m] (E (s - T)) = E s)
    (hinj : ∀ s s' : ℂ, s.re < X → a < s.im → s.im < b → s'.re < X → a < s'.im → s'.im < b → |s.re - s'.re| < T → ∀ j : ℕ, F^[j] (E s') = E s → s = s') :
    ∃ w : ℂ, exp w = exp (m * L) ∧ (b - a) * ‖w‖ ^ 2 ≤ 2 * π * T * L.re := by
  have hrep : 1 < ‖deriv F z‖ := by rw [← hL, Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hLre
  obtain ⟨g, R, κ, B⟩ := exists_repBranch_of_entire hF hz hrep
  have hzR := mem_ball_self (x := z) B.hR
  have hgz := B.hasDerivAt hF hzR
  rw [B.fix, ← hL, ← Complex.exp_neg] at hgz
  obtain ⟨φ, r, hr, hrR, hφd, hφi, hφz, hφ⟩ := exists_linearization (ρ := R)
    (by filter_upwards [isOpen_ball.mem_nhds hzR] with x hx using (B.hasDerivAt hF hx).differentiableAt) B.fix hgz.deriv (Complex.exp_ne_zero _)
    (by rw [Complex.norm_exp, neg_re, Real.exp_lt_one_iff]; linarith) B.hR
  have hrR' : ball z r ⊆ ball z R := ball_subset_ball hrR
  have hφn : ∀ n : ℕ, ∀ x ∈ ball z r, g^[n] x ∈ ball z r ∧ φ (g^[n] x) = exp (-(n * L)) * φ x := by
    intro n x hx
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(hφ _ ih.1).1, ?_⟩
      rw [(hφ _ ih.1).2, ih.2, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  -- the half strip near `z`
  have hV : (⋂ i ∈ Finset.range (m + 1), F^[i] ⁻¹' ball z r) ∈ 𝓝 z := by
    refine (Filter.biInter_finset_mem _).2 fun i _ => ((hF.continuous.iterate i).continuousAt).preimage_mem_nhds ?_
    rw [Function.iterate_fixed hz]; exact ball_mem_nhds z hr
  obtain ⟨Y, hY⟩ := hlim _ hV
  set X' := min Y X with hX'
  set O : Set ℂ := {s : ℂ | s.re < X'} ∩ ({s : ℂ | a < s.im} ∩ {s : ℂ | s.im < b}) with hO
  have hOo : IsOpen O := (isOpen_lt Complex.continuous_re continuous_const).inter ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hOc : Convex ℝ O := (convex_halfSpace_re_lt X').inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have hOX : ∀ s ∈ O, s.re < X := fun s hs => lt_of_lt_of_le hs.1 (min_le_right _ _)
  have hOE : ∀ s ∈ O, ∀ i ≤ m, F^[i] (E s) ∈ ball z r := fun s hs i hi => by
    have := hY s (lt_of_lt_of_le hs.1 (min_le_left _ _)) hs.2.1 hs.2.2
    simp only [mem_iInter] at this
    exact this i (Finset.mem_range.2 (by omega))
  have hOE0 : ∀ s ∈ O, E s ∈ ball z r := fun s hs => hOE s hs 0 (Nat.zero_le _)
  have hOshift : ∀ s ∈ O, s - T ∈ O := fun s hs => ⟨by show (s - T).re < X'; rw [sub_re, ofReal_re]; linarith [hs.1.out], by simpa using hs.2⟩
  have hback : ∀ s ∈ O, g^[m] (E s) = E (s - T) := fun s hs => by
    have h2 := B.left_iter m fun i hi => hrR' (hOE _ (hOshift s hs) i hi)
    rw [← h2, hshift s (hOX s hs) hs.2.1 hs.2.2]
  -- the logarithm
  have hηd : DifferentiableOn ℂ (fun s => φ (E s)) O := hφd.comp (hE.mono fun s hs => ⟨hOX s hs, hs.2.1, hs.2.2⟩) hOE0
  have hη0 : ∀ s ∈ O, φ (E s) ≠ 0 := fun s hs e => hne s (hOX s hs) hs.2.1 hs.2.2 (hφi (hOE0 s hs) (mem_ball_self hr) (e.trans hφz.symm))
  have hOne : O.Nonempty := ⟨((X' - 1 : ℝ) : ℂ) + (((a + b) / 2 : ℝ) : ℂ) * I, by simp [mem_ofPred_eq], by simp only [mem_ofPred_eq]; simp; linarith, by simp only [mem_ofPred_eq]; simp; linarith⟩
  obtain ⟨ζ, hζd, hζ⟩ := MLC.Foundations.Riem.exists_log_of_isSimplyConnected hOo (MLC.Foundations.Riem.isSimplyConnected_of_convex hOc hOne) hηd hη0
  obtain ⟨p, hp⟩ : ∃ p : ℤ, ∀ s ∈ O, ζ s - ζ (s - T) = m * L + p * (2 * π * I) := by
    set D : ℂ → ℂ := fun s => ζ s - ζ (s - T) - m * L with hD
    have hDd : ContinuousOn D O := ((hζd.sub (hζd.comp (differentiableOn_id.sub_const _) hOshift)).sub_const _).continuousOn
    have hD1 : ∀ s ∈ O, exp (D s) = 1 := fun s hs => by
      have h1 := hζ s hs
      have h2 := hζ _ (hOshift s hs)
      rw [← hback s hs, (hφn m _ (hOE0 s hs)).2] at h2
      show exp (ζ s - ζ (s - T) - m * L) = 1
      rw [sub_sub, Complex.exp_sub, Complex.exp_add, h2, h1, Complex.exp_neg]
      field_simp [hη0 s hs, Complex.exp_ne_zero]
    obtain ⟨s₀, hs₀⟩ := hOne
    obtain ⟨p, hp⟩ := Complex.exp_eq_one_iff.1 (hD1 s₀ hs₀)
    refine ⟨p, fun s hs => ?_⟩
    have := MLC.Foundations.Wind.eq_of_exp_eq_const hOc.isPreconnected hDd hD1 hs hs₀
    rw [hp] at this
    simp only [hD] at this
    linear_combination this
  -- a rectangle of width `T`, moved so that its middle line is real
  set A := X' - 2 * T with hA
  set h := (b - a) / 2 with hh
  have h0 : 0 < h := by rw [hh]; linarith
  set mid : ℂ := (((a + b) / 2 : ℝ) : ℂ) * I with hmid
  have hmre : ∀ s : ℂ, (s + mid).re = s.re := fun s => by simp [hmid]
  have hmim : ∀ s : ℂ, (s + mid).im = s.im + (a + b) / 2 := fun s => by simp [hmid]
  set O' : Set ℂ := (fun s => s + mid) ⁻¹' O with hO'
  have hO'o : IsOpen O' := hOo.preimage (by fun_prop)
  set ζ' : ℂ → ℂ := fun s => ζ (s + mid) with hζ'
  have hζ'd : DifferentiableOn ℂ ζ' O' := hζd.comp (by fun_prop) fun s hs => hs
  set S : Set ℂ := Ioo A (A + T) ×ℂ Ioo (-h) h with hS
  have hmem : ∀ s : ℂ, s.re < X' → -h < s.im → s.im < h → s ∈ O' := fun s h1 h2 h3 => by
    refine ⟨?_, ?_, ?_⟩
    · show (s + mid).re < X'; rw [hmre]; exact h1
    · show a < (s + mid).im; rw [hmim]; linarith
    · show (s + mid).im < b; rw [hmim]; linarith
  have hSO : S ⊆ O' := fun s hs => hmem s (by linarith [hs.1.2]) hs.2.1 hs.2.2
  have hsheet : ∀ s ∈ S, ∀ s' ∈ S, ∀ (k : ℤ) (n : ℕ), ζ' s - ζ' s' = k * (2 * π * I) + n * L → s = s' := by
    intro s hs s' hs' k n e
    have hsO := hSO hs
    have hsO' := hSO hs'
    have h1 : φ (E (s' + mid)) = φ (g^[n] (E (s + mid))) := by
      rw [(hφn n _ (hOE0 _ hsO)).2, ← hζ _ hsO, ← hζ _ hsO', ← Complex.exp_add]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
      push_cast; linear_combination -e
    have h2 := hφi (hOE0 _ hsO') (hφn n _ (hOE0 _ hsO)).1 h1
    have h3 := B.right_iter (hrR' (hOE0 _ hsO)) n
    rw [← h2] at h3
    refine add_right_cancel (hinj (s + mid) (s' + mid) (hOX _ hsO) hsO.2.1 hsO.2.2 (hOX _ hsO') hsO'.2.1 hsO'.2.2 ?_ n h3)
    rw [hmre, hmre, abs_lt]; constructor <;> linarith [hs.1.1, hs.1.2, hs'.1.1, hs'.1.2]
  have hlat : ∀ s ∈ S, ∀ s' ∈ S, ∀ k n : ℤ, ζ' s - ζ' s' = k * (2 * π * I) + n * L → s = s' := by
    intro s hs s' hs' k n e
    obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact hsheet s hs s' hs' k j (by exact_mod_cast e)
    · exact (hsheet s' hs' s hs (-k) j (by push_cast at e ⊢; linear_combination -e)).symm
  have hinj' : InjOn ζ' S := fun s hs s' hs' e => hlat s hs s' hs' 0 0 (by rw [e]; simp)
  have hSo : IsOpen S := isOpen_Ioo.reProdIm isOpen_Ioo
  have hU := MLC.Foundations.Koebe.volume_le_of_lattice hLre (MLC.Foundations.Riem.isOpen_image_of_injOn hSo (hζ'd.mono hSO) hinj' hSo le_rfl).measurableSet (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ k n e
      rw [hlat s hs s' hs' k n e])
  have hLA := MLC.Foundations.Koebe.length_area hO'o hζ'd hT h0 (a := A) (w := m * L + p * (2 * π * I)) (fun x hx t ht => hmem _ (by simp; linarith [hx.2]) (by simpa using ht.1) (by simpa using ht.2)) hinj' fun t ht => by
    have := hp (((A + T : ℝ) : ℂ) + t * I + mid) (hmem _ (by simp; linarith) (by simpa using ht.1) (by simpa using ht.2))
    rw [← this]
    show ζ _ - ζ _ = _
    congr 2; push_cast; ring
  have hfin := (ENNReal.ofReal_le_ofReal_iff (by have := Real.pi_pos; positivity)).1 (hLA.trans hU)
  refine ⟨m * L + p * (2 * π * I), by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one], ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hT] at hfin
  have h2 : 2 * h = b - a := by rw [hh]; ring
  rw [h2] at hfin
  linarith

end

end MLC.Quadratic

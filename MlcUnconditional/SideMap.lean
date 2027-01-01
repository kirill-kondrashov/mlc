import MlcUnconditional.WaveCovering
import MlcUnconditional.BoundaryReflection

/-!
# The iterate on the sides

For stage 3 of `docs/plans/bounded_satellites.md`: how the hypotheses `land₁`, `land₂` of `RingSystem.width_above_le` follow. Nothing of the external project is imported.

* **`exists_side_map`**: let `G` be a conformal map of the strip into the half plane, `v` a continuous height with `v (G w) = im w` that tends to `0` at the line, and let `(x, y)` be an interval of the line at which nothing is attached: near its points the half plane is in the image of `G`. Then there is a strictly increasing continuous function `e` on `(x, y)`, the boundary values of `G⁻¹`, and `G` tends to `t` at `e t`.
* `image_side_map`: the image of the interval, from the boundary values at its ends. `land_of_side_map`: so every interval in the image of `(x, y)` under `e` is as `width_above_le` needs it.
* **`RingSystem.width_above_le_of_petals`**: the Wave Lemma, if every side contains two free parts that are mapped onto the side, up to translations by different integers.
-/

open Set Filter Topology Complex Metric
open scoped Real ComplexConjugate

namespace MLC.Waves

noncomputable section

variable {G : ℂ → ℂ} {v : ℂ → ℝ} {h x y : ℝ}

/-- **The boundary values of the inverse on a free interval.** -/
theorem exists_side_map (hGh : DifferentiableOn ℂ G (strip h)) (hGi : InjOn G (strip h)) (hvG : ∀ w ∈ strip h, v (G w) = w.im) (hv0 : ∀ t : ℝ, Tendsto v (𝓝[upper] (t : ℂ)) (𝓝 0))
    (hfree : ∀ t ∈ Ioo x y, ∃ ε > 0, ball (t : ℂ) ε ∩ upper ⊆ G '' strip h) :
    ∃ e : ℝ → ℝ, StrictMonoOn e (Ioo x y) ∧ ContinuousOn e (Ioo x y) ∧ (∀ t ∈ Ioo x y, Tendsto (Function.invFunOn G (strip h)) (𝓝[upper] (t : ℂ)) (𝓝 (e t : ℂ))) ∧ ∀ t ∈ Ioo x y, Tendsto G (𝓝[strip h] (e t : ℂ)) (𝓝 (t : ℂ)) := by
  set F := Function.invFunOn G (strip h) with hF
  have hΩ : IsOpen (G '' strip h) := TauCeti.isOpen_image_of_differentiableOn_of_injOn (isOpen_strip h) hGh hGi
  have hFh : DifferentiableOn ℂ F (G '' strip h) := hGh.invFunOn (isOpen_strip h) hGi
  have hFm : ∀ z ∈ G '' strip h, F z ∈ strip h := fun z hz => Function.invFunOn_mem hz
  have hGF : ∀ z ∈ G '' strip h, G (F z) = z := fun z hz => Function.invFunOn_eq hz
  have hFi : InjOn F (G '' strip h) := fun a ha b hb e => by rw [← hGF a ha, e, hGF b hb]
  have hFG : ∀ w ∈ strip h, F (G w) = w := fun w hw => hGi.leftInvOn_invFunOn hw
  -- the reflection at a point of the interval
  have hloc : ∀ t ∈ Ioo x y, ∃ ε > 0, ball (t : ℂ) ε ∩ upper ⊆ G '' strip h ∧ ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball (t : ℂ) ε) ∧ EqOn Φ F (ball (t : ℂ) ε ∩ upper) ∧ InjOn Φ (ball (t : ℂ) ε) ∧
      (∀ z ∈ ball (t : ℂ) ε, 0 < z.im → 0 < (Φ z).im) ∧ (∀ z ∈ ball (t : ℂ) ε, z.im = 0 → (Φ z).im = 0) ∧ ∀ z ∈ ball (t : ℂ) ε, 0 < (Φ z).im → 0 < z.im := by
    intro t ht
    obtain ⟨ε, hε, hsub⟩ := hfree t ht
    have h1 : DifferentiableOn ℂ F (ball (t : ℂ) ε ∩ upper) := hFh.mono hsub
    have h2 : ∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) ε → Tendsto (fun z => (F z).im) (𝓝[upper] (s : ℂ)) (𝓝 0) := fun s hs => by
      refine (hv0 s).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hs), self_mem_nhdsWithin] with z hz hzu
      have hz' := hsub ⟨hz, hzu⟩
      rw [← hvG _ (hFm z hz'), hGF z hz']
    obtain ⟨Φ, h3, h4, h5⟩ := exists_reflection hε h1 h2
    have hpos : ∀ z ∈ ball (t : ℂ) ε ∩ upper, 0 < (F z).im := fun z hz => (hFm z (hsub hz)).1
    refine ⟨ε, hε, hsub, Φ, h3, h4, injOn_reflection (hFi.mono hsub) hpos h3 h4 h5, fun z hz hz0 => by rw [h4 ⟨hz, hz0⟩]; exact hpos z ⟨hz, hz0⟩, fun z hz hz0 => by rw [h5 z hz]; simp [oddIm, hz0], fun z hz hz0 => ?_⟩
    by_contra hcon
    rw [h5 z hz] at hz0
    rcases (not_lt.1 hcon).lt_or_eq with h6 | h6
    · have h7 := hpos (conj z) ⟨conj_mem_ball.2 hz, by change 0 < (conj z).im; rw [conj_im]; linarith⟩
      simp only [oddIm, hcon, h6, ite_true, ite_false] at hz0
      linarith
    · simp [oddIm, h6] at hz0
  -- the boundary value
  have hval : ∀ t ∈ Ioo x y, ∃ s : ℝ, Tendsto F (𝓝[upper] (t : ℂ)) (𝓝 (s : ℂ)) := fun t ht => by
    obtain ⟨ε, hε, hsub, Φ, h1, h2, -, -, h5, -⟩ := hloc t ht
    have htb : (t : ℂ) ∈ ball (t : ℂ) ε := mem_ball_self hε
    refine ⟨(Φ t).re, ?_⟩
    have h6 : Φ t = (((Φ t).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h5 _ htb (ofReal_im t))
    rw [← h6]
    refine ((h1.differentiableAt (isOpen_ball.mem_nhds htb)).continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb), self_mem_nhdsWithin] with z hz hzu using h2 ⟨hz, hzu⟩
  choose! e he using hval
  have hne : ∀ t : ℝ, (𝓝[upper] (t : ℂ)).NeBot := fun t => by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto (tendsto_vertical (t : ℂ)) ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using by simpa [upper] using hs
  -- the extension has these values
  have hΦe : ∀ t ∈ Ioo x y, ∀ ε > 0, ∀ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball (t : ℂ) ε) → EqOn Φ F (ball (t : ℂ) ε ∩ upper) → ∀ s ∈ Ioo x y, (s : ℂ) ∈ ball (t : ℂ) ε → Φ s = e s := by
    intro t ht ε hε Φ h1 h2 s hs hsb
    have := hne s
    refine tendsto_nhds_unique (f := F) (l := 𝓝[upper] (s : ℂ)) ?_ (he s hs)
    refine ((h1.differentiableAt (isOpen_ball.mem_nhds hsb)).continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hsb), self_mem_nhdsWithin] with z hz hzu using h2 ⟨hz, hzu⟩
  -- it has a positive derivative
  have hder : ∀ t ∈ Ioo x y, ∃ d : ℝ, 0 < d ∧ HasDerivAt e d t := fun t ht => by
    obtain ⟨ε, hε, -, Φ, h1, h2, h3, h4, h5, -⟩ := hloc t ht
    have htb : (t : ℂ) ∈ ball (t : ℂ) ε := mem_ball_self hε
    obtain ⟨h6, -⟩ := deriv_reflection_pos h1 h3 h4 h5 htb
    refine ⟨_, h6, ?_⟩
    have h7 : HasDerivAt (fun s : ℝ => (Φ (s : ℂ)).re) (deriv Φ t).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h1.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt.comp_ofReal
    refine h7.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht, (continuous_ofReal.tendsto t).eventually (isOpen_ball.mem_nhds htb)] with s hs hsb
    rw [hΦe t ht ε hε Φ h1 h2 s hs hsb, ofReal_re]
  have hcont : ContinuousOn e (Ioo x y) := fun t ht => by
    obtain ⟨d, -, h1⟩ := hder t ht
    exact h1.continuousAt.continuousWithinAt
  refine ⟨e, strictMonoOn_of_deriv_pos (convex_Ioo x y) hcont fun t ht => ?_, hcont, he, fun t ht => ?_⟩
  · rw [interior_Ioo] at ht
    obtain ⟨d, hd, h1⟩ := hder t ht
    rw [h1.deriv]
    exact hd
  · -- `G` near the boundary value, by the open mapping theorem for the extension
    obtain ⟨ε, hε, hsub, Φ, h1, h2, -, h4, h5, h6⟩ := hloc t ht
    have htb : (t : ℂ) ∈ ball (t : ℂ) ε := mem_ball_self hε
    have h7 := nhds_le_map_reflection h1 h4 h5 htb (ofReal_im t)
    rw [hΦe t ht ε hε Φ h1 h2 t ht htb] at h7
    intro U hU
    have h8 : Φ '' (U ∩ ball (t : ℂ) ε) ∈ 𝓝 (e t : ℂ) := h7 (image_mem_map (inter_mem hU (isOpen_ball.mem_nhds htb)))
    rw [mem_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds h8, self_mem_nhdsWithin] with w hw hws
    obtain ⟨a, ⟨haU, hab⟩, rfl⟩ := hw
    have hau : a ∈ upper := h6 a hab hws.1
    rw [mem_preimage, h2 ⟨hab, hau⟩, hGF a (hsub ⟨hab, hau⟩)]
    exact haU

/-- **Every interval in the image of a free interval** satisfies the hypothesis of the Wave Lemma. -/
theorem land_of_side_map {e : ℝ → ℝ} (he : ∀ t ∈ Ioo x y, Tendsto G (𝓝[strip h] (e t : ℂ)) (𝓝 (t : ℂ))) {a b a' b' : ℝ} (hxy : Ioo x y ⊆ Ioo a b) (himg : Ioo a' b' ⊆ e '' Ioo x y) :
    ∀ τ ∈ Ioo a' b', ∃ t ∈ Ioo a b, Tendsto G (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)) := fun τ hτ => by
  obtain ⟨t, ht, rfl⟩ := himg hτ
  exact ⟨t, hxy ht, he t ht⟩

/-- **The image is given by the boundary values at the ends**: if `e` tends to `a'` at the left end and to `b'` at the right end, the image of the free interval is `(a', b')`. -/
theorem image_side_map {e : ℝ → ℝ} (hxy : x < y) (hc : ContinuousOn e (Ioo x y)) {a' b' : ℝ} (ha : Tendsto e (𝓝[>] x) (𝓝 a')) (hb : Tendsto e (𝓝[<] y) (𝓝 b')) : Ioo a' b' ⊆ e '' Ioo x y := by
  intro τ hτ
  obtain ⟨s, hs, hsx⟩ := ((ha.eventually (gt_mem_nhds hτ.1)).and (Ioo_mem_nhdsGT hxy)).exists
  obtain ⟨u, hu, huy⟩ := ((hb.eventually (lt_mem_nhds hτ.2)).and (Ioo_mem_nhdsLT hxy)).exists
  exact (isPreconnected_Ioo.image e hc).Icc_subset (mem_image_of_mem e hsx) (mem_image_of_mem e huy) ⟨hs.le, hu.le⟩

namespace RingSystem

variable {r r' : ℝ} {H H' : Set ℂ} {θ Λ ψ φ : ℂ → ℂ} {n : ℕ} (S : RingSystem r r' h H H' θ Λ ψ φ n)

/-- **A free part of a side**: an interval `(x, y)` in `(a, b)` at which nothing of the larger tree is attached, and whose image under the boundary values of the iterate has the ends `a + k`, `b + k`. -/
structure FreePart (ψ φ Λ : ℂ → ℂ) (H' : Set ℂ) (h a b x y : ℝ) (k : ℤ) : Prop where
  lt : x < y
  sub : Ioo x y ⊆ Ioo a b
  free : ∀ t ∈ Ioo x y, ∃ ε > 0, ball (t : ℂ) ε ∩ upper ⊆ back ψ φ Λ H' '' strip h
  ends : ∀ e : ℝ → ℝ, (∀ t ∈ Ioo x y, Tendsto (Function.invFunOn (back ψ φ Λ H') (strip h)) (𝓝[upper] (t : ℂ)) (𝓝 (e t : ℂ))) → Tendsto e (𝓝[>] x) (𝓝 (a + k)) ∧ Tendsto e (𝓝[<] y) (𝓝 (b + k))

include S

/-- A free part satisfies the hypothesis of the Wave Lemma. -/
theorem FreePart.land {a b x y : ℝ} {k : ℤ} (P : FreePart ψ φ Λ H' h a b x y k) : ∀ τ ∈ Ioo (a + k) (b + k), ∃ t ∈ Ioo a b, Tendsto (back ψ φ Λ H') (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)) := by
  obtain ⟨h1, h2, h3⟩ := S.back_spec
  obtain ⟨e, -, hc, he, hG⟩ := exists_side_map h1 h2 h3 S.tendsto_height P.free
  obtain ⟨ha, hb⟩ := P.ends e he
  exact land_of_side_map hG P.sub (image_side_map P.lt hc ha hb)

/-- **The Wave Lemma for petals.** Finitely many sides `(a i, b i)`, at most one period long, each with two free parts that are mapped onto it, up to translations by different integers. This is the case of a petal `Q` with `f^N(Q) = Q`, where the iterate is `x ↦ 4 x` on the prime ends of `Q`. Then the arcs above each side have width at most `56 n / h + 3 h`. -/
theorem width_above_le_of_petals {ι : Type*} [Finite ι] {a b x₁ y₁ x₂ y₂ : ι → ℝ} {s t : ι → ℤ} (hab : ∀ i, a i < b i) (hab' : ∀ i, b i ≤ a i + 1) (hst : ∀ i, s i ≠ t i)
    (P₁ : ∀ i, FreePart ψ φ Λ H' h (a i) (b i) (x₁ i) (y₁ i) (s i)) (P₂ : ∀ i, FreePart ψ φ Λ H' h (a i) (b i) (x₂ i) (y₂ i) (t i)) (i : ι) :
    width (above (h / 2) (a i) (b i)) ≤ ENNReal.ofReal (56 * n / h + 3 * h) := by
  refine S.width_above_le (s := fun i => (s i : ℝ)) (t := fun i => (t i : ℝ)) (α := id) (β := id) hab hab' (fun i => FreePart.land S (P₁ i)) (fun i => FreePart.land S (P₂ i)) (fun i => ?_) i
  simp only [id]
  have h1 := hab i
  rcases lt_or_gt_of_ne (hst i) with h2 | h2
  · have h3 : (s i : ℝ) + 1 ≤ t i := by exact_mod_cast h2
    have := le_max_right (b i + (s i : ℝ)) (b i + (t i : ℝ))
    have := min_le_left (a i + (s i : ℝ)) (a i + (t i : ℝ))
    linarith
  · have h3 : (t i : ℝ) + 1 ≤ s i := by exact_mod_cast h2
    have := le_max_left (b i + (s i : ℝ)) (b i + (t i : ℝ))
    have := min_le_right (a i + (s i : ℝ)) (a i + (t i : ℝ))
    linarith

end RingSystem

end

end MLC.Waves

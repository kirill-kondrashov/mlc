import Mlc.Foundations.FDynPuzzleUniv
import Mlc.Foundations.FQcCrossing

/-!
# Moduli of the puzzle annuli under pull-back

The *ring* of the puzzle between the piece `P_n(y)` and the piece `P_{n+1}(y)` is
`closure P_n(y) ∖ P_{n+1}(y)`; its *modulus* is the extremal length of the family of curves of the
ring joining `∂P_{n+1}(y)` to `∂P_n(y)` (`ringMod`). This is the definition used for round
annuli in `FQcAnnulusComparison.lean`; no conformal chart of the ring is needed to compare moduli
under a map with bounded fibres (`extLength_joinFamily_image_le`).

* `PuzzleBase.ringMod_le_two_mul`: if the critical value lies in the inner piece, then
  `ringMod n (f x) ≤ 2 · ringMod (n+1) x` (the halving by the double cover).
* `PuzzleBase.ringMod_le_of_injOn`: if `f` is injective on `P_{m+1}(x)`, then
  `ringMod (m+1) (f x) ≤ ringMod (m+2) x` (the pull-back along a univalent branch does not decrease
  the modulus).

The compact containment `closure P_{k+1}(y) ⊆ P_k(y)` of nested pieces is a hypothesis of both
(`closure_piece_succ_subset` reduces it to: the closure of the depth-1 piece around `f^k y` does not
meet `Γ`). It fails for pieces along the rays at `α`.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

/-! ## Comparison of joining families under a map with bounded fibres -/

/-- **Modulus comparison under a map with bounded fibres.** If `f` is holomorphic on `U ⊇ G`, has
at most `d` preimages in `U`, and maps the ring `G` and its two ends into the ring `G'` and its ends
(which are disjoint), then the extremal length of the curves of `G'` joining `E'` to `F'` is at
most `d` times that of the curves of `G` joining `E` to `F`. -/
theorem extLength_join_le_of_image {U G E F G' E' F' : Set ℂ} {f : ℂ → ℂ} {d : ℕ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfm : Measurable f) (hGU : G ⊆ U)
    (hEF : Disjoint (f '' E) (f '' F)) (hd : 0 < d)
    (hcard : ∀ w : ℂ, {z ∈ U | f z = w}.encard ≤ d)
    (hG : f '' G ⊆ G') (hE : f '' E ⊆ E') (hF : f '' F ⊆ F') :
    MLC.Research.extLength volume (MLC.Foundations.Qc.joinFamilyMeasures G' E' F') ≤
      d * MLC.Research.extLength volume (MLC.Foundations.Qc.joinFamilyMeasures G E F) := by
  refine le_trans (MLC.Research.extLength_mono ?_)
    (MLC.Foundations.Qc.extLength_joinFamily_image_le hU hf hfm hGU hEF hd hcard)
  rintro μ ⟨γ, ⟨⟨hs, htr, hEγ, hFγ⟩, hr⟩, rfl⟩
  exact ⟨MLC.Foundations.Qc.curveMeasure γ, ⟨γ, ⟨⟨hs, htr.trans hG,
    hEγ.mono (inter_subset_inter_right _ hE), hFγ.mono (inter_subset_inter_right _ hF)⟩, hr⟩,
    rfl⟩, le_rfl⟩

/-- `z² + c = w` has at most two solutions. -/
lemma encard_fc_fibre_le (c w : ℂ) : {z ∈ (univ : Set ℂ) | fc c z = w}.encard ≤ 2 := by
  by_cases h : ∃ z₀ : ℂ, fc c z₀ = w
  · obtain ⟨z₀, hz₀⟩ := h
    have hsub : {z ∈ (univ : Set ℂ) | fc c z = w} ⊆ {z₀, -z₀} := by
      rintro z ⟨-, hz⟩
      have : z ^ 2 = z₀ ^ 2 := by
        simp only [fc] at hz hz₀
        linear_combination hz - hz₀
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans ?_)
    simp [Set.encard_singleton]
    norm_num
  · have : {z ∈ (univ : Set ℂ) | fc c z = w} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false]
      exact fun hz => h ⟨z, hz⟩
    rw [this]
    simp

/-! ## Closure and frontier of the pieces under `f` -/

/-- A point of the closure of a component of an open set `O` that lies in `O` is in the
component. -/
lemma mem_component_of_mem_closure {O : Set ℂ} (hO : IsOpen O) {x b : ℂ} (hb : b ∈ O)
    (hbcl : b ∈ closure (connectedComponentIn O x)) : b ∈ connectedComponentIn O x := by
  have hWo : IsOpen (connectedComponentIn O b) := hO.connectedComponentIn
  have hbW : b ∈ connectedComponentIn O b := mem_connectedComponentIn hb
  obtain ⟨y, hyW, hyV⟩ := mem_closure_iff.1 hbcl _ hWo hbW
  have h1 : connectedComponentIn O b = connectedComponentIn O y := connectedComponentIn_eq hyW
  have h2 : connectedComponentIn O x = connectedComponentIn O y := connectedComponentIn_eq hyV
  rw [h2, ← h1]
  exact hbW

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- `f` maps the closure of the piece of depth `n + 1` into the closure of the piece of depth `n`. -/
lemma closure_image_subset {n : ℕ} {x : ℂ} (hx : x ∈ B.domain (n + 1)) :
    fc c '' closure (B.piece (n + 1) x) ⊆ closure (B.piece n (fc c x)) := by
  refine (image_closure_subset_closure_image (differentiable_fc c).continuous).trans ?_
  rw [B.image_piece_succ hx]

/-- `f` maps the frontier of the piece of depth `n + 1` into the frontier of the piece of depth `n`. -/
lemma frontier_image_subset {n : ℕ} {x : ℂ} (hx : x ∈ B.domain (n + 1)) :
    fc c '' frontier (B.piece (n + 1) x) ⊆ frontier (B.piece n (fc c x)) := by
  rintro _ ⟨b, hb, rfl⟩
  have hbV : b ∉ B.piece (n + 1) x := by
    rw [(B.isOpen_piece (n + 1) x).frontier_eq] at hb
    exact hb.2
  have hbcl : b ∈ closure (B.piece (n + 1) x) := frontier_subset_closure hb
  have hU : IsOpen (B.piece n (fc c x)) := B.isOpen_piece n (fc c x)
  rw [hU.frontier_eq]
  refine ⟨B.closure_image_subset hx ⟨b, hbcl, rfl⟩, fun hfb => hbV ?_⟩
  rw [B.piece_succ_eq hx]
  refine mem_component_of_mem_closure (hU.preimage (differentiable_fc c).continuous) hfb ?_
  rw [← B.piece_succ_eq hx]
  exact hbcl

/-- **Nested pieces have nested closures** when the closure of the depth-`1` piece around `f^n y`
misses `Γ`: `closure P_{n+1}(y) ⊆ P_n(y)`. -/
lemma closure_piece_succ_subset {n : ℕ} {y : ℂ} (hy : y ∈ B.domain (n + 1))
    (hΓ : closure (B.piece 1 ((fc c)^[n] y)) ∩ B.Γ = ∅) :
    closure (B.piece (n + 1) y) ⊆ B.piece n y := by
  have hdom : ∀ z, z ∈ B.domain (n + 1) ↔ (fc c)^[n] z ∈ B.domain 1 := by
    intro z
    simp only [domain, Set.mem_preimage, Function.iterate_succ_apply']
    rfl
  have hy1 : (fc c)^[n] y ∈ B.domain 1 := (hdom y).1 hy
  have himg : (fc c)^[n] '' B.piece (n + 1) y ⊆ B.piece 1 ((fc c)^[n] y) := by
    refine (isPreconnected_connectedComponentIn.image _
      (continuous_iterate_fc c n).continuousOn).subset_connectedComponentIn
      ⟨y, B.mem_piece_self hy, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hdom z).1 (B.piece_subset_domain _ _ hz)
  have hcl : closure (B.piece (n + 1) y) ⊆ B.domain n := by
    intro w hw
    have hG : green_function c w ≤ B.ρ / 2 ^ (n + 1) := by
      have hsub : B.piece (n + 1) y ⊆ {z | green_function c z ≤ B.ρ / 2 ^ (n + 1)} :=
        fun z hz => (B.green_lt_of_mem_domain (B.piece_subset_domain _ _ hz)).le
      exact (isClosed_le (continuous_green_function c) continuous_const).closure_subset_iff.2
        hsub hw
    refine ⟨?_, ?_⟩
    · show green_function c ((fc c)^[n] w) < B.ρ
      rw [PuzzleBase.green_iterate]
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have : (2 : ℝ) ^ n * green_function c w ≤ B.ρ / 2 := by
        calc (2 : ℝ) ^ n * green_function c w ≤ 2 ^ n * (B.ρ / 2 ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left hG h2.le
          _ = B.ρ / 2 := by rw [pow_succ]; field_simp
      linarith [B.ρ_pos]
    · intro hwΓ
      have hmem : (fc c)^[n] w ∈ closure (B.piece 1 ((fc c)^[n] y)) :=
        closure_mono himg
          (image_closure_subset_closure_image (continuous_iterate_fc c n) ⟨w, hw, rfl⟩)
      have : (fc c)^[n] w ∈ closure (B.piece 1 ((fc c)^[n] y)) ∩ B.Γ := ⟨hmem, hwΓ⟩
      rw [hΓ] at this
      exact this
  exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
    (subset_closure (B.mem_piece_self hy)) hcl

/-- **The critical piece, generically**: if `P_n(f x)` contains `c`, then `P_{n+1}(x)` is the whole
preimage of `P_n(f x)`. -/
lemma piece_succ_eq_preimage {n : ℕ} {x : ℂ} (hx : x ∈ B.domain (n + 1))
    (hcrit : c ∈ B.piece n (fc c x)) :
    B.piece (n + 1) x = fc c ⁻¹' B.piece n (fc c x) := by
  have hx' : fc c x ∈ B.domain n := by rw [domain_succ] at hx; exact hx
  have hUc : IsPreconnected (B.piece n (fc c x)) := isPreconnected_connectedComponentIn
  have hUo : IsOpen (B.piece n (fc c x)) := B.isOpen_piece n (fc c x)
  have key : ∀ y, fc c y ∈ B.piece n (fc c x) →
      (0 : ℂ) ∈ connectedComponentIn (fc c ⁻¹' B.piece n (fc c x)) y := by
    intro y hy
    have himg := image_connectedComponentIn_preimage (differentiable_fc c).continuous
      (isOpenMap_fc c) (fun _ hB => isBounded_preimage_fc c hB) hUo hy
    rw [hUc.connectedComponentIn hy] at himg
    obtain ⟨v, hv, hvc⟩ : c ∈ fc c '' connectedComponentIn (fc c ⁻¹' B.piece n (fc c x)) y := by
      rw [himg]; exact hcrit
    have hv0 : v = 0 := by
      have : v ^ 2 = 0 := by simp only [fc] at hvc; linear_combination hvc
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rwa [hv0] at hv
  have hxx := key x (B.mem_piece_self hx')
  rw [B.piece_succ_eq hx]
  ext z
  constructor
  · intro hz
    exact connectedComponentIn_subset _ _ hz
  · intro hz
    have hz0 := key z hz
    have h1 := connectedComponentIn_eq hxx
    have h2 := connectedComponentIn_eq hz0
    rw [h1, ← h2]
    exact mem_connectedComponentIn (show z ∈ fc c ⁻¹' B.piece n (fc c x) from hz)

/-- The ring of the puzzle between `P_n(y)` and `P_{n+1}(y)`. -/
def ring (n : ℕ) (y : ℂ) : Set ℂ := closure (B.piece n y) \ B.piece (n + 1) y

/-- **The modulus of the ring**: the extremal length of the curves of the ring joining the inner
frontier `∂P_{n+1}(y)` to the outer frontier `∂P_n(y)`. -/
def ringMod (n : ℕ) (y : ℂ) : ℝ≥0∞ :=
  MLC.Research.extLength volume (MLC.Foundations.Qc.joinFamilyMeasures (B.ring n y)
    (frontier (B.piece (n + 1) y)) (frontier (B.piece n y)))

/-- **Halving of the modulus by the double cover** (Yoccoz's inequality, critical case). If the
critical value lies in `P_{n+1}(f x)`, and `closure P_{n+1}(f x) ⊆ P_n(f x)`, then
`ringMod n (f x) ≤ 2 · ringMod (n+1) x`. -/
theorem ringMod_le_two_mul {n : ℕ} {x : ℂ} (hx : x ∈ B.domain (n + 2))
    (hcrit : c ∈ B.piece (n + 1) (fc c x))
    (hnest : closure (B.piece (n + 1) (fc c x)) ⊆ B.piece n (fc c x)) :
    B.ringMod n (fc c x) ≤ 2 * B.ringMod (n + 1) x := by
  have hx1 : x ∈ B.domain (n + 1) := B.domain_succ_subset _ hx
  have hcrit' : c ∈ B.piece n (fc c x) := by
    have : B.piece (n + 1) (fc c x) ⊆ B.piece n (fc c x) :=
      B.piece_succ_subset (by rw [domain_succ] at hx; exact hx)
    exact this hcrit
  have e1 : B.piece (n + 1) x = fc c ⁻¹' B.piece n (fc c x) := B.piece_succ_eq_preimage hx1 hcrit'
  have e2 : B.piece (n + 2) x = fc c ⁻¹' B.piece (n + 1) (fc c x) :=
    B.piece_succ_eq_preimage hx hcrit
  refine extLength_join_le_of_image (U := univ) (d := 2) isOpen_univ
    (differentiable_fc c).differentiableOn (differentiable_fc c).continuous.measurable
    (subset_univ _) ?_ (by norm_num) (fun w => by simpa using encard_fc_fibre_le c w) ?_ ?_ ?_
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have h1 := B.frontier_image_subset hx ⟨a, ha, rfl⟩
    have h2 := B.frontier_image_subset hx1 ⟨b, hb, rfl⟩
    rw [hab] at h2
    have := hnest (frontier_subset_closure h1)
    rw [(B.isOpen_piece n (fc c x)).frontier_eq] at h2
    exact h2.2 this
  · rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
    refine ⟨?_, fun hfb => hb2 ?_⟩
    · exact B.closure_image_subset hx1 ⟨b, hb1, rfl⟩
    · rw [e2]; exact hfb
  · exact B.frontier_image_subset hx
  · exact B.frontier_image_subset hx1

/-- **Pull-back along a univalent branch does not decrease the modulus.** If `f` is injective on
`P_{m+1}(x)`, `closure P_{m+2}(x) ⊆ P_{m+1}(x)` and `closure P_{m+2}(f x) ⊆ P_{m+1}(f x)`, then
`ringMod (m+1) (f x) ≤ ringMod (m+2) x`. -/
theorem ringMod_le_of_injOn {m : ℕ} {x : ℂ} (hx : x ∈ B.domain (m + 3))
    (hinj : Set.InjOn (fc c) (B.piece (m + 1) x))
    (hnestUp : closure (B.piece (m + 2) x) ⊆ B.piece (m + 1) x)
    (hnestDown : closure (B.piece (m + 2) (fc c x)) ⊆ B.piece (m + 1) (fc c x)) :
    B.ringMod (m + 1) (fc c x) ≤ B.ringMod (m + 2) x := by
  have hx2 : x ∈ B.domain (m + 2) := B.domain_succ_subset _ hx
  have hx1 : x ∈ B.domain (m + 1) := B.domain_succ_subset _ hx2
  have hmono : B.piece (m + 3) x ⊆ B.piece (m + 1) x :=
    (B.piece_succ_subset hx).trans (B.piece_succ_subset hx2)
  have := extLength_join_le_of_image (U := B.piece (m + 1) x) (d := 1) (f := fc c)
    (G := B.ring (m + 2) x) (E := frontier (B.piece (m + 3) x))
    (F := frontier (B.piece (m + 2) x)) (G' := B.ring (m + 1) (fc c x))
    (E' := frontier (B.piece (m + 2) (fc c x))) (F' := frontier (B.piece (m + 1) (fc c x)))
    (B.isOpen_piece _ _) (differentiable_fc c).differentiableOn
    (differentiable_fc c).continuous.measurable
    (fun b hb => hnestUp hb.1) ?_ one_pos ?_ ?_ (B.frontier_image_subset hx)
    (B.frontier_image_subset hx2)
  · simp at this
    exact this
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have h1 := B.frontier_image_subset hx ⟨a, ha, rfl⟩
    have h2 := B.frontier_image_subset hx2 ⟨b, hb, rfl⟩
    rw [hab] at h2
    have := hnestDown (frontier_subset_closure h1)
    rw [(B.isOpen_piece (m + 1) (fc c x)).frontier_eq] at h2
    exact h2.2 this
  · intro w
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro a b ⟨ha, rfl⟩ ⟨hb, hab⟩
    exact (hinj hb ha hab).symm
  · rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
    refine ⟨B.closure_image_subset hx2 ⟨b, hb1, rfl⟩, fun hfb => hb2 ?_⟩
    rw [← B.image_piece_succ hx] at hfb
    obtain ⟨b', hb', hbb⟩ := hfb
    have hbU : b ∈ B.piece (m + 1) x := hnestUp hb1
    have hb'U : b' ∈ B.piece (m + 1) x := hmono hb'
    rw [hinj hb'U hbU hbb] at hb'
    exact hb'

end PuzzleBase

/-- **The modulus of the ring pulled back through the critical piece is at least half**
(stage S4, conditional route; the halving of Yoccoz's argument). Over a ray datum `d`: if the
critical value lies in `P_{n+1}(f x)` and the closure of the depth-`1` piece around `f^{n+1} x`
misses the rays `Γ`, then `mod(P_n(f x) ∖ P_{n+1}(f x)) ≤ 2 · mod(P_{n+1}(x) ∖ P_{n+2}(x))`, the
moduli being extremal lengths of the joining curves of the rings. -/
theorem puzzle_ring_modulus_critical {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {x : ℂ}
    (hx : x ∈ (d.toBase h hρ).domain (n + 2))
    (hcrit : c ∈ (d.toBase h hρ).piece (n + 1) (fc c x))
    (hint : closure ((d.toBase h hρ).piece 1 ((fc c)^[n] (fc c x))) ∩ d.Γ = ∅) :
    (d.toBase h hρ).ringMod n (fc c x) ≤ 2 * (d.toBase h hρ).ringMod (n + 1) x := by
  refine (d.toBase h hρ).ringMod_le_two_mul hx hcrit ?_
  refine (d.toBase h hρ).closure_piece_succ_subset ?_ hint
  rw [PuzzleBase.domain_succ] at hx
  exact hx

/-- **The modulus of the ring does not decrease under a univalent pull-back** (stage S4,
conditional route). Over a ray datum `d`: if the critical value avoids `P_m(f x)` and the closures
of the depth-`1` pieces around `f^{m+1} x` and `f^{m+2} x` miss the rays `Γ`, then
`mod(P_{m+1}(f x) ∖ P_{m+2}(f x)) ≤ mod(P_{m+2}(x) ∖ P_{m+3}(x))`. -/
theorem puzzle_ring_modulus_univalent {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} {x : ℂ}
    (hx : x ∈ (d.toBase h hρ).domain (m + 3))
    (hcrit : c ∉ (d.toBase h hρ).piece m (fc c x))
    (hint₁ : closure ((d.toBase h hρ).piece 1 ((fc c)^[m + 1] x)) ∩ d.Γ = ∅)
    (hint₂ : closure ((d.toBase h hρ).piece 1 ((fc c)^[m + 2] x)) ∩ d.Γ = ∅) :
    (d.toBase h hρ).ringMod (m + 1) (fc c x) ≤ (d.toBase h hρ).ringMod (m + 2) x := by
  have hx2 : x ∈ (d.toBase h hρ).domain (m + 2) := (d.toBase h hρ).domain_succ_subset _ hx
  have hx1 : x ∈ (d.toBase h hρ).domain (m + 1) := (d.toBase h hρ).domain_succ_subset _ hx2
  have hfx : fc c x ∈ (d.toBase h hρ).domain (m + 2) := by
    rw [PuzzleBase.domain_succ] at hx; exact hx
  refine (d.toBase h hρ).ringMod_le_of_injOn hx (puzzle_piece_injOn h hc d hρ m hx1 hcrit)
    ((d.toBase h hρ).closure_piece_succ_subset hx2 hint₁) ?_
  refine (d.toBase h hρ).closure_piece_succ_subset hfx ?_
  rw [← Function.iterate_succ_apply]
  exact hint₂

end

end MLC.Quadratic

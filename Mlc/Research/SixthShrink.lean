import Mlc.Research.SixthWakes
import Mlc.Research.TipShrink

/-!
# The wakes around the ray `1/6` shrink: `M` is locally connected at `i` and `-i`

Let `W_n` be the wakes of the parameter rays `L_n`, `R_n` (`SixthNest`), with roots `x_n`.

* `ptSide_two_iterate`: `f_c²` maps the side `(2L_{n+1}, 2R_{n+1})` into the side `(2L_n, 2R_n)`, bijectively
  (`image_two_side`, `injOn_two_side`). These sectors decrease to the angle `1/3`.
* `eq_landing_third` (rigidity): if `c ∈ M` is on the side `(L_n, R_n)` for every `n`, then `f_c(c)` is the landing point `z`
  of the ray `1/3`, a repelling fixed point of `f_c²`: the orbit of `f_c(c)` under `f_c²` stays on the side
  `(2L_1, 2R_1)`, where `f_c²` expands (`eq_fixed_of_orbit_mem`). So `f_c³(c) = f_c(c)`, and `c ∈ misiurewiczTail 1`.
* `SixthNest.shrink`: so `⋂ M ∩ closure W_n` is countable (it lies in the union of the finite sets and of the roots
  `x_n`); it is compact and connected, so it is one point, the landing point `±i` of the ray `1/6`.
* **`locallyConnectedAt_I`, `locallyConnectedAt_neg_I`**: `M` is locally connected at `i` and at `-i`, in the weak sense
  (connected im kleinen). One of the two is in the nest; the other follows by complex conjugation.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

variable {c α z : ℂ} {w : ℕ → ℂ}

/-! ## The map `f_c²` on the sides `(2L_n, 2R_n)` -/

/-- The common landing points `w n` of the dynamical rays `L_n`, `R_n`. -/
def SixthLanding (c : ℂ) (w : ℕ → ℂ) : Prop :=
  ∀ n, Tendsto (extRay (psiU c) (sixthL n)) (𝓝[>] 0) (𝓝 (w n)) ∧
    Tendsto (extRay (psiU c) (sixthR n)) (𝓝[>] 0) (𝓝 (w n))

/-- The side `(2L_n, 2R_n)` of the rays landing at `f_c(w n)`. -/
def sixthSide (c : ℂ) (w : ℕ → ℂ) (n : ℕ) : Set ℂ :=
  {p | PtSide (psiU c) (2 * sixthL n) (2 * sixthR n) (fc c (w n)) p}

lemma setOf_ptSide_add_int (ψ : ℂ → ℂ) (a b : ℝ) (v : ℂ) (k : ℤ) :
    {p | PtSide ψ (a + k) (b + k) v p} = {p | PtSide ψ a b v p} := by
  ext p
  constructor
  · intro h
    have := PtSide.add_int h (-k)
    rwa [show a + k + ((-k : ℤ) : ℝ) = a by push_cast; ring,
      show b + k + ((-k : ℤ) : ℝ) = b by push_cast; ring] at this
  · exact fun h => PtSide.add_int h k

section Side

variable (hc : c ∈ MandelbrotSet) (hw : SixthLanding c w)
include hc hw

lemma SixthLanding.double (n : ℕ) : Tendsto (extRay (psiU c) (2 * sixthL n)) (𝓝[>] 0) (𝓝 (fc c (w n))) ∧
    Tendsto (extRay (psiU c) (2 * sixthR n)) (𝓝[>] 0) (𝓝 (fc c (w n))) :=
  ⟨(isInvBottcher_psiU hc).tendsto_extRay_double (hw n).1, (isInvBottcher_psiU hc).tendsto_extRay_double (hw n).2⟩

lemma SixthLanding.quad (n : ℕ) :
    Tendsto (extRay (psiU c) (2 * (2 * sixthL (n + 1)))) (𝓝[>] 0) (𝓝 (fc c (fc c (w (n + 1))))) ∧
      Tendsto (extRay (psiU c) (2 * (2 * sixthR (n + 1)))) (𝓝[>] 0) (𝓝 (fc c (fc c (w (n + 1))))) :=
  ⟨(isInvBottcher_psiU hc).tendsto_extRay_double (hw.double hc (n + 1)).1,
    (isInvBottcher_psiU hc).tendsto_extRay_double (hw.double hc (n + 1)).2⟩

/-- `f_c²(w (n+1)) = -w n`: the rays `4L_{n+1} = L_n + 1/2` land there. -/
lemma SixthLanding.fc_fc (n : ℕ) : fc c (fc c (w (n + 1))) = -w n := by
  have h1 := (hw.quad hc n).1
  rw [show 2 * (2 * sixthL (n + 1)) = sixthL n + 1 / 2 by linarith [(four_mul_sixth_succ n).1]] at h1
  exact tendsto_nhds_unique h1 ((isInvBottcher_psiU hc).tendsto_extRay_add_half hc (hw n).1)

/-- `f_c²` maps the side of level `n + 1` onto the side of level `n`. -/
theorem image_two_side (n : ℕ) : (fc c)^[2] '' sixthSide c w (n + 1) = sixthSide c w n := by
  have hψ := isInvBottcher_psiU hc
  obtain ⟨b1, b2⟩ := sixth_succ_bounds n
  obtain ⟨-, b3, b4, -⟩ := sixth_bounds (n + 1)
  obtain ⟨e1, e2⟩ := four_mul_sixth_succ n
  have hq := hw.quad hc n
  show (fun p => fc c (fc c p)) '' _ = _
  rw [← image_image (fc c) (fc c)]
  unfold sixthSide
  rw [image_fc_ptSide hψ hc (by linarith) (by linarith) (hw.double hc _).1 (hw.double hc _).2,
    image_fc_ptSide hψ hc (by linarith) (by linarith) hq.1 hq.2, hw.fc_fc hc, fc_neg,
    show 2 * (2 * (2 * sixthL (n + 1))) = 2 * sixthL n + ((1 : ℤ) : ℝ) by push_cast; linarith,
    show 2 * (2 * (2 * sixthR (n + 1))) = 2 * sixthR n + ((1 : ℤ) : ℝ) by push_cast; linarith,
    setOf_ptSide_add_int]

lemma fc_mem_mid (n : ℕ) {p : ℂ} (hp : p ∈ sixthSide c w (n + 1)) :
    PtSide (psiU c) (2 * (2 * sixthL (n + 1))) (2 * (2 * sixthR (n + 1))) (fc c (fc c (w (n + 1)))) (fc c p) := by
  obtain ⟨b1, b2⟩ := sixth_succ_bounds n
  exact PtSide.map_fc (isInvBottcher_psiU hc) hc (by linarith) (hw.double hc _).1 (hw.double hc _).2 hp

theorem injOn_two_side (n : ℕ) : InjOn (fc c)^[2] (sixthSide c w (n + 1)) := by
  have hψ := isInvBottcher_psiU hc
  obtain ⟨b1, b2⟩ := sixth_succ_bounds n
  have hq := hw.quad hc n
  intro p hp q hq' e
  exact injOn_fc_ptSide hψ hc (by linarith) (hw.double hc _).1 (hw.double hc _).2 hp hq'
    (injOn_fc_ptSide hψ hc (by linarith) hq.1 hq.2 (fc_mem_mid hc hw n hp) (fc_mem_mid hc hw n hq') e)

/-- The critical points of `f_c²` are not on the side of level `n + 1`. -/
lemma deriv_two_ne (n : ℕ) {p : ℂ} (hp : p ∈ sixthSide c w (n + 1)) : deriv ((fc c)^[2]) p ≠ 0 := by
  have hψ := isInvBottcher_psiU hc
  obtain ⟨b1, b2⟩ := sixth_succ_bounds n
  have hq := hw.quad hc n
  intro hd
  obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c p 2).1 hd
  interval_cases j
  · have h0' : p = 0 := h0
    subst h0'
    exact PtSide.not_neg_of_lt hψ hc (by linarith) (hw.double hc _).1 (hw.double hc _).2 hp
      (by rw [neg_zero]; exact hp)
  · have h0' : fc c p = 0 := h0
    have hm := fc_mem_mid hc hw n hp
    rw [h0'] at hm
    exact PtSide.not_neg_of_lt hψ hc (by linarith) hq.1 hq.2 hm (by rw [neg_zero]; exact hm)

/-- The iterates of `f_c²` lower the level of the side. -/
theorem ptSide_two_iterate (n k : ℕ) : ∀ p ∈ sixthSide c w (n + k), ((fc c)^[2])^[k] p ∈ sixthSide c w n := by
  induction k with
  | zero => exact fun p hp => hp
  | succ k ih =>
    intro p hp
    rw [Function.iterate_succ_apply]
    refine ih _ ?_
    rw [← image_two_side hc hw (n + k)]
    exact mem_image_of_mem _ hp

/-- **Rigidity.** If `c ∈ M` is on the side `(L_n, R_n)` for every `n`, then `f_c(c)` is the landing point of the ray
`1/3`. -/
theorem eq_landing_third (hα : SeventhsAt c α)
    (hz : Tendsto (extRay (psiU c) (1 / 3)) (𝓝[>] 0) (𝓝 z)) (hfz : (fc c)^[2] z = z)
    (hrep : 1 < ‖deriv ((fc c)^[2]) z‖)
    (hS : ∀ n, PtSide (psiU c) (sixthL n) (sixthR n) (w n) c) : fc c c = z := by
  have hψ := isInvBottcher_psiU hc
  have hcK : c ∈ K c := by
    have := fc_mem_K_iff.2 (zero_mem_K hc)
    simpa [fc] using this
  obtain ⟨b1, b2⟩ := sixth_succ_bounds 0
  obtain ⟨-, b3, b4, -⟩ := sixth_bounds (0 + 1)
  have eL := sixthL_zero
  have eR := sixthR_zero
  -- `w 0 = α`
  have hw0 : w 0 = α := by
    have := (hw 0).1
    rw [sixthL_zero] at this
    exact tendsto_nhds_unique this (tendsto_extRay_of_dynRay hα.land₁)
  have hα0 : α ≠ 0 := by
    intro e
    have := hα.repelling
    rw [e] at this
    norm_num at this
  have hv : ∀ p : ℂ, p = α → fc c (w 1) ≠ p := by
    rintro p rfl e
    have h2 := hw.fc_fc hc 0
    rw [zero_add, e, hα.fixed, hw0] at h2
    exact hα0 (self_eq_neg.1 h2)
  have hw0' : fc c (w 0) = α := by rw [hw0, hα.fixed]
  -- the domains
  have hd0 := hw.double hc 0
  have hd1 := hw.double hc (0 + 1)
  have hSeq := hψ.setOf_ptSide (by linarith) (by linarith) hd1.1 hd1.2
  have hUeq := hψ.setOf_ptSide (by linarith) (by linarith) hd0.1 hd0.2
  have hΓ := (hψ.toExt.isClosed_rayGraph hd1.1 hd1.2).isOpen_compl
  have hSo : IsOpen (sixthSide c w (0 + 1)) := hψ.isOpen_ptSide (by linarith) (by linarith) hd1.1 hd1.2
  have hUo : IsOpen (sixthSide c w 0) := hψ.isOpen_ptSide (by linarith) (by linarith) hd0.1 hd0.2
  have hUc : IsPreconnected (sixthSide c w 0) := by
    unfold sixthSide; rw [hUeq]; exact isPreconnected_connectedComponentIn
  have hSU : sixthSide c w (0 + 1) ⊆ sixthSide c w 0 := fun p hp =>
    PtSide.mono hψ hc (by linarith) (by linarith) (by linarith) hd1.1 hd1.2 hd0.2 hp
  -- `z` is on the side of level `1`
  have hzS : z ∈ sixthSide c w (0 + 1) := by
    refine hψ.ptSide_of_landing (by linarith) hd1.1 (by linarith) (by linarith) hz ?_
    intro e
    have h2 : (fc c)^[2] z = α := by
      show fc c (fc c z) = α
      rw [e, hw.fc_fc hc 0, fc_neg, hw0']
    exact hv z (hfz.symm.trans h2) e.symm
  have hvU : fc c (w (0 + 1)) ∈ sixthSide c w 0 :=
    hψ.ptSide_of_landing (by linarith) hd0.1 (by linarith) (by linarith) hd1.1 (by rw [hw0']; exact hv α rfl)
  -- the closure of the side in `K`
  have hcl : closure (sixthSide c w (0 + 1)) ∩ K c ⊆ sixthSide c w 0 := by
    rintro p ⟨hp, hpK⟩
    by_cases hpΓ : p ∈ rayGraph (psiU c) (2 * sixthL (0 + 1)) (2 * sixthR (0 + 1)) (fc c (w (0 + 1)))
    · rcases hpΓ with rfl | ⟨s, hs, e | e⟩
      · exact hvU
      · exact (hψ.extRay_not_mem _ hs (e ▸ hpK)).elim
      · exact (hψ.extRay_not_mem _ hs (e ▸ hpK)).elim
    · refine hSU ?_
      by_contra hpS
      have hTo : IsOpen ((rayGraph (psiU c) (2 * sixthL (0 + 1)) (2 * sixthR (0 + 1)) (fc c (w (0 + 1))))ᶜ \
          sixthSide c w (0 + 1)) := by
        unfold sixthSide; rw [hSeq]; exact isOpen_diff_connectedComponentIn hΓ _
      obtain ⟨v, hv, hvS⟩ := mem_closure_iff.1 hp _ hTo ⟨hpΓ, hpS⟩
      exact hv.2 hvS
  -- the orbit of `f(c)`
  have hy : ∀ k, ((fc c)^[2])^[k] (fc c c) ∈ sixthSide c w (0 + 1) := fun k => by
    refine ptSide_two_iterate hc hw (0 + 1) k _ ?_
    obtain ⟨g1, g2, g3, g4⟩ := sixth_bounds (0 + 1 + k)
    exact PtSide.map_fc hψ hc (by linarith) (hw _).1 (hw _).2 (hS _)
  have hyK : ∀ k, ((fc c)^[2])^[k] (fc c c) ∈ K c := by
    intro k
    induction k with
    | zero => exact fc_mem_K_iff.2 hcK
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fc_mem_K_iff.2 (fc_mem_K_iff.2 ih)
  refine eq_fixed_of_orbit_mem (g := fun p => √(green_function c p)) (differentiable_iterate_fc c 2) hSo hUo hUc
    hSU (injOn_two_side hc hw 0) (image_two_side hc hw 0) (fun p hp => deriv_two_ne hc hw 0 hp)
    (continuous_green_function c).sqrt (fun p => Real.sqrt_nonneg _) (fun p => ?_) (fun B => ?_) hzS hfz hrep hy
    ((filled_julia_set_compact c).inter_left isClosed_closure) hcl fun k => ⟨subset_closure (hy k), hyK k⟩
  · show √(green_function c (fc c (fc c p))) = _
    rw [PuzzleBase.green_fc, PuzzleBase.green_fc,
      show 2 * (2 * green_function c p) = 2 ^ 2 * green_function c p by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · refine ⟨_, fun p hp => norm_le_of_green_le c (B := B ^ 2) ?_⟩
    have h0 := green_function_nonneg c p
    calc green_function c p = √(green_function c p) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp 2

end Side

/-! ## The intersection of the closed limbs -/

namespace SixthNest

variable {x : ℕ → ℂ}

/-- A parameter of `M` in all the wakes is in a finite set `misiurewiczTail n`. -/
theorem mem_tail_of_mem_wakes (h : SixthNest x) (hc : c ∈ MandelbrotSet)
    (hcW : ∀ n, c ∈ wake (sixthL n) (sixthR n) (x n)) : ∃ n, c ∈ misiurewiczTail n := by
  by_contra hZ
  rw [not_exists] at hZ
  have h₁ := h.land₁_zero
  have h₂ := h.land₂_zero
  have hc0 := h.wake_subset_zero 0 (hcW 0)
  obtain ⟨⟨α, hα⟩, hS0⟩ := sideIn_sevenths_of_mem_wake h.root h₁ h₂ hc hc0
  have hside := fun n => h.sideIn n hc (hcW n) (hZ _)
  choose w φ s hw₁ hw₂ hs hφ₁ hφ₂ hJ using hside
  have hw : SixthLanding c w := fun n => ⟨tendsto_extRay_of_dynRay (hw₁ n), tendsto_extRay_of_dynRay (hw₂ n)⟩
  -- the ray `1/3` lands at a repelling point of period `2`
  have hopp : ∀ {φ : ℝ} {y : ℂ}, 2 / 7 < φ ∧ φ < 1 / 7 + 1 → Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 y) → c ≠ y := by
    rintro φ y hφ hy rfl
    exact not_mem_wake_of_tendsto_opposite h₁ h₂ (by norm_num) (by norm_num) hφ hy hc0
  obtain ⟨z, hz, hfz, hrep⟩ := landing_repelling_of_not_parabolic hc (by norm_num : 1 ≤ 2) third_periodic (by
    rintro ⟨v, hfix, hd⟩
    rcases parabolic_two_cases hfix hd with ⟨e, -⟩ | e
    · exact hopp ⟨by norm_num, by norm_num⟩ paraRay_one_lands e
    · exact hopp ⟨by norm_num, by norm_num⟩ paraRay_one_third_lands e)
  have hcz := eq_landing_third hc hw hα (tendsto_extRay_of_dynRay hz) hfz hrep
    fun n => ⟨φ n, s n, hs n, hφ₁ n, hφ₂ n, hJ n⟩
  refine hZ 1 ⟨1, le_rfl, ?_⟩
  show (fc c)^[2] (fc c c) = fc c c
  rw [hcz, hfz]

/-- **The closed limbs `M ∩ closure W_n` shrink to the landing point `±i` of the ray `1/6`.** -/
theorem shrink (h : SixthNest x) : ∃ s : ℂ, (s = I ∨ s = -I) ∧ s ∈ MandelbrotSet ∧
    (∀ n, s ∈ wake (sixthL n) (sixthR n) (x n)) ∧
    ∀ ε > 0, ∃ n, MandelbrotSet ∩ closure (wake (sixthL n) (sixthR n) (x n)) ⊆ ball s ε := by
  obtain ⟨s, hsI, hsM, hsW⟩ := h.exists_mem_wake
  refine ⟨s, hsI, hsM, hsW, fun ε hε => ?_⟩
  set L : ℕ → Set ℂ := fun n => MandelbrotSet ∩ closure (wake (sixthL n) (sixthR n) (x n)) with hL
  have hanti : Antitone L := antitone_nat_of_succ_le fun n =>
    inter_subset_inter_right _ (closure_mono (h.wake_succ_subset n))
  have hLc : ∀ n, IsCompact (L n) := fun n => isCompact_mandelbrot.inter_right isClosed_closure
  have hsL : ∀ n, s ∈ L n := fun n => ⟨hsM, subset_closure (hsW n)⟩
  have hconn : IsPreconnected (⋂ n, L n) := isPreconnected_iInter_antitone hanti hLc fun n =>
    isPreconnected_mandelbrot_inter_closure_wake (h.land₁ n) (h.land₂ n)
  have hcount : (⋂ n, L n).Countable := by
    refine ((countable_range x).union
      (countable_iUnion fun n => (finite_misiurewiczTail n).countable)).mono ?_
    intro a ha
    rw [mem_iInter] at ha
    by_cases hax : a ∈ range x
    · exact Or.inl hax
    · right
      refine mem_iUnion.2 (h.mem_tail_of_mem_wakes (ha 0).1 fun n => ?_)
      by_contra haW
      have hfr : a ∈ frontier (wake (sixthL n) (sixthR n) (x n)) :=
        ⟨(ha n).2, by rwa [(isOpen_wake (h.land₁ n) (h.land₂ n)).interior_eq]⟩
      rcases frontier_wake_subset (h.land₁ n) (h.land₂ n) hfr with e | ⟨t, ht, e | e⟩
      · exact hax ⟨n, e.symm⟩
      · exact paraRay_mem ht (e ▸ (ha 0).1)
      · exact paraRay_mem ht (e ▸ (ha 0).1)
  have hsing : ∀ a ∈ ⋂ n, L n, a = s := fun a ha =>
    hcount.isTotallyDisconnected _ Subset.rfl hconn ha (mem_iInter.2 hsL)
  exact exists_subset_nhds_of_isCompact (directed_of_isDirected_le fun _ _ h => hanti h) hLc
    (isOpen_ball.mem_nhdsSet.2 fun a ha => by rw [hsing a ha]; exact mem_ball_self hε)

end SixthNest

/-! ## Local connectivity -/

/-- Local connectivity of `M` at a point passes to the conjugate point. -/
theorem locallyConnectedAt_conj (hc : c ∈ MandelbrotSet)
    (h : MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩) :
    MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨conj c, conj_mem_mandelbrot.2 hc⟩ := by
  set e : MandelbrotSet → MandelbrotSet := fun a => ⟨conj a.1, conj_mem_mandelbrot.2 a.2⟩ with he
  have hec : Continuous e := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
  have hee : ∀ a, e (e a) = a := fun a => Subtype.ext (Complex.conj_conj a.1)
  intro U hU
  obtain ⟨V, hV, hVc, hVU⟩ := h (e ⁻¹' U) (hec.continuousAt.preimage_mem_nhds hU)
  refine ⟨e '' V, ?_, hVc.image e hec.continuousOn, by rintro _ ⟨a, ha, rfl⟩; exact hVU ha⟩
  have hV' : V ∈ 𝓝 (e ⟨conj c, conj_mem_mandelbrot.2 hc⟩) := by
    rw [show e ⟨conj c, conj_mem_mandelbrot.2 hc⟩ = ⟨c, hc⟩ from Subtype.ext (Complex.conj_conj c)]
    exact hV
  filter_upwards [hec.continuousAt.preimage_mem_nhds hV'] with a ha
  exact ⟨e a, ha, hee a⟩

/-- `M` is locally connected at `i` and at `-i`, which are in `M`. -/
theorem locallyConnectedAt_I_and_neg : (∃ h : I ∈ MandelbrotSet, MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨I, h⟩) ∧
    ∃ h : -I ∈ MandelbrotSet, MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨-I, h⟩ := by
  obtain ⟨x, hx⟩ := exists_sixthNest
  obtain ⟨s, hsI, hsM, hsW, hshr⟩ := hx.shrink
  have hs := locallyConnectedAt_of_shrinking_wakes hsM sixthL sixthR x hx.land₁ hx.land₂ hsW hshr
  have hs' := locallyConnectedAt_conj hsM hs
  have hsM' := conj_mem_mandelbrot.2 hsM
  rcases hsI with rfl | rfl
  · refine ⟨⟨hsM, hs⟩, ?_⟩
    have e : conj I = -I := Complex.conj_I
    simp only [e] at hs' hsM'
    exact ⟨hsM', hs'⟩
  · refine ⟨?_, ⟨hsM, hs⟩⟩
    have e : conj (-I) = I := by rw [map_neg, Complex.conj_I, neg_neg]
    simp only [e] at hs' hsM'
    exact ⟨hsM', hs'⟩

/-- **The Mandelbrot set is locally connected at `i`**, in the weak sense (connected im kleinen). -/
theorem locallyConnectedAt_I (h : I ∈ MandelbrotSet) :
    MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨I, h⟩ := locallyConnectedAt_I_and_neg.1.2

/-- **The Mandelbrot set is locally connected at `-i`**, in the weak sense (connected im kleinen). -/
theorem locallyConnectedAt_neg_I (h : -I ∈ MandelbrotSet) :
    MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨-I, h⟩ := locallyConnectedAt_I_and_neg.2.2

end

end MLC.Quadratic

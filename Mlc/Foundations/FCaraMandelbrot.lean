import Mlc.Foundations.FCaraExtension
import Mlc.Foundations.FDynParaRay

/-!
# Local connectivity of the Mandelbrot set and the boundary values of `Φ_M⁻¹`

Carathéodory's theorem for the exterior of `M` (Douady–Hubbard; Pommerenke, *Boundary behaviour of
conformal maps*, Theorem 2.1). The inverse `Ψ = psiM : {|w| > 1} → ℂ ∖ M` of `Φ_M` is a conformal
isomorphism, and the following are equivalent (`mandelbrot_locallyConnected_tfae`):

1. `M` is locally connected;
2. `∂M` is locally connected;
3. `Ψ` extends continuously to `{|w| ≥ 1}`.

If they hold, every parameter ray lands, the landing point depends continuously on the angle, and the
landing map is onto `∂M` (`exists_landing_map`).

Proof. (1) ⇒ (3): in the coordinate `1/w` the map is `g(w) = 1/Ψ(1/w)`, `g(0) = 0`, a holomorphic
injection of the unit disc onto a bounded domain whose complement is `1/(M ∖ {0})`; the local
connectivity of the compact set `M` joins near boundary points inside that complement, and
`exists_continuousOn_closedBall_of_compl_joined` (Tau Ceti's length–area method with Janiszewski's
theorem) extends `g`. (3) ⇒ (2): the extension maps the circle onto `∂M`, because `Φ_M` is proper.
(2) ⇒ (1): `locallyConnectedSpace_of_frontier`.
-/

open Bornology Complex Filter Metric Set Topology

namespace MLC.Quadratic

noncomputable section

/-- `Ψ = Φ_M⁻¹` is holomorphic on the exterior of the unit disc. -/
theorem differentiableOn_psiM : DifferentiableOn ℂ psiM {w : ℂ | 1 < ‖w‖} := by
  have h := DifferentiableOn.invFunOn phiMExt_differentiableOn
    isClosed_mandelbrot.isOpen_compl phiMExt_injOn
  refine h.mono fun w hw => ?_
  obtain ⟨c, hc, rfl⟩ := phiMExt_surjective hw
  exact mem_image_of_mem _ hc

lemma psiM_injOn : InjOn psiM {w : ℂ | 1 < ‖w‖} := fun w hw w' hw' h => by
  rw [← (psiM_mem hw).2, ← (psiM_mem hw').2, h]

/-- `Ψ(w) → ∞` as `w → ∞`. -/
theorem tendsto_psiM_cobounded : Tendsto psiM (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
  intro R
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).image continuous_greenM).bddAbove
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max 1 (Real.exp B))] with w hw
  have hw1 : 1 < ‖w‖ := (le_max_left _ _).trans_lt hw
  by_contra hlt
  have hmem : psiM w ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 (not_le.1 hlt).le
  have h1 : greenM (psiM w) ≤ B := hB (mem_image_of_mem _ hmem)
  have h2 := norm_phiMExt (psiM_mem hw1).1
  rw [(psiM_mem hw1).2] at h2
  have h3 : ‖w‖ ≤ Real.exp B := h2 ▸ Real.exp_le_exp.2 h1
  exact absurd ((le_max_right _ _).trans_lt hw) (not_lt.2 h3)

/-! ### The coordinate at infinity -/

/-- `g(w) = 1/Ψ(1/w)`, `g(0) = 0`. -/
def psiInv (w : ℂ) : ℂ := if w = 0 then 0 else (psiM w⁻¹)⁻¹

lemma psiInv_of_ne {w : ℂ} (hw : w ≠ 0) : psiInv w = (psiM w⁻¹)⁻¹ := ite_eq_right hw

@[simp] lemma psiInv_zero : psiInv 0 = 0 := ite_eq_left rfl

lemma one_lt_norm_inv {w : ℂ} (h0 : w ≠ 0) (hw : w ∈ ball (0 : ℂ) 1) : 1 < ‖w⁻¹‖ := by
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 (mem_ball_zero_iff.1 hw)

lemma quarter_le_norm_of_notMem_interior {c : ℂ} (hc : c ∉ interior MandelbrotSet) :
    1 / 4 ≤ ‖c‖ := by
  by_contra h
  exact hc (ball_quarter_subset_interior_mandelbrot (mem_ball_zero_iff.2 (not_le.1 h)))

lemma quarter_le_norm_of_notMem {c : ℂ} (hc : c ∉ MandelbrotSet) : 1 / 4 ≤ ‖c‖ :=
  quarter_le_norm_of_notMem_interior fun h => hc (interior_subset h)

lemma ne_zero_of_notMem {c : ℂ} (hc : c ∉ MandelbrotSet) : c ≠ 0 := by
  rintro rfl
  have := quarter_le_norm_of_notMem hc
  norm_num at this

theorem differentiableOn_psiInv : DifferentiableOn ℂ psiInv (ball 0 1) := by
  have hcont : ContinuousAt psiInv 0 := by
    rw [continuousAt_iff_punctured_nhds, psiInv_zero]
    have h : Tendsto (fun w : ℂ => (psiM w⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_psiM_cobounded.comp tendsto_inv₀_nhdsNE_zero)
    exact h.congr' (eventually_nhdsWithin_of_forall fun w hw => (psiInv_of_ne hw).symm)
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds (0 : ℂ) one_pos)).1 ⟨?_, hcont⟩
  have hinv : DifferentiableOn ℂ (fun w : ℂ => w⁻¹) (ball 0 1 \ {0}) :=
    differentiableOn_inv.mono fun w hw => hw.2
  have hcomp : DifferentiableOn ℂ (fun w : ℂ => psiM w⁻¹) (ball 0 1 \ {0}) :=
    differentiableOn_psiM.comp hinv fun w hw => one_lt_norm_inv hw.2 hw.1
  refine (hcomp.inv fun w hw =>
    ne_zero_of_notMem (psiM_mem (one_lt_norm_inv hw.2 hw.1)).1).congr fun w hw => ?_
  exact psiInv_of_ne hw.2

lemma psiInv_ne_zero {w : ℂ} (h0 : w ≠ 0) (hw : w ∈ ball (0 : ℂ) 1) : psiInv w ≠ 0 := by
  rw [psiInv_of_ne h0]
  exact inv_ne_zero (ne_zero_of_notMem (psiM_mem (one_lt_norm_inv h0 hw)).1)

theorem injOn_psiInv : InjOn psiInv (ball 0 1) := by
  intro w hw w' hw' h
  by_cases h0 : w = 0 <;> by_cases h0' : w' = 0
  · rw [h0, h0']
  · subst h0
    exact absurd (h.symm.trans psiInv_zero) (psiInv_ne_zero h0' hw')
  · subst h0'
    exact absurd (h.trans psiInv_zero) (psiInv_ne_zero h0 hw)
  · rw [psiInv_of_ne h0, psiInv_of_ne h0'] at h
    exact inv_injective (psiM_injOn (one_lt_norm_inv h0 hw) (one_lt_norm_inv h0' hw')
      (inv_injective h))

/-- The complement of the image of `g` is `1/(M ∖ {0})`. -/
theorem notMem_image_psiInv_iff {z : ℂ} :
    z ∉ psiInv '' ball 0 1 ↔ z ≠ 0 ∧ z⁻¹ ∈ MandelbrotSet := by
  constructor
  · intro h
    have hz : z ≠ 0 := by
      rintro rfl
      exact h ⟨0, mem_ball_self one_pos, psiInv_zero⟩
    refine ⟨hz, ?_⟩
    by_contra hzM
    have h1 := one_lt_norm_phiMExt hzM
    have h0 : PhiMExt z⁻¹ ≠ 0 := norm_pos_iff.1 (one_pos.trans h1)
    refine h ⟨(PhiMExt z⁻¹)⁻¹, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ h1
    · rw [psiInv_of_ne (inv_ne_zero h0), inv_inv, psiM_phiMExt hzM, inv_inv]
  · rintro ⟨hz, hzM⟩ ⟨w, hw, rfl⟩
    by_cases h0 : w = 0
    · subst h0; exact hz psiInv_zero
    · rw [psiInv_of_ne h0, inv_inv] at hzM
      exact (psiM_mem (one_lt_norm_inv h0 hw)).1 hzM

theorem isBounded_image_psiInv : IsBounded (psiInv '' ball 0 1) := by
  refine isBounded_closedBall (x := (0 : ℂ)) (r := 4) |>.subset ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff]
  by_cases h0 : w = 0
  · subst h0; simp
  · rw [psiInv_of_ne h0, norm_inv]
    have := quarter_le_norm_of_notMem (psiM_mem (one_lt_norm_inv h0 hw)).1
    calc ‖psiM w⁻¹‖⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      _ = 4 := by norm_num

/-- A boundary point `u` of the image of `g` is `1/c` with `c ∈ M` and `1/4 ≤ |c| ≤ 2`. -/
lemma frontier_image_psiInv {u : ℂ} (hu : u ∈ frontier (psiInv '' ball 0 1)) :
    u ≠ 0 ∧ u⁻¹ ∈ MandelbrotSet ∧ 1 / 4 ≤ ‖u⁻¹‖ ∧ ‖u⁻¹‖ ≤ 2 := by
  have ho : IsOpen (psiInv '' ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball differentiableOn_psiInv
      injOn_psiInv
  rw [ho.frontier_eq] at hu
  obtain ⟨h0, hM⟩ := notMem_image_psiInv_iff.1 hu.2
  refine ⟨h0, hM, ?_, mem_closedBall_zero_iff.1 (mandelbrot_subset_closedBall hM)⟩
  have h4 : ‖u‖ ≤ 4 := by
    have hcl : closure (psiInv '' ball 0 1) ⊆ closedBall (0 : ℂ) 4 := by
      refine closure_minimal ?_ isClosed_closedBall
      rintro z hz
      rw [mem_closedBall_zero_iff]
      by_contra h
      have hz4 : 4 < ‖z‖ := not_le.1 h
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      refine notMem_image_psiInv_iff.2 ⟨hz0, ball_quarter_subset_mandelbrot ?_⟩ hz
      rw [mem_ball_zero_iff, norm_inv]
      calc ‖z‖⁻¹ < (4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hz4
        _ = 1 / 4 := by norm_num
    exact mem_closedBall_zero_iff.1 (hcl hu.1)
  rw [norm_inv]
  calc (1 / 4 : ℝ) = 4⁻¹ := by norm_num
    _ ≤ ‖u‖⁻¹ := inv_anti₀ (norm_pos_iff.2 h0) h4

/-- `1/z` is Lipschitz away from `0`. -/
lemma dist_inv_le {x y : ℂ} {m : ℝ} (hm : 0 < m) (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) :
    dist x⁻¹ y⁻¹ ≤ dist x y / m ^ 2 := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hm.trans_le hx)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hm.trans_le hy)
  have h : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp
  rw [dist_eq_norm, h, norm_div, norm_mul, ← dist_eq_norm, dist_comm y x]
  have : m ^ 2 ≤ ‖x‖ * ‖y‖ := by rw [sq]; exact mul_le_mul hx hy hm.le (norm_nonneg _)
  gcongr

/-- If `M` is locally connected, near boundary points of the image of `g` are joined by small
connected subsets of its complement. -/
theorem compl_joined_of_locallyConnected (h : LocallyConnectedSpace MandelbrotSet) :
    ∀ ε > 0, ∃ δ > 0, ∀ u ∈ frontier (psiInv '' ball 0 1), ∀ v ∈ frontier (psiInv '' ball 0 1),
      dist u v < δ → ∃ C ⊆ (psiInv '' ball 0 1)ᶜ, IsConnected C ∧ u ∈ C ∧ v ∈ C ∧ IsBounded C ∧
        diam C ≤ ε := by
  intro ε hε
  have := h
  set η : ℝ := min (1 / 8) (ε / 64) with hη
  have hηpos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨δ, hδ, hjoin⟩ := isCompact_mandelbrot.isUniformlyLocallyConnected.exists_isConnected hηpos
  refine ⟨δ / 4, by positivity, fun u hu v hv huv => ?_⟩
  obtain ⟨hu0, huM, hu4, hu2⟩ := frontier_image_psiInv hu
  obtain ⟨hv0, hvM, hv4, hv2⟩ := frontier_image_psiInv hv
  have hhalf : ∀ {w : ℂ}, w ≠ 0 → ‖w⁻¹‖ ≤ 2 → 1 / 2 ≤ ‖w‖ := fun {w} hw h => by
    rw [norm_inv] at h
    have := inv_anti₀ (inv_pos.2 (norm_pos_iff.2 hw)) h
    rw [inv_inv] at this
    linarith
  have hd : dist u⁻¹ v⁻¹ < δ := by
    have := dist_inv_le (by norm_num : (0 : ℝ) < 1 / 2) (hhalf hu0 hu2) (hhalf hv0 hv2)
    have h' : dist u v / (1 / 2) ^ 2 = 4 * dist u v := by ring
    linarith
  obtain ⟨C, hCM, hCc, huC, hvC, hCd⟩ := hjoin _ huM _ hvM hd
  have hC8 : ∀ x ∈ C, 1 / 8 ≤ ‖x‖ := fun x hx => by
    have h1 := (hCd _ huC _ hx).trans (min_le_left _ _)
    have h2 := norm_sub_norm_le u⁻¹ x
    rw [← dist_eq_norm] at h2
    linarith
  have hC0 : ∀ x ∈ C, x ≠ 0 := fun x hx => norm_pos_iff.1 (by linarith [hC8 x hx])
  have hdC : ∀ x ∈ (fun z : ℂ => z⁻¹) '' C, ∀ y ∈ (fun z : ℂ => z⁻¹) '' C, dist x y ≤ ε := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine (dist_inv_le (by norm_num : (0 : ℝ) < 1 / 8) (hC8 x hx) (hC8 y hy)).trans ?_
    have h1 := (hCd _ hx _ hy).trans (min_le_right _ _)
    have h' : dist x y / (1 / 8) ^ 2 = 64 * dist x y := by ring
    linarith
  refine ⟨(fun z : ℂ => z⁻¹) '' C, ?_, ?_, ⟨_, huC, inv_inv u⟩, ⟨_, hvC, inv_inv v⟩,
    isBounded_iff.2 ⟨ε, fun x hx y hy => hdC x hx y hy⟩, diam_le_of_forall_dist_le hε.le hdC⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact notMem_image_psiInv_iff.2 ⟨inv_ne_zero (hC0 x hx), by simpa using hCM hx⟩
  · exact hCc.image _ (continuousOn_inv₀.mono fun x hx => hC0 x hx)

/-! ### The extension of `Ψ` -/

/-- The boundary extension: `Ψ` extends continuously to `{|w| ≥ 1}`. -/
def PsiMExtends : Prop :=
  ∃ Ψ : ℂ → ℂ, ContinuousOn Ψ {w : ℂ | 1 ≤ ‖w‖} ∧ EqOn Ψ psiM {w : ℂ | 1 < ‖w‖}

/-- **MLC gives the continuous extension of `Φ_M⁻¹` to the circle.** -/
theorem psiMExtends_of_locallyConnected (h : LocallyConnectedSpace MandelbrotSet) :
    PsiMExtends := by
  obtain ⟨G, hGc, hG⟩ := MLC.Foundations.Cara.exists_continuousOn_closedBall_of_compl_joined one_pos
    differentiableOn_psiInv injOn_psiInv isBounded_image_psiInv
    (compl_joined_of_locallyConnected h)
  have hmaps : MapsTo (fun w : ℂ => w⁻¹) {w : ℂ | 1 ≤ ‖w‖} (closedBall 0 1) := fun w hw => by
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hw
  have hne : ∀ w : ℂ, 1 ≤ ‖w‖ → w ≠ 0 := fun w hw => norm_pos_iff.1 (one_pos.trans_le hw)
  have hG0 : ∀ w ∈ {w : ℂ | 1 ≤ ‖w‖}, G w⁻¹ ≠ 0 := by
    intro w hw
    have hw' : 1 ≤ ‖w‖ := hw
    rcases hw'.eq_or_lt with h | h
    · -- on the circle `G` takes values in the boundary of the image
      have hfr : w⁻¹ ∈ frontier (ball (0 : ℂ) 1) := by
        rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm, norm_inv, ← h, inv_one]
      have := TauCeti.image_frontier_subset_frontier_image isOpen_ball differentiableOn_psiInv
        injOn_psiInv (by rwa [closure_ball _ one_ne_zero]) hG (mem_image_of_mem G hfr)
      exact (frontier_image_psiInv this).1
    · have hb : w⁻¹ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ h
      rw [hG hb]
      exact psiInv_ne_zero (inv_ne_zero (hne w hw)) hb
  refine ⟨fun w => (G w⁻¹)⁻¹, ?_, fun w hw => ?_⟩
  · exact (hGc.comp (continuousOn_inv₀.mono fun w hw => hne w hw) hmaps).inv₀ hG0
  · have hw1 : 1 < ‖w‖ := hw
    have hb : w⁻¹ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw1
    show (G w⁻¹)⁻¹ = psiM w
    rw [hG hb, psiInv_of_ne (inv_ne_zero (hne w hw1.le)), inv_inv, inv_inv]

lemma mem_closure_exterior {ζ : ℂ} (hζ : ‖ζ‖ = 1) : (𝓝[{w : ℂ | 1 < ‖w‖}] ζ).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h : Tendsto (fun t : ℝ => (t : ℂ) * ζ) (𝓝[>] 1) (𝓝 ζ) := by
    have : Continuous fun t : ℝ => (t : ℂ) * ζ := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have ht' : (1 : ℝ) < t := ht
  show 1 < ‖(t : ℂ) * ζ‖
  rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact ht'

/-- **A continuous extension maps the circle onto `∂M`.** -/
theorem image_sphere_eq_frontier {Ψ : ℂ → ℂ} (hc : ContinuousOn Ψ {w : ℂ | 1 ≤ ‖w‖})
    (he : EqOn Ψ psiM {w : ℂ | 1 < ‖w‖}) : Ψ '' sphere 0 1 = frontier MandelbrotSet := by
  have hsub : {w : ℂ | 1 < ‖w‖} ⊆ {w : ℂ | 1 ≤ ‖w‖} := fun w (hw : 1 < ‖w‖) => hw.le
  refine Subset.antisymm ?_ fun c hcM => ?_
  · rintro _ ⟨ζ, hζ, rfl⟩
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    have := mem_closure_exterior hζ1
    have hlim : Tendsto psiM (𝓝[{w : ℂ | 1 < ‖w‖}] ζ) (𝓝 (Ψ ζ)) :=
      ((hc ζ hζ1.ge).mono hsub).tendsto.congr' (eventually_nhdsWithin_of_forall he)
    have hcl : Ψ ζ ∈ closure MandelbrotSetᶜ :=
      mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun w hw => (psiM_mem hw).1)
    have hM : Ψ ζ ∈ MandelbrotSet := by
      rw [← greenM_eq_zero_iff]
      have h1 := (continuous_greenM.tendsto (Ψ ζ)).comp hlim
      have h2 : Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[{w : ℂ | 1 < ‖w‖}] ζ) (𝓝 0) := by
        have : ContinuousAt (fun w : ℂ => Real.log ‖w‖) ζ :=
          continuous_norm.continuousAt.log (by rw [hζ1]; exact one_ne_zero)
        have h3 := this.tendsto
        rw [hζ1, Real.log_one] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h1 (h2.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_))
      have h3 := norm_phiMExt (psiM_mem hw).1
      rw [(psiM_mem hw).2] at h3
      show Real.log ‖w‖ = greenM (psiM w)
      rw [h3, Real.log_exp]
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hM, hcl⟩
  · rw [frontier_eq_closure_inter_closure, isClosed_mandelbrot.closure_eq] at hcM
    obtain ⟨x, hx, hxc⟩ := mem_closure_iff_seq_limit.1 hcM.2
    have hnorm : Tendsto (fun n => ‖PhiMExt (x n)‖) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto _).comp ((continuous_greenM.tendsto c).comp hxc)
      rw [greenM_eq_zero_iff.2 hcM.1, Real.exp_zero] at h
      exact h.congr fun n => (norm_phiMExt (hx n)).symm
    obtain ⟨B, hB⟩ := hnorm.bddAbove_range
    obtain ⟨ζ, -, φ, hφ, hζ⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq
      (x := fun n => PhiMExt (x n)) fun n => mem_closedBall_zero_iff.2 (hB ⟨n, rfl⟩)
    have hζ1 : ‖ζ‖ = 1 :=
      tendsto_nhds_unique ((continuous_norm.tendsto ζ).comp hζ) (hnorm.comp hφ.tendsto_atTop)
    refine ⟨ζ, mem_sphere_zero_iff_norm.2 hζ1, ?_⟩
    have h1 : Tendsto (fun n => Ψ (PhiMExt (x (φ n)))) atTop (𝓝 (Ψ ζ)) :=
      (hc ζ hζ1.ge).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hζ, Eventually.of_forall fun n => (one_lt_norm_phiMExt (hx _)).le⟩)
    refine tendsto_nhds_unique h1 ((hxc.comp hφ.tendsto_atTop).congr fun n => ?_)
    show x (φ n) = Ψ (PhiMExt (x (φ n)))
    rw [he (one_lt_norm_phiMExt (hx _)), psiM_phiMExt (hx _)]

/-- The boundary of `M` is compact. -/
theorem isCompact_frontier_mandelbrot : IsCompact (frontier MandelbrotSet) :=
  isCompact_mandelbrot.of_isClosed_subset isClosed_frontier isClosed_mandelbrot.frontier_subset

theorem locallyConnected_frontier_of_psiMExtends (h : PsiMExtends) :
    LocallyConnectedSpace (frontier MandelbrotSet) := by
  obtain ⟨Ψ, hc, he⟩ := h
  have := (TauCeti.isJordanCurve_sphere 0 one_pos).locallyConnectedSpace
  rw [← image_sphere_eq_frontier hc he]
  exact TauCeti.locallyConnectedSpace_image_of_isCompact (isCompact_sphere 0 1)
    (hc.mono fun w hw => (mem_sphere_zero_iff_norm.1 hw).ge)

/-- **MLC, the boundary of `M`, and the boundary values of `Φ_M⁻¹`** (Carathéodory,
Douady–Hubbard): `M` is locally connected exactly when `∂M` is, exactly when the inverse of `Φ_M`
extends continuously to the closed exterior of the unit disc. -/
theorem mandelbrot_locallyConnected_tfae :
    List.TFAE [LocallyConnectedSpace MandelbrotSet,
      LocallyConnectedSpace (frontier MandelbrotSet), PsiMExtends] := by
  tfae_have 1 → 3 := psiMExtends_of_locallyConnected
  tfae_have 3 → 2 := locallyConnected_frontier_of_psiMExtends
  tfae_have 2 → 1 := fun h => have := h
    MLC.Foundations.Cara.locallyConnectedSpace_of_frontier isClosed_mandelbrot
      isCompact_frontier_mandelbrot
  tfae_finish

/-- **If MLC holds, the parameter rays land, continuously in the angle and onto `∂M`.** -/
theorem exists_landing_map (h : LocallyConnectedSpace MandelbrotSet) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ θ, L (θ + 1) = L θ) ∧ L '' Icc 0 1 = frontier MandelbrotSet ∧
      ∀ θ, Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 (L θ)) := by
  obtain ⟨Ψ, hc, he⟩ := (mandelbrot_locallyConnected_tfae.out 1 3).1 h
  have hn : ∀ θ, ‖paraRayPt θ 1‖ = 1 := fun θ => norm_paraRayPt θ zero_le_one
  have hcont : Continuous fun θ : ℝ => paraRayPt θ 1 := by unfold paraRayPt; fun_prop
  refine ⟨fun θ => Ψ (paraRayPt θ 1), ?_, fun θ => ?_, ?_, fun θ => ?_⟩
  · exact hc.comp_continuous hcont fun θ => (hn θ).ge
  · show Ψ (paraRayPt (θ + 1) 1) = Ψ (paraRayPt θ 1)
    congr 1
    unfold paraRayPt
    have : ((2 * Real.pi * (θ + 1) : ℝ) : ℂ) * I = ((2 * Real.pi * θ : ℝ) : ℂ) * I + 2 * Real.pi * I := by
      push_cast; ring
    rw [this, Complex.exp_periodic]
  · rw [← image_sphere_eq_frontier hc he, show (fun θ => Ψ (paraRayPt θ 1)) =
      Ψ ∘ fun θ => paraRayPt θ 1 from rfl, image_comp]
    congr 1
    refine Subset.antisymm ?_ fun ζ hζ => ?_
    · rintro _ ⟨θ, -, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (hn θ)
    · have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
      have hpi := Real.pi_pos
      have hform : ∀ t : ℝ, paraRayPt (t / (2 * Real.pi)) 1 = Complex.exp (t * I) := fun t => by
        unfold paraRayPt
        rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]; simp
      have harg : Complex.exp (ζ.arg * I) = ζ := by
        have := Complex.norm_mul_exp_arg_mul_I ζ
        rwa [hζ1, Complex.ofReal_one, one_mul] at this
      have h1 := Complex.neg_pi_lt_arg ζ
      have h2 := Complex.arg_le_pi ζ
      rcases le_or_gt 0 ζ.arg with h0 | h0
      · refine ⟨ζ.arg / (2 * Real.pi), ⟨by positivity, ?_⟩, (hform _).trans harg⟩
        rw [div_le_one (by positivity)]; linarith
      · refine ⟨(ζ.arg + 2 * Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, (hform _).trans ?_⟩
        · exact div_nonneg (by linarith) (by positivity)
        · rw [div_le_one (by positivity)]; linarith
        · have : ((ζ.arg + 2 * Real.pi : ℝ) : ℂ) * I = ζ.arg * I + 2 * Real.pi * I := by
            push_cast; ring
          rw [this, Complex.exp_periodic, harg]
  · have h1 : Tendsto (paraRayPt θ) (𝓝[>] 1) (𝓝[{w : ℂ | 1 ≤ ‖w‖}] (paraRayPt θ 1)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_paraRayPt θ).tendsto 1).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun r hr => (one_lt_norm_paraRayPt hr).le⟩
    exact ((hc _ (hn θ).ge).tendsto.comp h1).congr'
      (eventually_nhdsWithin_of_forall fun r hr => he (one_lt_norm_paraRayPt hr))

end

end MLC.Quadratic

import Mlc.Foundations.FDynInverseBranch
import Mlc.Foundations.FDynSideClopen
import Mlc.Foundations.FDynWakeRays
import Mlc.Foundations.FDynPacmanCut

/-!
# Outside `M`: rays on one side of the critical rays land at a fixed point

Let `c = R_ξ(r) ∉ M`. The dynamical ray `ξ` of `f_c` runs into the critical value `c`, and the rays `ξ/2`, `ξ/2 + 1/2`
meet at the critical point `0`. Let `E_j` be continued rays of angles `θ_j ∈ (ξ/2, ξ/2 + 1/2)` that land at a periodic
cycle `z_j`, `f(z_j) = z_{j+1}`, `z_{j+p} = z_j`, repelling at `z_0`. **Then `z_0` is a fixed point of `f`**
(`fc_eq_self_of_exterior`). For `ξ ∈ (1/7, 2/7)` this applies to the rays `1/7`, `2/7`, `4/7`.

Proof. Let `R` be the part of the ray `ξ` from `c` to infinity. It is connected and unbounded, so `z - c` has a
holomorphic square root on every connected open set off `R` (`exists_sqrt_sub`). The rays `E_j`, their landing points
and the sector `(ξ/2, ξ/2 + 1/2)` above the critical level form a connected set, which `f` maps off `R`; so one branch
`Q` satisfies `Q(f(x)) = x` on all of it. `Q` maps the connected domain `{G < G(c)}` (`isPreconnected_sublevel_green`)
into itself, and `Q^p` fixes `z_0` and `z_1`. The first one attracts for `Q^p`, so its basin is the whole domain and
`z_1 = z_0`.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-! ## The dynamical rays of one parameter -/

lemma continuousOn_dynRay_snd (c : ℂ) :
    ContinuousOn (fun q : ℝ × ℝ => dynRay c q.1 q.2) (univ ×ˢ Ioi (eG c)) :=
  ContinuousOn.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2) (f := fun q : ℝ × ℝ => (c, q))
    continuousOn_dynRay (by fun_prop) (fun _ hq => hq.2)

lemma continuousOn_dynRay_level (c : ℂ) (θ : ℝ) : ContinuousOn (dynRay c θ) (Ioi (eG c)) :=
  ContinuousOn.comp (g := fun q : ℝ × ℝ => dynRay c q.1 q.2) (f := fun s : ℝ => (θ, s))
    (continuousOn_dynRay_snd c) (by fun_prop) (fun _ hs => ⟨mem_univ _, hs⟩)

/-- Two points of dynamical rays above the critical level agree only at one level and one angle modulo `1`. -/
lemma dynRay_eq {θ θ' s s' : ℝ} (hs : eG c < s) (hs' : eG c < s') (h : dynRay c θ s = dynRay c θ' s') :
    s = s' ∧ ∃ k : ℤ, θ = θ' + k :=
  paraRayPt_eq ((eG_pos c).trans hs) ((eG_pos c).trans hs')
    (psiU_injOn (paraRayPt_mem_Omc hs) (paraRayPt_mem_Omc hs') h)

/-- Every point above the critical level is on a dynamical ray. -/
lemma exists_dynRay_eq {z : ℂ} (hz : green_function c 0 < green_function c z) :
    ∃ θ : ℝ, dynRay c θ (Real.exp (green_function c z)) = z := by
  have hgood := goodLog_choice c
  have hzU : z ∈ Uc c := hz
  set u := bottcherU c (LogChoice c) z with hu
  have hun : ‖u‖ = Real.exp (green_function c z) := by
    have h1 := log_norm_bottcherU hgood.1 hzU
    have h2 : Real.exp (green_function c 0) < ‖u‖ := bottcherU_mem_Omc hgood.1 hzU
    rw [← h1, Real.exp_log ((Real.exp_pos _).trans h2)]
  refine ⟨Complex.arg u / (2 * π), ?_⟩
  have h : paraRayPt (Complex.arg u / (2 * π)) (Real.exp (green_function c z)) = u := by
    unfold paraRayPt
    have h2 : (((2 * π * (Complex.arg u / (2 * π)) : ℝ)) : ℂ) = (Complex.arg u : ℂ) := by
      push_cast; field_simp
    rw [h2, ← hun]
    exact Complex.norm_mul_exp_arg_mul_I _
  unfold dynRay
  rw [h]
  exact psiC_bottcherU' hgood hzU

/-- **The domain `{G_c < a}` is connected for `a > G_c(0)`.** -/
theorem isPreconnected_sublevel_green {a : ℝ} (ha : green_function c 0 < a) :
    IsPreconnected {z : ℂ | green_function c z < a} := by
  set D : Set ℂ := {z | green_function c z < a} with hD
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  -- the ring between the critical level and the level `a`
  set A : Set ℂ := (fun q : ℝ × ℝ => dynRay c q.1 q.2) '' (univ ×ˢ Ioo (eG c) (Real.exp a)) with hA
  have hAc : IsPreconnected A :=
    ((convex_univ.prod (convex_Ioo _ _)).isPreconnected).image _
      ((continuousOn_dynRay_snd c).mono (prod_mono subset_rfl fun _ h => h.1))
  have hAmem : ∀ z, green_function c 0 < green_function c z → z ∈ D → z ∈ A := by
    intro z hz hza
    obtain ⟨θ, hθ⟩ := exists_dynRay_eq hz
    exact ⟨(θ, _), ⟨mem_univ _, Real.exp_lt_exp.2 hz, Real.exp_lt_exp.2 hza⟩, hθ⟩
  have hAD : A ⊆ D := by
    rintro _ ⟨⟨θ, s⟩, ⟨-, h1, h2⟩, rfl⟩
    show green_function c (dynRay c θ s) < a
    rw [green_dynRay h1]
    exact (Real.log_lt_iff_lt_exp ((eG_pos c).trans h1)).2 h2
  obtain ⟨s, hs1, hs2⟩ := exists_between (show eG c < Real.exp a from Real.exp_lt_exp.2 ha)
  have hx : dynRay c 0 s ∈ A := ⟨(0, s), ⟨mem_univ _, hs1, hs2⟩, rfl⟩
  refine isPreconnected_of_forall (dynRay c 0 s) fun y hy => ?_
  set V := connectedComponentIn D y with hV
  have hVD : V ⊆ D := connectedComponentIn_subset D y
  have hyV : y ∈ V := mem_connectedComponentIn hy
  have hVo : IsOpen V := hDo.connectedComponentIn
  have hVb : Bornology.IsBounded V := (Metric.isBounded_closedBall (x := (0 : ℂ))
    (r := max (48 * (1 + ‖c‖)) (Real.exp a + 1))).subset fun z hz => by
      rw [mem_closedBall, dist_zero_right]; exact norm_le_of_green_le c (hVD hz).le
  obtain ⟨p, hpcl, hpV⟩ : ∃ p ∈ closure V, p ∉ V := by
    by_contra hno
    push Not at hno
    have := IsClopen.eq_univ ⟨closure_subset_iff_isClosed.1 hno, hVo⟩ ⟨y, hyV⟩
    exact NormedSpace.unbounded_univ ℝ ℂ (this ▸ hVb)
  have hpD : p ∉ D := by
    intro hpD
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hpcl _ hDo.connectedComponentIn (mem_connectedComponentIn hpD)
    refine hpV ?_
    rw [hV, connectedComponentIn_eq hq2, ← connectedComponentIn_eq hq1]
    exact mem_connectedComponentIn hpD
  have hp0 : green_function c 0 < green_function c p := ha.trans_le (not_lt.1 hpD)
  obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hpcl _ (isOpen_Uc c) hp0
  exact ⟨A ∪ V, union_subset hAD hVD, Or.inl hx, Or.inr hyV,
    hAc.union q (hAmem q hq1 (hVD hq2)) hq2 isPreconnected_connectedComponentIn⟩

/-! ## The square root of `z - c` off an unbounded connected set -/

/-- `z - c` has a holomorphic square root on a connected open set that misses an unbounded connected set through `c`. -/
lemma exists_sqrt_sub {R V : Set ℂ} (hR : IsPreconnected R) (hRb : ¬ Bornology.IsBounded R) (hcR : c ∈ R)
    (hVo : IsOpen V) (hVc : IsConnected V) (hVR : ∀ z ∈ V, z ∉ R) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q V ∧ ∀ z ∈ V, q z ^ 2 = z - c := by
  obtain ⟨L, hLd, hL⟩ := MLC.Foundations.Wind.exists_holomorphic_log_of_loops hVo hVc (h := fun z => z - c)
    (by fun_prop) (fun z hz e => hVR z hz (by rwa [sub_eq_zero.1 e])) (fun κ q hκ hl hq => by
      have h1 := MLC.Foundations.Wind.windingNumber_eq_zero_of_not_isBounded κ hl hR hRb
        (fun z hz t e => hVR _ (hκ t) (e ▸ hz)) hcR
      rw [← h1]
      exact MLC.Foundations.Wind.windingNumber_congr (fun t => by rw [hq]; simp))
  refine ⟨fun z => Complex.exp (L z / 2), (hLd.div_const 2).cexp, fun z hz => ?_⟩
  rw [← Complex.exp_nat_mul, ← hL z hz]
  congr 1; push_cast; ring

/-! ## The landing points -/

/-- **The branch of the inverse of `f_c` given by one side of the critical rays.** Let `c = R_ξ(r)`, `r > 1`, and let `E_j` be continued
rays of `f_c` of angles `θ_j ∈ (ξ/2, ξ/2 + 1/2)` that land at `z_j`. On the domain `{G < G(c)}` there is a branch `Q` of the inverse of
`f_c`, which maps this domain into itself, with `Q(f(z_j)) = z_j` for all `j`. -/
theorem exists_branch_of_exterior {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) {θ : ℕ → ℝ} {E : ℕ → ℝ → ℂ}
    {z : ℕ → ℂ} (hθ : ∀ j, ξ / 2 < θ j ∧ θ j < ξ / 2 + 1 / 2) (hEc : ∀ j, ContinuousOn (E j) (Ioi 1))
    (hEl : ∀ j, Tendsto (E j) (𝓝[>] 1) (𝓝 (z j)))
    (hEr : ∀ j, ∀ s : ℝ, Real.exp (green_function c 0) < s → E j s = dynRay c (θ j) s)
    (hEg : ∀ j, ∀ s : ℝ, 1 < s → green_function c (E j s) = Real.log s) :
    0 < green_function c 0 ∧ ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q {x | green_function c x < 2 * green_function c 0} ∧
      MapsTo Q {x | green_function c x < 2 * green_function c 0} {x | green_function c x < 2 * green_function c 0} ∧
      (∀ x, green_function c x < 2 * green_function c 0 → fc c (Q x) = x) ∧ ∀ j, Q (fc c (z j)) = z j := by
  -- the levels
  have hcM : c ∉ MandelbrotSet := hcξ ▸ paraRay_mem hr
  have hcray : dynRay c ξ r = c := by have := dynRay_paraRay (θ := ξ) hr; rwa [hcξ] at this
  have hG2 : green_function c c = 2 * green_function c 0 := by
    have := PuzzleBase.green_fc (c := c) 0
    rwa [show fc c 0 = c by simp [fc_eq]] at this
  have hlogr : Real.log r = 2 * green_function c 0 := by
    have := greenM_paraRay (θ := ξ) hr
    rw [hcξ, greenM_eq_two_mul] at this
    exact this.symm
  have hG0 : 0 < green_function c 0 := by linarith [Real.log_pos hr]
  have he1 : 1 < eG c := Real.one_lt_exp_iff.2 hG0
  have her : eG c < r := (Real.lt_log_iff_exp_lt (by linarith)).1 (by linarith)
  have hzG : ∀ j, green_function c (z j) = 0 := fun j => green_landing_zero (hEl j) (hEg j)
  -- the ray from `c` to infinity
  set R : Set ℂ := dynRay c ξ '' Ici r with hR
  have hRcont : ContinuousOn (dynRay c ξ) (Ici r) :=
    (continuousOn_dynRay_level c ξ).mono fun s hs => her.trans_le hs
  have hRG : ∀ x ∈ R, 2 * green_function c 0 ≤ green_function c x := by
    rintro _ ⟨s, hs, rfl⟩
    rw [green_dynRay (her.trans_le hs), ← hlogr]
    exact Real.log_le_log (by linarith) hs
  have hRc : IsPreconnected R := isPreconnected_Ici.image _ hRcont
  have hcR : c ∈ R := ⟨r, self_mem_Ici, hcray⟩
  have hRb : ¬ Bornology.IsBounded R := by
    intro hb
    obtain ⟨B, hB⟩ := hb.isCompact_closure.bddAbove_image (continuous_green_function c).continuousOn
    set s := max r (Real.exp (B + 1)) with hs
    have h1 : green_function c (dynRay c ξ s) ≤ B :=
      hB ⟨_, subset_closure ⟨s, mem_Ici.2 (le_max_left _ _), rfl⟩, rfl⟩
    rw [green_dynRay (her.trans_le (le_max_left _ _))] at h1
    have h2 : B + 1 ≤ Real.log s :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))).2 (le_max_right _ _)
    linarith
  have hRcl : IsClosed R := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    set B := green_function c x + 1 with hB
    have hK : IsCompact (dynRay c ξ '' Icc r (Real.exp B)) :=
      isCompact_Icc.image_of_continuousOn (hRcont.mono Icc_subset_Ici_self)
    have hO : IsOpen {y : ℂ | green_function c y < B} := isOpen_lt (continuous_green_function c) continuous_const
    have h1 : x ∈ closure ({y : ℂ | green_function c y < B} ∩ R) :=
      hO.inter_closure ⟨by show green_function c x < B; linarith, hx⟩
    refine image_mono Icc_subset_Ici_self (closure_minimal ?_ hK.isClosed h1)
    rintro _ ⟨hy, s, hs, rfl⟩
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    have hy' : green_function c (dynRay c ξ s) < B := hy
    rw [green_dynRay (her.trans_le hs)] at hy'
    exact ((Real.log_lt_iff_lt_exp ((eG_pos c).trans (her.trans_le hs))).1 hy').le
  -- a ray of an angle of `(ξ/2, ξ/2 + 1/2)` is mapped off `R`
  have hang : ∀ φ t : ℝ, ξ / 2 < φ → φ < ξ / 2 + 1 / 2 → eG c < t → dynRay c (2 * φ) t ∉ R := by
    rintro φ t h1 h2 ht ⟨s, hs, e⟩
    obtain ⟨-, k, hk⟩ := dynRay_eq (her.trans_le hs) ht e
    have h3 : (-1 : ℝ) < k := by linarith
    have h4 : (k : ℝ) < 0 := by linarith
    have h3' : (-1 : ℤ) < k := by exact_mod_cast h3
    have h4' : k < 0 := by exact_mod_cast h4
    omega
  have hsq : ∀ s : ℝ, eG c ≤ s → eG c < s ^ 2 := fun s hs => by nlinarith
  -- the connected set of the rays and the sector
  set A : Set ℂ := (fun q : ℝ × ℝ => dynRay c q.1 q.2) '' (Ioo (ξ / 2) (ξ / 2 + 1 / 2) ×ˢ Ioi (eG c)) with hA
  have hAc : IsPreconnected A := (((convex_Ioo _ _).prod (convex_Ioi _)).isPreconnected).image _
    ((continuousOn_dynRay_snd c).mono (prod_mono (subset_univ _) subset_rfl))
  set F : ℕ → Set ℂ := fun j => closeAt (E j) (z j) '' Ici 1 with hF
  have hFc : ∀ j, IsPreconnected (F j) := fun j =>
    isPreconnected_Ici.image _ (continuousOn_closeAt (hEc j) (hEl j))
  have hzF : ∀ j, z j ∈ F j := fun j => ⟨1, self_mem_Ici, by simp [closeAt]⟩
  have hS1 : eG c < eG c + 1 := by linarith
  have hmeet : ∀ j, dynRay c (θ j) (eG c + 1) ∈ A ∧ dynRay c (θ j) (eG c + 1) ∈ F j := fun j =>
    ⟨⟨(θ j, eG c + 1), ⟨hθ j, hS1⟩, rfl⟩, ⟨eG c + 1, by show (1 : ℝ) ≤ _; linarith, by
      rw [closeAt_of_ne (by linarith), hEr j _ hS1]⟩⟩
  set T : Set ℂ := A ∪ ⋃ j, F j with hT
  have hFT : ∀ j, F j ⊆ T := fun j => (subset_iUnion F j).trans subset_union_right
  have hTc : IsPreconnected T := by
    refine isPreconnected_of_forall (dynRay c (θ 0) (eG c + 1)) fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨A, subset_union_left, (hmeet 0).1, hy, hAc⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact ⟨A ∪ F j, union_subset subset_union_left (hFT j), Or.inl (hmeet 0).1, Or.inr hj,
        hAc.union _ (hmeet j).1 (hmeet j).2 (hFc j)⟩
  have hTR : ∀ x ∈ T, fc c x ∉ R := by
    rintro x (⟨⟨φ, s⟩, ⟨hφ, hs⟩, rfl⟩ | hx)
    · show fc c (dynRay c φ s) ∉ R
      rw [fc_dynRay hs]
      exact hang φ _ hφ.1 hφ.2 (hsq s (le_of_lt hs))
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hx
    rcases (show (1 : ℝ) ≤ s from hs).eq_or_lt with h1 | h1
    · intro hmem
      have := hRG _ hmem
      rw [← h1, PuzzleBase.green_fc, show closeAt (E j) (z j) 1 = z j by simp [closeAt], hzG] at this
      linarith
    rw [closeAt_of_ne h1.ne']
    rcases lt_or_ge s (eG c) with h2 | h2
    · intro hmem
      have := hRG _ hmem
      rw [PuzzleBase.green_fc, hEg j s h1] at this
      have h3 : Real.log s < green_function c 0 := (Real.log_lt_iff_lt_exp (by linarith)).2 h2
      linarith
    · -- by continuity the image is on the ray `2θ_j` at the critical level too
      have e : fc c (E j s) = dynRay c (2 * θ j) (s ^ 2) := by
        rcases h2.eq_or_lt with h3 | h3
        · subst h3
          have t1 : Tendsto (fun u => fc c (E j u)) (𝓝[>] (eG c)) (𝓝 (fc c (E j (eG c)))) :=
            ((continuous_fc c).tendsto _).comp
              (((hEc j).continuousAt (Ioi_mem_nhds h1)).tendsto.mono_left nhdsWithin_le_nhds)
          have t2 : Tendsto (fun u : ℝ => dynRay c (2 * θ j) (u ^ 2)) (𝓝[>] (eG c))
              (𝓝 (dynRay c (2 * θ j) (eG c ^ 2))) := by
            have h4 : ContinuousAt (dynRay c (2 * θ j)) (eG c ^ 2) :=
              (continuousOn_dynRay_level c _).continuousAt (Ioi_mem_nhds (hsq _ le_rfl))
            have h5 : Tendsto (fun u : ℝ => u ^ 2) (𝓝[>] (eG c)) (𝓝 (eG c ^ 2)) :=
              ((continuous_pow 2).tendsto _).mono_left nhdsWithin_le_nhds
            exact h4.tendsto.comp h5
          refine tendsto_nhds_unique t1 (t2.congr' ?_)
          filter_upwards [self_mem_nhdsWithin] with u hu
          rw [hEr j u hu, fc_dynRay hu]
        · rw [hEr j s h3, fc_dynRay h3]
      rw [e]
      exact hang (θ j) _ (hθ j).1 (hθ j).2 (hsq s h2)
  -- the domain `{G < G(c)}`
  set D : Set ℂ := {x | green_function c x < 2 * green_function c 0} with hD
  have hDc : IsPreconnected D := isPreconnected_sublevel_green (by linarith)
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  have hDR : D ⊆ Rᶜ := fun x hx hxR => absurd (hRG x hxR) (not_le.2 hx)
  set V := connectedComponentIn Rᶜ (fc c (z 0)) with hV
  have hfz : fc c (z 0) ∈ D := by
    show green_function c (fc c (z 0)) < 2 * green_function c 0
    rw [PuzzleBase.green_fc, hzG]; linarith
  have hz1 : fc c (z 0) ∈ Rᶜ := hDR hfz
  have hDV : D ⊆ V := hDc.subset_connectedComponentIn hfz hDR
  have hTV : ∀ x ∈ T, fc c x ∈ V := fun x hx =>
    (hTc.image _ (continuous_fc c).continuousOn).subset_connectedComponentIn
      ⟨z 0, hFT 0 (hzF 0), rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hTR y hy) (mem_image_of_mem _ hx)
  have hVo : IsOpen V := hRcl.isOpen_compl.connectedComponentIn
  obtain ⟨q, hqd, hq⟩ := exists_sqrt_sub hRc hRb hcR hVo (isConnected_connectedComponentIn_iff.2 hz1)
    (fun x hx => connectedComponentIn_subset _ _ hx)
  -- the branch that inverts `f` on `T`
  obtain ⟨Q, hQd, hQ, hQT⟩ : ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q V ∧ (∀ x ∈ V, Q x ^ 2 = x - c) ∧
      ∀ x ∈ T, Q (fc c x) = x := by
    have hcomp : ContinuousOn (fun x => q (fc c x)) T :=
      hqd.continuousOn.comp (continuous_fc c).continuousOn hTV
    have hne : ∀ {x}, x ∈ T → q (fc c x) ≠ 0 := fun {x} hx e => by
      have h1 := hq _ (hTV x hx)
      rw [e] at h1
      have h2 : fc c x = c := by linear_combination -h1
      exact hTR x hx (by rw [h2]; exact hcR)
    rcases hTc.eq_or_eq_neg_of_sq_eq continuousOn_id hcomp (fun x hx => by
      show x ^ 2 = q (fc c x) ^ 2
      rw [hq _ (hTV x hx), fc_eq]; ring) hne with h | h
    · exact ⟨q, hqd, hq, fun x hx => (h hx).symm⟩
    · exact ⟨fun x => -q x, hqd.neg, fun x hx => by rw [neg_sq]; exact hq x hx, fun x hx => (h hx).symm⟩
  have hfQ : ∀ x ∈ V, fc c (Q x) = x := fun x hx => by rw [fc_eq, hQ x hx]; ring
  have hQD : MapsTo Q D D := by
    intro x hx
    have h1 := PuzzleBase.green_fc (c := c) (Q x)
    rw [hfQ x (hDV hx)] at h1
    have hx' : green_function c x < 2 * green_function c 0 := hx
    show green_function c (Q x) < 2 * green_function c 0
    linarith
  exact ⟨hG0, Q, hQd.mono hDV, hQD, fun x hx => hfQ x (hDV hx), fun j => hQT _ (hFT j (hzF j))⟩

/-- **Outside `M`, periodic rays on one side of the critical rays land at a fixed point.** Let `c = R_ξ(r)`, `r > 1`, and
let `E_j` be continued rays of `f_c` of angles `θ_j ∈ (ξ/2, ξ/2 + 1/2)` that land at the points `z_j` of a cycle,
`f(z_j) = z_{j+1}`, `z_p = z_0`, `z_{p+1} = z_1`, with `|(f^p)'(z_0)| > 1`. Then `f(z_0) = z_0`. -/
theorem fc_eq_self_of_exterior {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) {θ : ℕ → ℝ} {E : ℕ → ℝ → ℂ}
    {z : ℕ → ℂ} (hθ : ∀ j, ξ / 2 < θ j ∧ θ j < ξ / 2 + 1 / 2) (hEc : ∀ j, ContinuousOn (E j) (Ioi 1))
    (hEl : ∀ j, Tendsto (E j) (𝓝[>] 1) (𝓝 (z j)))
    (hEr : ∀ j, ∀ s : ℝ, Real.exp (green_function c 0) < s → E j s = dynRay c (θ j) s)
    (hEg : ∀ j, ∀ s : ℝ, 1 < s → green_function c (E j s) = Real.log s) (hz : ∀ j, fc c (z j) = z (j + 1))
    {p : ℕ} (hp0 : z p = z 0) (hp1 : z (p + 1) = z 1) (hrep : 1 < ‖deriv ((fc c)^[p]) (z 0)‖) :
    fc c (z 0) = z 0 := by
  obtain ⟨hG0, Q, hQd, hQD, hfQ, hQT⟩ := exists_branch_of_exterior hr hcξ hθ hEc hEl hEr hEg
  set D : Set ℂ := {x | green_function c x < 2 * green_function c 0} with hD
  have hDc : IsPreconnected D := isPreconnected_sublevel_green (by linarith)
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  have hzD : ∀ j, z j ∈ D := fun j => by
    show green_function c (z j) < 2 * green_function c 0
    rw [green_landing_zero (hEl j) (hEg j)]; linarith
  have hQz : ∀ j, Q (z (j + 1)) = z j := fun j => by rw [← hz]; exact hQT j
  -- the iterate `Q^p`
  have hQk : ∀ k, DifferentiableOn ℂ Q^[k] D := by
    intro k
    induction k with
    | zero => exact differentiableOn_id
    | succ k ih => rw [Function.iterate_succ']; exact hQd.comp ih (hQD.iterate k)
  have hQkz : ∀ k j, Q^[k] (z (j + k)) = z j := by
    intro k
    induction k with
    | zero => intro j; rfl
    | succ k ih => intro j; rw [Function.iterate_succ_apply, ← add_assoc, hQz, ih]
  have hfQk : ∀ k, ∀ x ∈ D, (fc c)^[k] (Q^[k] x) = x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hfQ _ (hQD.iterate k hx), ih x hx]
  have h0 : Q^[p] (z 0) = z 0 := by have := hQkz p 0; rwa [zero_add, hp0] at this
  have h1 : Q^[p] (z 1) = z 1 := by have := hQkz p 1; rwa [add_comm, hp1] at this
  have hd : HasDerivAt Q^[p] (deriv Q^[p] (z 0)) (z 0) :=
    ((hQk p).differentiableAt (hDo.mem_nhds (hzD 0))).hasDerivAt
  have hfd : HasDerivAt ((fc c)^[p]) (deriv ((fc c)^[p]) (z 0)) (Q^[p] (z 0)) := by
    rw [h0]
    have hf : Differentiable ℂ (fc c) := by unfold fc; fun_prop
    exact (hf.iterate p (z 0)).hasDerivAt
  have hmul : deriv ((fc c)^[p]) (z 0) * deriv Q^[p] (z 0) = 1 := by
    refine (hfd.comp (z 0) hd).unique ((hasDerivAt_id (z 0)).congr_of_eventuallyEq ?_)
    filter_upwards [hDo.mem_nhds (hzD 0)] with x hx using hfQk p x hx
  have hlt : ‖deriv Q^[p] (z 0)‖ < 1 := by
    have := congrArg norm hmul
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (deriv Q^[p] (z 0))]
  have hbas := tendsto_iterate_of_attracting hDo hDc (hQk p) (hQD.iterate p) (fun w hw => by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hDo w hw
    exact ⟨ρ, hρ, _, hsub, fun k v hv => norm_le_of_green_le c (((hQD.iterate p).iterate k (hsub hv)).le)⟩)
    (hzD 0) h0 hd hlt (z 1) (hzD 1)
  rw [hz 0]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun k => ?_) hbas
  exact (Function.iterate_fixed h1 k).symm

end

end MLC.Quadratic

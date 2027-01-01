import MlcUnconditional.NearDilatation
import MlcUnconditional.HeightBound

/-! Section 13. The small straightened discs on both sides of a near marking. -/

open Set Filter Topology Complex NoWanderingDomains

namespace MLC.Qc
open MLC.Quadratic MLC.Research

variable {y₀ y η η₁ : ℂ} {p : ℕ} {F : LevelFrame y₀ p} {G : LevelFrame y p}
  {χ χi χ₁ χ₁i Θ Φ : ℂ → ℂ} {t a b s e c : ℝ} {V₁ : Set ℂ}

lemma pt_regular (hη : η ∈ MandelbrotSet) {v : ℂ} (hv : 0 < v.im) :
    AnalyticAt ℂ (pt η) v ∧ deriv (pt η) v ≠ 0 := by
  have he : AnalyticAt ℂ ex v := by unfold ex; fun_prop
  have de : deriv ex v ≠ 0 := by
    have d := ((hasDerivAt_id' v).const_mul (-I)).cexp
    rw [show deriv ex v = _ from d.deriv]
    simp [Complex.exp_ne_zero]
  have hw : ex v ∈ Omc η := by rw [Omc_eq_of_mem hη]; change 1 < ‖ex v‖; rw [norm_ex]; exact Real.one_lt_exp_iff.mpr hv
  have h := (differentiableOn_psiU η).analyticAt ((isOpen_Omc η).mem_nhds hw)
  have dn := MLC.Foundations.Riem.deriv_ne_zero_of_injOn (isOpen_Omc η)
    (differentiableOn_psiU η) psiU_injOn hw
  change AnalyticAt ℂ (psiU η ∘ ex) v ∧ deriv (psiU η ∘ ex) v ≠ 0
  rw [deriv_comp _ h.differentiableAt he.differentiableAt]
  exact ⟨h.comp he, mul_ne_zero dn de⟩

/-- If the image of the line at height r is above h, the entire strip below h
is in the image of the strip below r. -/
lemma PlaneCover.below (P : PlaneCover Φ) {r h : ℝ} (hr : 0 < r)
    (bound : ∀ v : ℂ, v.im = r → h ≤ (Φ v).im) {u : ℂ} (hu : 0 < u.im) (hl : u.im < h) :
    ∃ v : ℂ, 0 < v.im ∧ v.im < r ∧ Φ v = u := by
  obtain ⟨g,hg,_,eg⟩ := P.exists_inv
  refine ⟨g u,hg.pos hu,?_,eg u⟩
  by_contra! hle
  let f : ℝ → ℝ := fun t => (g (t * u)).im
  have cg := hg.homeo.continuous
  have cf : Continuous f := by unfold f; fun_prop
  have e0 : f 0 = 0 := by simp [f,hg.low 0 (by simp)]
  have e1 : f 1 = (g u).im := by simp [f]
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc zero_le_one cf.continuousOn
    (show r ∈ Icc (f 0) (f 1) by rw [e0,e1]; exact ⟨hr.le,hle⟩)
  have bh := bound (g (t * u)) et
  rw [eg, Complex.im_ofReal_mul] at bh
  nlinarith [ht.2]

namespace NearDisc

variable (H : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c)
include H
local notation "ψ" => nearψ η η₁ χ χ₁i Θ Φ c

lemma on_strip {v : ℂ} (hv : 0 < v.im) (hl : v.im < c) :
    χi (pt η v) ∈ lowD F η χ a ∧ χ (χi (pt η v)) = pt η v ∧
    ψ (χi (pt η v)) ∈ G.D 0 ∧ χ₁ (ψ (χi (pt η v))) = pt η₁ (Φ v) := by
  have h : green_function η (pt η v) < a := by rw [green_pt H.X.mem hv]; exact hl.trans H.hca
  have hm : pt η v ∈ {w | green_function η w < t} := h.trans H.hat
  have hi := H.X.imaps hm
  have eq := H.X.right _ hm
  exact ⟨⟨hi,by rw [eq]; exact h⟩,eq,(H.low hi hv eq.symm hl.le).2⟩

lemma lift_qc {k : ℝ} (k0 : 0 ≤ k) (k1 : k < 1)
    (q : ∀ z ∈ F.D 0, QcAt k χ z) (q₁ : ∀ z ∈ G.D 0, QcAt k χ₁ z)
    {v : ℂ} (hv : 0 < v.im) (hl : v.im < c) :
    QcAt (transBound (compBound (compBound k (transBound (1/3))) k)) Φ v := by
  obtain ⟨h1,h2,h3,h4⟩ := H.on_strip hv hl
  have h5 : χ (χi (pt η v)) ∉ K η := by rw [h2]; exact pt_notMem H.X.mem hv
  have qi := H.X.qcAt_inv q (w := pt η v) (by rw [green_pt H.X.mem hv]; exact hl.trans (H.hca.trans H.hat))
  have qψ := H.disc_qc h1 h5
  obtain ⟨u0,u1⟩ := transBound_mem (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  obtain ⟨r0,r1⟩ := compBound_mem k0 k1 u0 u1
  obtain ⟨s0,s1⟩ := compBound_mem r0 r1 k0 k1
  have w := QcAt.comp (T := ψ ∘ χi) (z := pt η v) r0 r1 k0 k1 (q₁ _ h3) (QcAt.comp k0 k1 u0 u1 qψ qi)
  obtain ⟨ha,da⟩ := pt_regular H.X.mem hv
  obtain ⟨hb,db⟩ := pt_regular H.X₁.mem (H.P.pos hv)
  let L := hb.hasStrictDerivAt.localInverse _ _ _ db
  have inv : ∀ᶠ u in 𝓝 (Φ v), L (pt η₁ u) = u :=
    (hb.hasStrictDerivAt.hasStrictFDerivAt_equiv db).eventually_left_inverse
  have qL : QcAt 0 L ((χ₁ ∘ (ψ ∘ χi)) (pt η v)) := by
    simp only [Function.comp_apply,h4]
    exact qcAt_of_holo (hb.analyticAt_localInverse db)
      (by rw [(hb.hasStrictDerivAt.to_localInverse db).hasDerivAt.deriv]; exact inv_ne_zero db)
  have pre := QcAt.comp (T := pt η) (z := v) le_rfl one_pos s0 s1 w (qcAt_of_holo ha da)
  refine (QcAt.comp (T := (χ₁ ∘ (ψ ∘ χi)) ∘ pt η) (z := v) (Real.sqrt_nonneg _) (compBound_lt le_rfl one_pos s0 s1)
    le_rfl one_pos qL pre).congr ?_
  filter_upwards [continuous_im.continuousAt.eventually (Ioo_mem_nhds hv hl),
    H.P.homeo.continuous.continuousAt.eventually inv] with u hu he
  simp only [Function.comp_apply,(H.on_strip hu.1 hu.2).2.2.2,he]

end NearDisc

/-- The two inclusions for the punctured straightened discs. The factor only
depends on the common local dilatation bound of the two straightening maps. -/
theorem exists_near_sizes {k : ℝ} (k0 : 0 ≤ k) (k1 : k < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {y₀ y η η₁ : ℂ} {p : ℕ} {F : LevelFrame y₀ p} {G : LevelFrame y p}
      {χ χi χ₁ χ₁i Θ Φ : ℂ → ℂ} {t a b s e c : ℝ} {V₁ : Set ℂ}
      (H : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c),
      (∃ Q, IsQCGeometric Φ Q) → (∀ z ∈ F.D 0, QcAt k χ z) →
      (∀ z ∈ G.D 0, QcAt k χ₁ z) → ∀ r : ℝ, 0 < r → 3 * r ≤ c →
      let D := {z ∈ lowD F η χ r | χ z ∉ K η}
      {u ∈ lowD G η₁ χ₁ (r / C) | χ₁ u ∉ K η₁} ⊆ H.R '' D ∧
      H.R '' D ⊆ {u ∈ lowD G η₁ χ₁ (C * r) | χ₁ u ∉ K η₁} := by
  obtain ⟨u0,u1⟩ := transBound_mem (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  obtain ⟨r0,r1⟩ := compBound_mem k0 k1 u0 u1
  obtain ⟨s0,s1⟩ := compBound_mem r0 r1 k0 k1
  obtain ⟨t0,t1⟩ := transBound_mem s0 s1
  obtain ⟨C,hC,Hc⟩ := exists_strip_height t0 t1
  refine ⟨C,hC,?_⟩
  intro y₀ y η η₁ p F G χ χi χ₁ χ₁i Θ Φ t a b s e c V₁ H hΦ q q₁ r hr hrc D
  obtain ⟨Q,hQ⟩ := hΦ
  have cmp := Hc Φ Q c hQ H.P.low (fun v hv hl => ⟨H.P.pos hv,H.lift_qc k0 k1 q q₁ hv hl⟩)
  have formula : ∀ v : ℂ, 0 < v.im → v.im < r →
      χi (pt η v) ∈ D ∧ H.R (χi (pt η v)) ∈ G.D 0 ∧
      χ₁ (H.R (χi (pt η v))) = pt η₁ (Φ v) := by
    intro v hv hl
    obtain ⟨d,eq,hg,eg⟩ := H.on_strip hv (by linarith)
    have hR : H.R (χi (pt η v)) = nearψ η η₁ χ χ₁i Θ Φ c (χi (pt η v)) := by
      rw [H.R_on F.pos (by rw [H.D0]; exact d)]
      exact G.g_zero hg
    rw [hR]
    exact ⟨⟨⟨d.1,by rw [eq,green_pt H.X.mem hv]; exact hl⟩,by rw [eq]; exact pt_notMem H.X.mem hv⟩,hg,eg⟩
  constructor
  · intro u hu
    obtain ⟨w,hw,ew⟩ := exists_pt H.X₁.mem hu.2
    have hl : w.im < r / C := by rw [← green_pt H.X₁.mem hw,ew]; exact hu.1.2
    obtain ⟨v,hv,lv,ev⟩ := H.P.below hr (fun v ev => by
      rw [← ev]; exact (cmp v (ev.symm ▸ hr) (by rw [ev]; exact hrc)).1) hw hl
    obtain ⟨d,g,eq⟩ := formula v hv lv
    refine ⟨_,d,?_⟩
    rw [← H.X₁.left _ g,eq,ev,ew,H.X₁.left u hu.1.1]
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,hv,_,ev,ez⟩ := H.coord hz.1.1 hz.2
    have hl : v.im < r := by rw [← ev]; exact hz.1.2
    obtain ⟨_,hg,eg⟩ := formula v hv hl
    rw [ez]
    refine ⟨⟨hg,?_⟩,?_⟩
    · rw [eg,green_pt H.X₁.mem (H.P.pos hv)]
      exact (cmp v hv (by linarith)).2.trans_lt (mul_lt_mul_of_pos_left hl hC)
    · rw [eg]; exact pt_notMem H.X₁.mem (H.P.pos hv)

end MLC.Qc

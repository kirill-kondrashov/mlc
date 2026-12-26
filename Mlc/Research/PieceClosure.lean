import Mlc.Research.CornerPieces

/-!
# The closures of puzzle pieces

Consider the puzzle of finitely many rays of `f_c`, `c ∈ M`, at least two at every landing point.

* `RaySystem.exists_joined_near`: near each point `g` of the closed domain of depth `0`, two points of one piece can be joined near `g`. So a piece does not come
  to `g` from two sides. At a landing point this is Janiszewski's theorem for the star of `g` and the complement of a small neighbourhood of `g`. At the other
  points the two sides of a ray are in different pieces, because a second ray lands together with it.
* **`RaySystem.eventually_mem_closure_piece`**: let `f^p` map the piece `P_{n+p}(0)` onto `P_n(0)`. Then near a point of the closure of `P_{n+p}(0)` every point
  that `f^p` maps into the closure of `P_n(0)` is in the closure of `P_{n+p}(0)`.
* **`RaySystem.isPreconnected_compl_closure_piece`**: the complement of the closure of a piece is connected.

Sections 4.2 and 4.3 of `docs/plans/finite_renormalization.md`. The proof has no independent reader.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c : ℂ} {A : I → ℂ} {E : I → ℝ → ℂ} {ρ : ℝ}

/-! ## Boxes of rays -/

lemma eG_lt_of_one_lt (hc : c ∈ MandelbrotSet) {s : ℝ} (hs : 1 < s) : eG c < s := by rw [show eG c = 1 from exp_green_zero_of_mem hc]; exact hs

/-- **The points near a point of a ray are on the rays of nearby angles.** -/
lemma eventually_dynRay_box (hc : c ∈ MandelbrotSet) {φ₀ s₀ η : ℝ} (hs₀ : 1 < s₀) (hη : 0 < η) :
    ∀ᶠ z in 𝓝 (dynRay c φ₀ s₀), ∃ φ, |φ - φ₀| < η ∧ |Real.exp (green_function c z) - s₀| < η ∧ 1 < Real.exp (green_function c z) ∧
      z = dynRay c φ (Real.exp (green_function c z)) := by
  have hG : eG c = 1 := exp_green_zero_of_mem hc
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  have hgs : green_function c (dynRay c φ₀ s₀) = Real.log s₀ := green_dynRay (eG_lt_of_one_lt hc (by assumption))
  set δ := (s₀ - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- the far angles
  set X : Set (ℝ × ℝ) := (Icc (φ₀ - 1 / 2) (φ₀ + 1 / 2) \ Ioo (φ₀ - η) (φ₀ + η)) ×ˢ Icc (s₀ - δ) (s₀ + δ) with hX
  have hXc : IsCompact X := (isCompact_Icc.diff isOpen_Ioo).prod isCompact_Icc
  have hXi : IsCompact ((fun q : ℝ × ℝ => dynRay c q.1 q.2) '' X) :=
    hXc.image_of_continuousOn ((continuousOn_dynRay_snd c).mono fun q hq => ⟨mem_univ _, by
      show eG c < q.2; rw [hG]; have := hq.2.1; rw [hδ] at this; linarith⟩)
  have hnot : dynRay c φ₀ s₀ ∉ (fun q : ℝ × ℝ => dynRay c q.1 q.2) '' X := by
    rintro ⟨⟨φ, s⟩, ⟨⟨h1, h2⟩, h3⟩, e⟩
    have hs : eG c < s := by rw [hG]; have := h3.1; simp only at this; rw [hδ] at this; linarith
    obtain ⟨-, k, hk⟩ := dynRay_eq hs (eG_lt_of_one_lt hc (by assumption)) e
    have e1 : ((-1 : ℤ) : ℝ) < k := by push_cast; have := h1.1; simp only at this; linarith
    have e2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; have := h1.2; simp only at this; linarith
    have e1 := Int.cast_lt.1 e1
    have e2 := Int.cast_lt.1 e2
    obtain rfl : k = 0 := by omega
    have hk : φ = φ₀ + ((0 : ℤ) : ℝ) := hk
    exact h2 (show φ ∈ Ioo (φ₀ - η) (φ₀ + η) by rw [hk]; constructor <;> push_cast <;> linarith)
  have hexp : Tendsto (fun z => Real.exp (green_function c z)) (𝓝 (dynRay c φ₀ s₀)) (𝓝 s₀) := by
    have := (Real.continuous_exp.comp (continuous_green_function c)).tendsto (dynRay c φ₀ s₀)
    rw [Function.comp_apply, hgs, Real.exp_log (by linarith : 0 < s₀)] at this
    exact this
  filter_upwards [hXi.isClosed.isOpen_compl.mem_nhds hnot, hexp.eventually (ball_mem_nhds s₀ hη), hexp.eventually (ball_mem_nhds s₀ hδ0)] with z h1 h2 h3
  rw [Real.dist_eq] at h2 h3
  have h4 := abs_lt.1 h3
  have hz1 : 1 < Real.exp (green_function c z) := by rw [hδ] at h4; linarith
  obtain ⟨φ, hφ⟩ := exists_dynRay_eq (c := c) (z := z) (by rw [hG0]; exact Real.one_lt_exp_iff.1 hz1)
  -- the angle modulo one
  obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, φ₀ - 1 / 2 ≤ φ + k ∧ φ + k ≤ φ₀ + 1 / 2 := by
    refine ⟨-⌊φ - φ₀ + 1 / 2⌋, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (φ - φ₀ + 1 / 2), Int.floor_le (φ - φ₀ + 1 / 2)]
  have e : z = dynRay c (φ + k) (Real.exp (green_function c z)) := by rw [dynRay_add_int c _ _ (Real.exp_pos _), hφ]
  refine ⟨φ + k, ?_, h2, hz1, e⟩
  by_contra hno
  refine h1 ⟨(φ + k, Real.exp (green_function c z)), ⟨⟨⟨k1, k2⟩, fun h => hno ?_⟩, by linarith, by linarith⟩, e.symm⟩
  rw [abs_lt]; exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A set of angles that is finite in bounded intervals has at most the angle `φ₀` near `φ₀`. -/
lemma exists_gap_of_finite {Θ : ℝ → Prop} (hfin : ∀ x z, {φ | Θ φ ∧ x ≤ φ ∧ φ ≤ z}.Finite) (φ₀ : ℝ) :
    ∃ η > 0, ∀ φ, |φ - φ₀| < η → Θ φ → φ = φ₀ := by
  have h1 : ({φ | Θ φ ∧ φ₀ - 1 ≤ φ ∧ φ ≤ φ₀ + 1} \ {φ₀}).Finite := (hfin _ _).sdiff
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl φ₀ (fun h => h.2 rfl)
  refine ⟨min ε (1 / 2), by positivity, fun φ hφ hΘ => ?_⟩
  by_contra hne
  have h2 := hφ.trans_le (min_le_left _ _)
  have h3 := abs_lt.1 (hφ.trans_le (min_le_right _ _))
  exact hball (by rwa [mem_ball, Real.dist_eq]) ⟨⟨hΘ, by linarith, by linarith⟩, hne⟩

/-- A box of rays without angles of the graph is connected. -/
lemma isPreconnected_box (hc : c ∈ MandelbrotSet) {φ φ' s s' : ℝ} (hs : 1 < s) (hs' : 1 < s') :
    IsPreconnected ((fun q : ℝ × ℝ => dynRay c q.1 q.2) '' (uIcc φ φ' ×ˢ uIcc s s')) :=
  (isPreconnected_uIcc.prod isPreconnected_uIcc).image _ ((continuousOn_dynRay_snd c).mono fun q hq => ⟨mem_univ _, by
    exact eG_lt_of_one_lt hc ((lt_min hs hs').trans_le hq.2.1)⟩)

/-- A map that is continuous at a point maps a box to a given neighbourhood. -/
lemma exists_box_of_tendsto {F : ℝ × ℝ → ℂ} {φ₀ s₀ : ℝ} {w : ℂ} (hT : Tendsto F (𝓝 (φ₀, s₀)) (𝓝 w)) {B' : Set ℂ} (hB' : B' ∈ 𝓝 w) :
    ∃ η > 0, ∀ φ s, |φ - φ₀| < η → |s - s₀| < η → F (φ, s) ∈ B' := by
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (hT.eventually hB')
  refine ⟨η, hη, fun φ s h1 h2 => h ?_⟩
  rw [Prod.dist_eq]; exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])

lemma tendsto_dynRay_snd {φ₀ s₀ : ℝ} (h1 : eG c < s₀) : Tendsto (fun q : ℝ × ℝ => dynRay c q.1 q.2) (𝓝 (φ₀, s₀)) (𝓝 (dynRay c φ₀ s₀)) := by
  have h2 : ContinuousAt (fun q : ℝ × ℝ => dynRay c q.1 q.2) (φ₀, s₀) :=
    (continuousOn_dynRay_snd c).continuousAt (prod_mem_nhds univ_mem (Ioi_mem_nhds h1))
  exact h2.tendsto

/-- Near a point of a ray, a box of rays is in a given neighbourhood. -/
lemma exists_box_subset (hc : c ∈ MandelbrotSet) {φ₀ s₀ : ℝ} (hs₀ : 1 < s₀) {B' : Set ℂ} (hB' : B' ∈ 𝓝 (dynRay c φ₀ s₀)) :
    ∃ η > 0, ∀ φ s, |φ - φ₀| < η → |s - s₀| < η → dynRay c φ s ∈ B' :=
  exists_box_of_tendsto (tendsto_dynRay_snd (eG_lt_of_one_lt hc hs₀)) hB'

lemma abs_sub_lt_of_mem_uIcc {a b x r y : ℝ} (hx : x ∈ uIcc a b) (h1 : |a - y| < r) (h2 : |b - y| < r) : |x - y| < r := by
  rw [abs_lt] at h1 h2 ⊢
  rcases mem_uIcc.1 hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith

namespace RaySystem

/-! ## Two points of one piece near a point of its closure -/

/-- Near a landing point: Janiszewski's theorem. -/
lemma exists_joined_near_landing [Finite I] (h : RaySystem c σ θ E A) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ) (i₀ : I) {B' : Set ℂ} (hB' : B' ∈ 𝓝 (A i₀)) :
    ∃ B ∈ 𝓝 (A i₀), ∀ u ∈ B, ∀ v ∈ B, v ∈ (h.base hρ).piece 0 u → ∃ S, IsPreconnected S ∧ u ∈ S ∧ v ∈ S ∧ S ⊆ B' ∩ (h.base hρ).domain 0 := by
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  have hGc := continuous_green_function c
  have hgG := h.green_alpha i₀
  set S₀ := sysSub E A {j | A j = A i₀} with hS₀
  set R₀ := sysSub E A {j | A j ≠ A i₀} with hR₀
  have hgR : A i₀ ∉ R₀ := fun h2 => by
    obtain ⟨j, hj, e⟩ := h.sub_eq_of_mem (i := i₀) ⟨i₀, rfl, Or.inl rfl⟩ h2
    exact hj e
  have hΓ : ∀ z, z ∈ (h.base hρ).Γ → z ∈ S₀ ∨ z ∈ R₀ := fun z hz => by
    have hz : z ∈ sysGraph σ θ c := hz
    rw [h.graph_eq] at hz
    obtain ⟨j, hj⟩ := hz
    by_cases e : A j = A i₀
    · exact Or.inl ⟨j, e, hj⟩
    · exact Or.inr ⟨j, e, hj⟩
  have hSΓ : ∀ z ∈ S₀, z ∈ (h.base hρ).Γ := fun z ⟨j, _, hj⟩ => by
    show z ∈ sysGraph σ θ c
    rw [h.graph_eq]; exact ⟨j, hj⟩
  -- the neighbourhood without the other stars
  obtain ⟨B₁, hB₁, hB₁o, hgB₁⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hB' ((h.isClosed_sub _).isOpen_compl.mem_nhds hgR))
    ((isOpen_lt hGc (continuous_const (y := ρ))).mem_nhds (by show green_function c (A i₀) < ρ; rw [hgG]; exact hρ)))
  have hbdd : ∀ {X : Set ℂ}, IsClosed X → (∀ z ∈ X, green_function c z ≤ ρ) → IsCompact X := fun {X} hX hb =>
    (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset hX fun z hz => by
      rw [mem_closedBall_zero_iff]; exact norm_le_of_green_le c (hb z hz)
  -- the star outside of the neighbourhood has a positive potential
  obtain ⟨t, ht, htS⟩ : ∃ t > 0, ∀ z ∈ S₀, green_function c z ≤ ρ → z ∉ B₁ → t ≤ green_function c z := by
    set Z := S₀ ∩ {z | green_function c z ≤ ρ} ∩ B₁ᶜ with hZ
    have hZc : IsCompact Z := hbdd (((h.isClosed_sub _).inter (isClosed_le hGc continuous_const)).inter hB₁o.isClosed_compl) fun z hz => hz.1.2
    rcases Z.eq_empty_or_nonempty with e | hne
    · exact ⟨1, one_pos, fun z h1 h2 h3 => (eq_empty_iff_forall_notMem.1 e z ⟨⟨h1, h2⟩, h3⟩).elim⟩
    · obtain ⟨y, hy, hmin⟩ := hZc.exists_isMinOn hne hGc.continuousOn
      refine ⟨_, ?_, fun z h1 h2 h3 => hmin (⟨⟨h1, h2⟩, h3⟩ : z ∈ Z)⟩
      obtain ⟨⟨⟨j, hj, rfl | ⟨s, hs, rfl⟩⟩, -⟩, h3⟩ := hy
      · exact (h3 (by rw [show A j = A i₀ from hj]; exact hgB₁)).elim
      · rw [h.green j hs]; exact Real.log_pos hs
  set L := {z | green_function c z = ρ} with hL
  obtain ⟨hLc, hLp⟩ := level_curve (c := c) (ρ := ρ) (by rw [hG0]; exact hρ)
  set A₁ := (S₀ ∩ {z | green_function c z ≤ ρ}) ∪ L with hA₁
  set T₁ := S₀ ∩ {z | t ≤ green_function c z ∧ green_function c z ≤ ρ} with hT₁
  set D₁ := ({z | green_function c z ≤ ρ} ∩ B₁ᶜ) ∪ T₁ with hD₁
  have hcl2 : IsClosed {z | t ≤ green_function c z ∧ green_function c z ≤ ρ} := (isClosed_le continuous_const hGc).inter (isClosed_le hGc continuous_const)
  have hA₁c : IsCompact A₁ := (hbdd ((h.isClosed_sub _).inter (isClosed_le hGc continuous_const)) fun z hz => hz.2).union hLc
  have hD₁c : IsCompact D₁ := (hbdd ((isClosed_le hGc continuous_const).inter hB₁o.isClosed_compl) fun z hz => hz.1).union
    (hbdd ((h.isClosed_sub _).inter hcl2) fun z hz => hz.2.2)
  have hLB : ∀ z ∈ L, z ∉ B₁ := fun z hz hzB => by
    have h1 : green_function c z < ρ := (hB₁ hzB).2
    exact h1.ne hz
  have hinter : A₁ ∩ D₁ = L ∪ T₁ := by
    ext z
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact Or.inr ⟨h1.1, htS z h1.1 h1.2 h2.2, h1.2⟩
      · exact Or.inr h2
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h1 | h1)
      · exact ⟨Or.inr h1, Or.inl ⟨(show green_function c z = ρ from h1).le, hLB z h1⟩⟩
      · exact ⟨Or.inl ⟨h1.1, h1.2.2⟩, Or.inr h1⟩
  have he : ∀ j, E j (Real.exp ρ) ∈ L := fun j => by
    show green_function c _ = ρ
    rw [h.green j (Real.one_lt_exp_iff.2 hρ), Real.log_exp]
  have hconn : IsPreconnected (A₁ ∩ D₁) := by
    rw [hinter]
    refine isPreconnected_of_forall (E i₀ (Real.exp ρ)) ?_
    rintro z (hz | hz)
    · exact ⟨L, subset_union_left, he i₀, hz, hLp⟩
    · obtain ⟨⟨j, hj, rfl | ⟨s, hs, rfl⟩⟩, h1, h2⟩ := id hz
      · rw [h.green_alpha] at h1; linarith
      · rw [h.green j hs] at h1 h2
        have hsρ : s ≤ Real.exp ρ := (Real.log_le_iff_le_exp (by linarith)).1 h2
        refine ⟨L ∪ E j '' Icc s (Real.exp ρ), union_subset subset_union_left ?_, Or.inl (he i₀), Or.inr ⟨s, ⟨le_rfl, hsρ⟩, rfl⟩, ?_⟩
        · rintro _ ⟨u, hu, rfl⟩
          have hu1 : 1 < u := hs.trans_le hu.1
          refine Or.inr ⟨⟨j, hj, Or.inr ⟨u, hu1, rfl⟩⟩, ?_, ?_⟩
          · rw [h.green j hu1]; exact h1.trans (Real.log_le_log (by linarith) hu.1)
          · rw [h.green j hu1]; exact (Real.log_le_iff_le_exp (by linarith)).2 hu.2
        · exact IsPreconnected.union (E j (Real.exp ρ)) (he j) ⟨_, ⟨hsρ, le_rfl⟩, rfl⟩ hLp
            (isPreconnected_Icc.image _ ((h.cont j).mono fun u hu => hs.trans_le hu.1))
  -- the small ball
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hB₁o.inter (isOpen_lt hGc (continuous_const (y := t)))) (A i₀) ⟨hgB₁, by
    show green_function c (A i₀) < t; rw [hgG]; exact ht⟩
  refine ⟨ball (A i₀) r, ball_mem_nhds _ hr, fun u hu v hv huv => ?_⟩
  have hdom : ∀ z ∈ (h.base hρ).piece 0 u, green_function c z < ρ ∧ z ∉ (h.base hρ).Γ := fun z hz => by
    have := connectedComponentIn_subset _ _ hz
    rw [PuzzleBase.domain_zero] at this; exact this
  have huD : u ∈ (h.base hρ).domain 0 := connectedComponentIn_nonempty_iff.1 ⟨v, huv⟩
  have hu0 := mem_connectedComponentIn huD
  have hnA : ∀ z ∈ (h.base hρ).piece 0 u, z ∉ A₁ := fun z hz => by
    rintro (h1 | h1)
    · exact (hdom z hz).2 (hSΓ z h1.1)
    · exact (hdom z hz).1.ne h1
  have hnD : ∀ z ∈ ball (A i₀) r, z ∉ D₁ := fun z hz => by
    rintro (h1 | h1)
    · exact h1.2 (hball hz).1
    · exact absurd h1.2.1 (not_le.2 (hball hz).2)
  have hJ := MLC.Foundations.Wind.janiszewski hA₁c hD₁c hconn (hnA u hu0) (hnD u hu) (hnA v huv) (hnD v hv)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hu0 (fun z hz => hnA z hz) huv)
    ((convex_ball _ _).isPreconnected.subset_connectedComponentIn hu (fun z hz => hnD z hz) hv)
  have huAD : u ∈ (A₁ ∪ D₁)ᶜ := fun h' => h'.elim (hnA u hu0) (hnD u hu)
  set C := connectedComponentIn (A₁ ∪ D₁)ᶜ u with hC
  have hCl : C ⊆ {z | green_function c z < ρ} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_lt hGc continuous_const) (isOpen_lt continuous_const hGc)
      (disjoint_left.2 fun z (h1 : green_function c z < ρ) (h2 : ρ < green_function c z) => by linarith) (fun z hz => ?_)
      ⟨u, mem_connectedComponentIn huAD, (hdom u hu0).1⟩
    rcases lt_trichotomy (green_function c z) ρ with h1 | h1 | h1
    · exact Or.inl h1
    · exact (connectedComponentIn_subset _ _ hz (Or.inl (Or.inr h1))).elim
    · exact Or.inr h1
  refine ⟨C, isPreconnected_connectedComponentIn, mem_connectedComponentIn huAD, hJ, fun z hz => ?_⟩
  have h1 : green_function c z < ρ := hCl hz
  have h2 := connectedComponentIn_subset _ _ hz
  have h3 : z ∈ B₁ := by
    by_contra h3
    exact h2 (Or.inr (Or.inl ⟨h1.le, h3⟩))
  refine ⟨(hB₁ h3).1.1, ?_⟩
  rw [PuzzleBase.domain_zero]
  refine ⟨h1, fun h4 => ?_⟩
  rcases hΓ z h4 with h5 | h5
  · exact h2 (Or.inl (Or.inl ⟨h5, h1.le⟩))
  · exact (hB₁ h3).1.2 h5

/-- **The two sides of a ray are in different pieces**, because a second ray lands together with it. -/
lemma not_mem_piece_of_sides [Finite I] (h : RaySystem c σ θ E A) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ) (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k)
    {φ₀ η₁ : ℝ} (hgap : ∀ φ, |φ - φ₀| < η₁ → SysAngle θ φ → φ = φ₀) {x x' t t' : ℝ} (h1 : |x - φ₀| < η₁) (h2 : |x' - φ₀| < η₁)
    (h3 : x < φ₀) (h4 : φ₀ < x') (hΘ : SysAngle θ φ₀) (ht : 1 < t) (ht' : 1 < t') : dynRay c x t ∉ (h.base hρ).piece 0 (dynRay c x' t') := by
  obtain ⟨i, k, hk⟩ := hΘ
  obtain ⟨j, hj, hne⟩ := htwo i
  obtain ⟨l, l1, l2⟩ : ∃ l : ℤ, φ₀ < θ j + l ∧ θ j + l < φ₀ + 1 := by
    refine ⟨⌊φ₀ - θ j⌋ + 1, ?_, lt_of_le_of_ne ?_ fun e => hne (k - ⌊φ₀ - θ j⌋) ?_⟩
    · push_cast; linarith [Int.lt_floor_add_one (φ₀ - θ j)]
    · push_cast; linarith [Int.floor_le (φ₀ - θ j)]
    · push_cast at e ⊢; linarith
  have h5 : φ₀ + η₁ ≤ θ j + l := by
    by_contra h6
    have := hgap (θ j + l) (by rw [abs_lt]; constructor <;> linarith) ⟨j, l, rfl⟩
    linarith
  have h6 : θ j + l - 1 ≤ φ₀ - η₁ := by
    by_contra h7
    have := hgap (θ j + l - 1) (by rw [abs_lt]; constructor <;> linarith) ⟨j, l - 1, by push_cast; ring⟩
    linarith
  have h7 := abs_lt.1 h1
  have h8 := abs_lt.1 h2
  exact h.not_mem_piece_of_cut hρ hj.symm ⟨k, l, 1, by linarith, by linarith, by push_cast; linarith, by push_cast; linarith⟩ (eG_lt_of_one_lt hc ht') (eG_lt_of_one_lt hc ht)

/-- Two points of one piece on rays near the ray `φ₀` have no angle of the graph between them. -/
lemma not_angle_between [Finite I] (h : RaySystem c σ θ E A) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ) (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k)
    {φ₀ η₁ : ℝ} (hgap : ∀ φ, |φ - φ₀| < η₁ → SysAngle θ φ → φ = φ₀) {φ φ' s s' : ℝ} (h1 : |φ - φ₀| < η₁) (h2 : |φ' - φ₀| < η₁) (hs : 1 < s) (hs' : 1 < s')
    (hv : dynRay c φ' s' ∈ (h.base hρ).piece 0 (dynRay c φ s)) : ∀ x ∈ uIcc φ φ', ¬ SysAngle θ x := by
  have hu0 : dynRay c φ s ∈ (h.base hρ).piece 0 (dynRay c φ s) := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hv⟩)
  have hoff : ∀ x t, 1 < t → dynRay c x t ∈ (h.base hρ).piece 0 (dynRay c φ s) → ¬ SysAngle θ x := fun x t ht hx hΘ => by
    have h3 := connectedComponentIn_subset _ _ hx
    rw [PuzzleBase.domain_zero] at h3
    exact h3.2 ((h.dynRay_mem_graph (eG_lt_of_one_lt hc ht)).2 hΘ)
  have hφΘ := hoff φ s hs hu0
  have hφ'Θ := hoff φ' s' hs' hv
  have hsymm : dynRay c φ s ∈ (h.base hρ).piece 0 (dynRay c φ' s') := by rw [PuzzleBase.piece_eq_of_mem _ hv]; exact hu0
  intro x hx hxΘ
  obtain rfl := hgap x (abs_sub_lt_of_mem_uIcc hx h1 h2) hxΘ
  have n1 : φ ≠ x := fun e => hφΘ (e ▸ hxΘ)
  have n2 : φ' ≠ x := fun e => hφ'Θ (e ▸ hxΘ)
  rcases mem_uIcc.1 hx with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact h.not_mem_piece_of_sides hc hρ htwo hgap h1 h2 (lt_of_le_of_ne a1 n1) (lt_of_le_of_ne a2 n2.symm) hxΘ hs hs' hsymm
  · exact h.not_mem_piece_of_sides hc hρ htwo hgap h2 h1 (lt_of_le_of_ne a1 n2) (lt_of_le_of_ne a2 n1.symm) hxΘ hs' hs hv

/-- Near a point of a ray, or of the upper level. -/
lemma exists_joined_near_ray [Finite I] (h : RaySystem c σ θ E A) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ)
    (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) {φ₀ s₀ : ℝ} (hs₀ : 1 < s₀) {B' : Set ℂ} (hB' : B' ∈ 𝓝 (dynRay c φ₀ s₀)) :
    ∃ B ∈ 𝓝 (dynRay c φ₀ s₀), ∀ u ∈ B, ∀ v ∈ B, v ∈ (h.base hρ).piece 0 u →
      ∃ S, IsPreconnected S ∧ u ∈ S ∧ v ∈ S ∧ S ⊆ B' ∩ (h.base hρ).domain 0 := by
  have hfin : ∀ x z, {φ | SysAngle θ φ ∧ x ≤ φ ∧ φ ≤ z}.Finite := fun x z =>
    (finite_sysAngle (θ := θ) univ x z).subset fun φ ⟨⟨i, k, e⟩, h2⟩ => ⟨⟨i, mem_univ _, k, e⟩, h2⟩
  obtain ⟨η₁, hη₁, hgap⟩ := exists_gap_of_finite hfin φ₀
  obtain ⟨η₂, hη₂, hbox⟩ := exists_box_subset hc hs₀ hB'
  have hev := eventually_dynRay_box hc (φ₀ := φ₀) hs₀ (lt_min hη₁ hη₂)
  refine ⟨{z | ∃ φ, |φ - φ₀| < min η₁ η₂ ∧ |Real.exp (green_function c z) - s₀| < min η₁ η₂ ∧ 1 < Real.exp (green_function c z) ∧
      z = dynRay c φ (Real.exp (green_function c z))}, hev, ?_⟩
  rintro u ⟨φ, u1, u2, u3, eu⟩ v ⟨φ', v1, v2, v3, ev⟩ huv
  have huD : u ∈ (h.base hρ).domain 0 := connectedComponentIn_nonempty_iff.1 ⟨v, huv⟩
  have hvD : v ∈ (h.base hρ).domain 0 := connectedComponentIn_subset _ _ huv
  rw [PuzzleBase.domain_zero] at huD hvD
  have hsρ : Real.exp (green_function c u) < Real.exp ρ := Real.exp_lt_exp.2 huD.1
  have hs'ρ : Real.exp (green_function c v) < Real.exp ρ := Real.exp_lt_exp.2 hvD.1
  generalize Real.exp (green_function c u) = s at *
  generalize Real.exp (green_function c v) = s' at *
  subst eu ev
  have hno := h.not_angle_between hc hρ htwo hgap (u1.trans_le (min_le_left _ _)) (v1.trans_le (min_le_left _ _)) u3 v3 huv
  refine ⟨_, isPreconnected_box hc (φ := φ) (φ' := φ') u3 v3, ⟨(φ, s), ⟨left_mem_uIcc, left_mem_uIcc⟩, rfl⟩,
    ⟨(φ', s'), ⟨right_mem_uIcc, right_mem_uIcc⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  have ht1 : 1 < t := (lt_min u3 v3).trans_le ht.1
  have htρ : t < Real.exp ρ := ht.2.trans_lt (max_lt hsρ hs'ρ)
  refine ⟨hbox x t (abs_sub_lt_of_mem_uIcc hx (u1.trans_le (min_le_right _ _)) (v1.trans_le (min_le_right _ _)))
    (abs_sub_lt_of_mem_uIcc ht (u2.trans_le (min_le_right _ _)) (v2.trans_le (min_le_right _ _))), ?_⟩
  rw [PuzzleBase.domain_zero]
  refine ⟨?_, fun h' => hno x hx ((h.dynRay_mem_graph (eG_lt_of_one_lt hc ht1)).1 h')⟩
  show green_function c (dynRay c x t) < ρ
  rw [green_dynRay (eG_lt_of_one_lt hc ht1)]
  exact (Real.log_lt_iff_lt_exp (by linarith)).2 htρ

/-- **Two points of one piece near a point can be joined near this point.** -/
theorem exists_joined_near [Finite I] (h : RaySystem c σ θ E A) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ) (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k)
    {g : ℂ} (hg : green_function c g ≠ 0 ∨ g ∈ sysGraph σ θ c) {B' : Set ℂ} (hB' : B' ∈ 𝓝 g) :
    ∃ B ∈ 𝓝 g, ∀ u ∈ B, ∀ v ∈ B, v ∈ (h.base hρ).piece 0 u → ∃ S, IsPreconnected S ∧ u ∈ S ∧ v ∈ S ∧ S ⊆ B' ∩ (h.base hρ).domain 0 := by
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  rcases (green_function_nonneg c g).eq_or_lt with h0 | hpos
  · have hgΓ := hg.resolve_left (not_not.2 h0.symm)
    rw [h.graph_eq] at hgΓ
    obtain ⟨i, rfl | ⟨s, hs, rfl⟩⟩ := hgΓ
    · exact h.exists_joined_near_landing hc hρ i hB'
    · rw [h.green i hs] at h0; exact absurd h0 (Real.log_pos hs).ne
  · obtain ⟨φ₀, hφ₀⟩ := exists_dynRay_eq (c := c) (z := g) (by rw [hG0]; exact hpos)
    rw [← hφ₀] at hB' ⊢
    exact h.exists_joined_near_ray hc hρ htwo (Real.one_lt_exp_iff.2 hpos) hB'

/-! ## The preimage of the closure -/

/-- **The closure of the critical piece is open in the preimage of its image.** -/
theorem eventually_mem_closure_piece [Finite I] (h : RaySystem c σ θ E A) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ)
    (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) {n p : ℕ} (h0 : ∀ N, (0 : ℂ) ∈ (h.base hρ).domain N)
    (hp : (fc c)^[p] 0 ∈ (h.base hρ).piece n 0) (hcrit : ∀ x, (fc c)^[n + p] x ∈ sysGraph σ θ c → ∀ i, (fc c)^[i] x ≠ 0) {x : ℂ}
    (hx : x ∈ closure ((h.base hρ).piece (n + p) 0)) :
    ∀ᶠ z in 𝓝 x, (fc c)^[p] z ∈ closure ((h.base hρ).piece n 0) → z ∈ closure ((h.base hρ).piece (n + p) 0) := by
  set B := h.base hρ with hB
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  have himg : (fc c)^[p] '' B.piece (n + p) 0 = B.piece n 0 := by
    rw [B.image_piece_iterate_le (Nat.le_add_left p n) (h0 _), Nat.add_sub_cancel, B.piece_eq_of_mem hp]
  by_cases hxD : x ∈ B.domain (n + p)
  · -- an inner point
    have h1 : x ∈ B.piece (n + p) 0 := by
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hx _ (B.isOpen_piece (n + p) x) (B.mem_piece_self hxD)
      rw [← B.piece_eq_of_mem hw', B.piece_eq_of_mem hw]; exact B.mem_piece_self hxD
    filter_upwards [(B.isOpen_piece _ _).mem_nhds h1] with z hz _ using subset_closure hz
  -- `f^{n+p}` is one-to-one near `x`
  have hgx : (fc c)^[n + p] x ∈ sysGraph σ θ c ∨ green_function c x ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hxD ⟨?_, hno.1⟩
    show green_function c ((fc c)^[n + p] x) < ρ
    rw [PuzzleBase.green_iterate, hno.2, mul_zero]; exact hρ
  have hd0 : deriv (fc c)^[n + p] x ≠ 0 := fun e => by
    obtain ⟨i, -, hi⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 e
    rcases hgx with h1 | h1
    · exact hcrit x h1 i hi
    · have h2 := PuzzleBase.green_iterate (c := c) i x
      rw [hi, hG0] at h2
      exact h1 ((mul_eq_zero.1 h2.symm).resolve_left (by positivity))
  have hdiff : Differentiable ℂ (fc c)^[n + p] := ((differentiable_id.pow 2).add_const c).iterate _
  have hstrict : HasStrictDerivAt (fc c)^[n + p] (deriv (fc c)^[n + p] x) x := (hdiff.analyticAt x).hasStrictDerivAt
  set e := (hstrict.hasStrictFDerivAt_equiv hd0).toOpenPartialHomeomorph (fc c)^[n + p] with he
  have hecoe : ⇑e = (fc c)^[n + p] := rfl
  have hxs : x ∈ e.source := (hstrict.hasStrictFDerivAt_equiv hd0).mem_toOpenPartialHomeomorph_source
  have hxt : (fc c)^[n + p] x ∈ e.target := (hstrict.hasStrictFDerivAt_equiv hd0).image_mem_toOpenPartialHomeomorph_target
  have hg : green_function c ((fc c)^[n + p] x) ≠ 0 ∨ (fc c)^[n + p] x ∈ sysGraph σ θ c := by
    rcases hgx with h1 | h1
    · exact Or.inr h1
    · refine Or.inl ?_
      rw [PuzzleBase.green_iterate]; exact mul_ne_zero (by positivity) h1
  obtain ⟨B₀, hB₀, hjoin⟩ := h.exists_joined_near hc hρ htwo hg (e.open_target.mem_nhds hxt)
  obtain ⟨O, hOs, hOo, hxO⟩ := _root_.mem_nhds_iff.1 (inter_mem (e.open_source.mem_nhds hxs) (hdiff.continuous.continuousAt.preimage_mem_nhds hB₀))
  -- two points of `O` over the piece are in one piece
  have hzero : ∀ a, (fc c)^[p] a ∈ B.piece n 0 → (fc c)^[n + p] a ∈ B.piece 0 ((fc c)^[n] 0) := fun a ha => by
    rw [Function.iterate_add_apply, ← B.image_piece_iterate (h0 n)]; exact mem_image_of_mem _ ha
  have hsame : ∀ a ∈ O, ∀ b ∈ O, (fc c)^[p] a ∈ B.piece n 0 → (fc c)^[p] b ∈ B.piece n 0 → b ∈ B.piece (n + p) a := by
    intro a ha b hb ha' hb'
    have h1 := hzero a ha'
    have h2 := hzero b hb'
    rw [← B.piece_eq_of_mem h1] at h2
    obtain ⟨S, hS, hSa, hSb, hSsub⟩ := hjoin _ (hOs ha).2 _ (hOs hb).2 h2
    have h3 : IsPreconnected (e.symm '' S) := hS.image _ (e.continuousOn_symm.mono fun y hy => (hSsub hy).1)
    refine h3.subset_connectedComponentIn ⟨_, hSa, e.left_inv (hOs ha).1⟩ ?_ ⟨_, hSb, e.left_inv (hOs hb).1⟩
    rintro _ ⟨y, hy, rfl⟩
    have h4 : (fc c)^[n + p] (e.symm y) = y := e.right_inv (hSsub hy).1
    show (fc c)^[n + p] (e.symm y) ∈ B.base0
    rw [h4, ← B.domain_zero]; exact (hSsub hy).2
  obtain ⟨a, haO, haP⟩ := mem_closure_iff.1 hx O hOo hxO
  have haP' : (fc c)^[p] a ∈ B.piece n 0 := himg ▸ mem_image_of_mem _ haP
  have hall : ∀ b ∈ O, (fc c)^[p] b ∈ B.piece n 0 → b ∈ B.piece (n + p) 0 := fun b hb hb' => by
    rw [← B.piece_eq_of_mem haP]; exact hsame a haO b hb haP' hb'
  filter_upwards [hOo.mem_nhds hxO] with z hz hzQ
  refine mem_closure_iff.2 fun W hWo hzW => ?_
  -- `f^p` is open
  have h5 : IsOpen ((fc c)^[p] '' (W ∩ O)) := isOpenMap_iterate_fc c p _ (hWo.inter hOo)
  obtain ⟨_, ⟨b, hb, rfl⟩, hbP⟩ := mem_closure_iff.1 hzQ _ h5 ⟨z, ⟨hzW, hz⟩, rfl⟩
  exact ⟨b, hb.1, hall b hb.2 hbP⟩

/-! ## The complement of the closure -/

/-- The graph has no inner points. -/
lemma interior_graph_eq_empty [Finite I] (h : RaySystem c σ θ E A) : interior (sysGraph σ θ c) = ∅ := by
  by_contra hne
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hcl : IsClosed (sysGraph σ θ c) := by rw [h.graph_eq]; exact h.isClosed_sysSet
  exact h.no_bounded_region (W := ball z r) isOpen_ball ⟨z, mem_ball_self hr⟩ isBounded_ball
    (frontier_subset_closure.trans (closure_minimal (hball.trans interior_subset) hcl))

/-- **The complement of the closure of a piece is connected.** -/
theorem isPreconnected_compl_closure_piece [Finite I] {W : Set ℂ} (h : RaySystem c σ θ E A) (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W)
    (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ) (n : ℕ) (y : ℂ) : IsPreconnected (closure ((h.base hρ).piece n y))ᶜ := by
  set B := h.base hρ with hB
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  have hG : eG c = 1 := exp_green_zero_of_mem hc
  have hGc := continuous_green_function c
  set T := ρ / 2 ^ n with hT
  have hT0 : 0 < T := by positivity
  have hdom : ∀ z, z ∈ B.domain n ↔ green_function c z < T ∧ (fc c)^[n] z ∉ sysGraph σ θ c := fun z => mem_famDom_iff (Γ := sysGraph σ θ)
  set Q := closure (B.piece n y) with hQ
  have hQT : ∀ z ∈ Q, green_function c z ≤ T := fun z hz =>
    closure_minimal (t := {z | green_function c z ≤ T}) (fun w hw => ((hdom w).1 (B.piece_subset_domain _ _ hw)).1.le) (isClosed_le hGc continuous_const) hz
  -- the outer region
  set X := {z | T < green_function c z} with hX
  have hXc : IsPreconnected X := by
    have e : X = (fun q : ℝ × ℝ => dynRay c q.1 q.2) '' (univ ×ˢ Ioi (Real.exp T)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨φ, hφ⟩ := exists_dynRay_eq (c := c) (z := z) (by rw [hG0]; exact hT0.trans hz)
        exact ⟨(φ, _), ⟨mem_univ _, Real.exp_lt_exp.2 hz⟩, hφ⟩
      · rintro ⟨⟨φ, s⟩, ⟨-, hs⟩, rfl⟩
        have hs : Real.exp T < s := hs
        have hs1 : 1 < s := (Real.one_lt_exp_iff.2 hT0).trans hs
        show T < green_function c (dynRay c φ s)
        rw [green_dynRay (eG_lt_of_one_lt hc (by assumption))]; exact (Real.lt_log_iff_exp_lt (by linarith)).2 hs
    rw [e]
    exact ((convex_univ.prod (convex_Ioi _)).isPreconnected).image _ ((continuousOn_dynRay_snd c).mono fun q hq =>
      ⟨mem_univ _, eG_lt_of_one_lt hc ((Real.one_lt_exp_iff.2 hT0).trans hq.2)⟩)
  have hXQ : X ⊆ Qᶜ := fun z hz h' => absurd (hQT z h') (not_le.2 hz)
  have hx₀ : dynRay c 0 (Real.exp (T + 1)) ∈ X := by
    show T < green_function c _
    rw [green_dynRay (eG_lt_of_one_lt hc (Real.one_lt_exp_iff.2 (by linarith))), Real.log_exp]; linarith
  refine isPreconnected_of_forall (dynRay c 0 (Real.exp (T + 1))) fun z hz => ?_
  set D := connectedComponentIn Qᶜ z with hD
  have hDo : IsOpen D := isClosed_closure.isOpen_compl.connectedComponentIn
  have hzD : z ∈ D := mem_connectedComponentIn hz
  suffices hne : (D ∩ X).Nonempty by
    obtain ⟨w, hwD, hwX⟩ := hne
    exact ⟨D ∪ X, union_subset (connectedComponentIn_subset _ _) hXQ, Or.inr hx₀, Or.inl hzD,
      IsPreconnected.union w hwD hwX isPreconnected_connectedComponentIn hXc⟩
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hDT : ∀ w ∈ D, green_function c w ≤ T := fun w hw => by
    by_contra h'
    exact (hempty ▸ (⟨hw, not_le.1 h'⟩ : w ∈ D ∩ X) : w ∈ (∅ : Set ℂ))
  -- `D` has a point below the level `T`
  obtain ⟨w₁, hw₁D, hw₁T⟩ : ∃ w ∈ D, green_function c w < T := by
    rcases (hDT z hzD).lt_or_eq with h1 | h1
    · exact ⟨z, hzD, h1⟩
    · obtain ⟨φ, hφ⟩ := exists_dynRay_eq (c := c) (z := z) (by rw [hG0, h1]; exact hT0)
      rw [h1] at hφ
      have hs1 : 1 < Real.exp T := Real.one_lt_exp_iff.2 hT0
      have hct : ContinuousAt (fun s => dynRay c φ s) (Real.exp T) := by
        have h2 : ContinuousAt (fun q : ℝ × ℝ => dynRay c q.1 q.2) (φ, Real.exp T) :=
          (continuousOn_dynRay_snd c).continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, eG_lt_of_one_lt hc hs1⟩)
        exact h2.comp (f := fun s : ℝ => (φ, s)) (by fun_prop)
      have h3 : ∀ᶠ s in 𝓝[<] (Real.exp T), dynRay c φ s ∈ D ∧ 1 < s :=
        (((hct.eventually (by simp only; rw [hφ]; exact hDo.mem_nhds hzD)).and (lt_mem_nhds hs1))).filter_mono nhdsWithin_le_nhds
      obtain ⟨s, ⟨h4, h5⟩, h6⟩ := (h3.and self_mem_nhdsWithin).exists
      refine ⟨_, h4, ?_⟩
      rw [green_dynRay (eG_lt_of_one_lt hc (by assumption))]; exact (Real.log_lt_iff_lt_exp (by linarith)).2 h6
  -- and a point of the domain
  obtain ⟨w, hwD, hwdom⟩ : ∃ w ∈ D, w ∈ B.domain n := by
    by_contra hno
    push Not at hno
    have h1 : (fc c)^[n] '' (D ∩ {w | green_function c w < T}) ⊆ interior (sysGraph σ θ c) := by
      refine interior_maximal ?_ (isOpenMap_iterate_fc c n _ (hDo.inter (isOpen_lt hGc continuous_const)))
      rintro _ ⟨w, ⟨h2, h3⟩, rfl⟩
      by_contra h4
      exact hno w h2 ((hdom w).2 ⟨h3, h4⟩)
    rw [h.interior_graph_eq_empty] at h1
    exact h1 ⟨w₁, ⟨hw₁D, hw₁T⟩, rfl⟩
  -- its piece is in `D`
  have hPQ : B.piece n w ⊆ Qᶜ := by
    intro u hu huQ
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 huQ _ (B.isOpen_piece n w) hu
    have h1 : w ∈ B.piece n y := by
      rw [← B.piece_eq_of_mem hv', B.piece_eq_of_mem hv]; exact B.mem_piece_self hwdom
    exact connectedComponentIn_subset _ _ hwD (subset_closure h1)
  have hPD : B.piece n w ⊆ D := by
    rw [hD, connectedComponentIn_eq hwD]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (B.mem_piece_self hwdom) hPQ
  -- a ray of the piece, up to the outer region
  obtain ⟨φ, s, hs, hsT, hφ, hmem⟩ := F.toGraphFamily.exists_ray_mem_piece hcW hc hρ (m := n) (u := w) hwdom
  have hs1 : 1 < s := by have : eG c < s := hs; rwa [hG] at this
  have hfin : ∀ x z, {φ | SysAngle θ (2 ^ n * φ) ∧ x ≤ φ ∧ φ ≤ z}.Finite := fun x z =>
    ((F.finite (2 ^ n * x) (2 ^ n * z)).preimage (f := fun φ : ℝ => 2 ^ n * φ) fun a _ b _ e => mul_left_cancel₀ (by positivity) e).subset
      fun φ ⟨h1, h2, h3⟩ => ⟨h1, mul_le_mul_of_nonneg_left h2 (by positivity), mul_le_mul_of_nonneg_left h3 (by positivity)⟩
  obtain ⟨η, hη, hgap⟩ := exists_gap_of_finite hfin φ
  have hray : ∀ t, 1 < t → t < Real.exp T → ∀ φ', |φ' - φ| < η → dynRay c φ' t ∈ B.piece n w := by
    intro t ht htT φ' hφ'
    have hmem : dynRay c φ s ∈ B.piece n w := hmem
    rw [← B.piece_eq_of_mem hmem]
    refine (isPreconnected_box hc (φ := φ) (φ' := φ') hs1 ht).subset_connectedComponentIn ⟨(φ, s), ⟨left_mem_uIcc, left_mem_uIcc⟩, rfl⟩ ?_
      ⟨(φ', t), ⟨right_mem_uIcc, right_mem_uIcc⟩, rfl⟩
    rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    have hu1 : 1 < u := (lt_min hs1 ht).trans_le hu.1
    refine (F.toGraphFamily.dynRay_mem_iff hcW (m := n) (eG_lt_of_one_lt hc (by assumption))).2 ⟨hu.2.trans_lt (max_lt hsT htT), fun hΘ => ?_⟩
    have h1 : |x - φ| < η := by
      rw [abs_lt] at hφ' ⊢
      rcases mem_uIcc.1 hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> constructor <;> linarith
    exact hφ (hgap x h1 hΘ ▸ hΘ)
  have hT1 : 1 < Real.exp T := Real.one_lt_exp_iff.2 hT0
  -- the point of the ray on the level `T` is not in the closure of the piece
  have htop : dynRay c φ (Real.exp T) ∉ Q := by
    intro h1
    obtain ⟨U, hU, hUo, hU0⟩ := _root_.mem_nhds_iff.1 (eventually_dynRay_box hc (φ₀ := φ) hT1 hη)
    obtain ⟨v, hv, hvP⟩ := mem_closure_iff.1 h1 U hUo hU0
    obtain ⟨φ', v1, -, v3, ev⟩ := hU hv
    have hvT := ((hdom v).1 (B.piece_subset_domain _ _ hvP)).1
    have h2 := hray _ v3 (Real.exp_lt_exp.2 hvT) φ' v1
    rw [← ev] at h2
    exact hPQ h2 (subset_closure hvP)
  have hsub : (fun t => dynRay c φ t) '' Ici s ⊆ Qᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : 1 < t := hs1.trans_le ht
    rcases lt_trichotomy t (Real.exp T) with h1 | h1 | h1
    · exact hPQ (hray t ht1 h1 φ (by simpa using hη))
    · simp only [h1]; exact htop
    · refine hXQ ?_
      show T < green_function c (dynRay c φ t)
      rw [green_dynRay (eG_lt_of_one_lt hc (by assumption))]; exact (Real.lt_log_iff_exp_lt (by linarith)).2 h1
  have hconn : IsPreconnected ((fun t => dynRay c φ t) '' Ici s) := isPreconnected_Ici.image _
    ((continuousOn_dynRay_snd c).comp (f := fun t : ℝ => (φ, t)) (by fun_prop) fun t ht => ⟨mem_univ _, eG_lt_of_one_lt hc (hs1.trans_le ht)⟩)
  have h1 : dynRay c φ s ∈ D := hPD hmem
  have h2 : (fun t => dynRay c φ t) '' Ici s ⊆ D := by
    rw [hD, connectedComponentIn_eq h1]
    exact hconn.subset_connectedComponentIn ⟨s, self_mem_Ici, rfl⟩ hsub
  have h3 : dynRay c φ (Real.exp T + s) ∈ D := h2 ⟨_, by show s ≤ _; linarith [Real.exp_pos T], rfl⟩
  have h4 := hDT _ h3
  rw [green_dynRay (eG_lt_of_one_lt hc (by linarith))] at h4
  have h5 := (Real.log_le_iff_le_exp (by linarith)).1 h4
  linarith

end RaySystem

end

end MLC.Quadratic

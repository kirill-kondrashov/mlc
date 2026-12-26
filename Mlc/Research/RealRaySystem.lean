import Mlc.Research.RaySystemTheorem
import Mlc.Research.CyclesRepelling
import Mlc.Research.YoccozReal
import Mlc.Research.RepellingRays

/-!
# Systems of rays that land at real points, for a real parameter

Let `x ∈ M` be real. The rays `φ` and `-φ` are mirror images, so they land together at every real landing point, and they separate the real points on its
two sides. So for a system of rays with real landing points the hypotheses of `nonempty_parameterRealization_of_rays` follow from the order of the
critical orbit and the landing points on the line.

* **`Lands.im_sign`**: if the ray `φ` lands at a real point `q ≠ 0`, then `f` keeps the side of `ℝ` on which the ray is for `q > 0` and changes it for
  `q < 0`. So the signs of a real cycle determine the angles of its rays.
* **`real_pair_separation`**: the rays `±φ` separate the real points on the two sides of the landing point.
* `RealSystem`: a system with real landing points, symmetric for the conjugation.
* **`RealSystem.parameterRealization_and_repelling`**: Lemma T from the order of the points on the line, and every cycle is repelling.

Step R7 of `docs/plans/finitely_renormalizable.md`. By hand: classical.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

variable {x : ℝ}

/-! ## The sides of the real line -/

/-- The mirror image of a ray that lands at a real point. -/
lemma Lands.conj_real (hM : (x : ℂ) ∈ MandelbrotSet) {φ q : ℝ} (h : Lands (x : ℂ) φ q) : Lands (x : ℂ) (-φ) q := by
  have h1 := (Complex.continuous_conj.tendsto (q : ℂ)).comp h
  rw [Complex.conj_ofReal] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (dynRay_neg (MLC.Quadratic.conj_real x) hM φ hs).symm

/-- A ray of an angle outside `½ℤ` is on the side of `ℝ` that its angle gives. -/
lemma dynRay_im_sign (hM : (x : ℂ) ∈ MandelbrotSet) {φ : ℝ} (hφ : Real.sin (2 * π * φ) ≠ 0) {s : ℝ} (hs : 1 < s) :
    0 < (dynRay (x : ℂ) φ s).im * Real.sin (2 * π * φ) := by
  set S := Real.sin (2 * π * φ) with hS
  have hG : eG (x : ℂ) = 1 := exp_green_zero_of_mem hM
  have hcont : ContinuousOn (fun s : ℝ => (dynRay (x : ℂ) φ s).im * S) (Ioi 1) :=
    (Complex.continuous_im.comp_continuousOn (hG ▸ continuousOn_dynRay_level (x : ℂ) φ)).mul continuousOn_const
  have hne : ∀ s ∈ Ioi (1 : ℝ), (dynRay (x : ℂ) φ s).im * S ≠ 0 := fun s hs => mul_ne_zero (dynRay_im_ne_zero (MLC.Quadratic.conj_real x) hM hs hφ) hφ
  -- a far point
  obtain ⟨R', hR'⟩ := (isInvBottcher_psiU hM).asymp |S| (abs_pos.2 hφ)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, max 1 R' < t := exists_gt _
  have ht1 : 1 < t := (le_max_left _ _).trans_lt ht
  have hn : ‖paraRayPt φ t‖ = t := by
    rw [paraRayPt, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 := hR' (paraRayPt φ t) (by rw [hn]; exact (le_max_right _ _).trans_lt ht)
  have hw0 : paraRayPt φ t ≠ 0 := by rw [← norm_pos_iff, hn]; linarith
  have h2 : ‖dynRay (x : ℂ) φ t - paraRayPt φ t‖ < |S| * t := by
    have e : dynRay (x : ℂ) φ t - paraRayPt φ t = (psiU (x : ℂ) (paraRayPt φ t) / paraRayPt φ t - 1) * paraRayPt φ t := by
      rw [sub_mul, div_mul_cancel₀ _ hw0, one_mul]; rfl
    rw [e, norm_mul, hn]
    exact mul_lt_mul_of_pos_right h1 (by linarith)
  have h3 := (Complex.abs_im_le_norm _).trans_lt h2
  have h4 : (paraRayPt φ t).im = t * S := by rw [paraRayPt, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [Complex.sub_im, h4] at h3
  have h5 : 0 < (dynRay (x : ℂ) φ t).im * S := by
    have h6 : |((dynRay (x : ℂ) φ t).im - t * S) * S| < t * S ^ 2 := by
      rw [abs_mul, ← sq_abs S]
      nlinarith [abs_pos.2 hφ]
    have := (abs_lt.1 h6).1
    nlinarith
  by_contra hcon
  obtain ⟨r, hr, e⟩ := (isPreconnected_Ioi.image _ hcont).Icc_subset ⟨s, hs, rfl⟩ ⟨t, ht1, rfl⟩ (⟨not_lt.1 hcon, h5.le⟩ : (0 : ℝ) ∈ Icc _ _)
  exact hne r hr e

/-- **The side of the image.** If the ray `φ` lands at a real point `q ≠ 0`, the ray `2φ` is on the same side of `ℝ` for `q > 0` and on the other side for
`q < 0`. -/
theorem Lands.im_sign (hM : (x : ℂ) ∈ MandelbrotSet) {φ q : ℝ} (h : Lands (x : ℂ) φ q) (hq : q ≠ 0) (h1 : Real.sin (2 * π * φ) ≠ 0)
    (h2 : Real.sin (2 * π * (2 * φ)) ≠ 0) : 0 < q * (Real.sin (2 * π * φ) * Real.sin (2 * π * (2 * φ))) := by
  have hre : Tendsto (fun s : ℝ => (dynRay (x : ℂ) φ s).re * q) (𝓝[>] 1) (𝓝 (q * q)) := by
    have := (Complex.continuous_re.tendsto (q : ℂ)).comp h
    rw [Complex.ofReal_re] at this
    exact this.mul_const q
  obtain ⟨s, h3, hs⟩ := ((hre.eventually (lt_mem_nhds (mul_self_pos.2 hq))).and self_mem_nhdsWithin).exists
  have hs1 : (1 : ℝ) < s := hs
  have h4 := dynRay_im_sign hM h1 hs1
  have h5 := dynRay_im_sign hM h2 (one_lt_pow₀ hs1 two_ne_zero)
  rw [← fc_dynRay (by rw [exp_green_zero_of_mem hM]; exact hs1), fc_eq] at h5
  set z := dynRay (x : ℂ) φ s
  set S := Real.sin (2 * π * φ)
  set T := Real.sin (2 * π * (2 * φ))
  have e : (z ^ 2 + (x : ℂ)).im = 2 * z.re * z.im := by simp [pow_two]; ring
  rw [e] at h5
  -- multiply: `(Im z S) (Re z q) (2 Re z Im z T) > 0`
  have h6 := mul_pos (mul_pos h4 h5) h3
  have h7 : z.im * S * (2 * z.re * z.im * T) * (z.re * q) = 2 * (z.re * z.im) ^ 2 * (q * (S * T)) := by ring
  rw [h7] at h6
  exact pos_of_mul_pos_right h6 (by positivity)

/-! ## The separation by one pair of rays -/

/-- The pair of the rays `±φ` with the landing point. -/
def pairSet (x φ q : ℝ) : Set ℂ := {z | z = q ∨ ∃ s, 1 < s ∧ (z = dynRay (x : ℂ) φ s ∨ z = dynRay (x : ℂ) (-φ) s)}

lemma real_mem_pairSet (hM : (x : ℂ) ∈ MandelbrotSet) {φ q t : ℝ} (hφ : Real.sin (2 * π * φ) ≠ 0) (ht : (t : ℂ) ∈ pairSet x φ q) : t = q := by
  have hφ' : Real.sin (2 * π * -φ) ≠ 0 := by rwa [mul_neg, Real.sin_neg, neg_ne_zero]
  rcases ht with h | ⟨s, hs, h | h⟩
  · exact_mod_cast h
  · exact absurd (by rw [← h, Complex.ofReal_im]) (dynRay_im_ne_zero (MLC.Quadratic.conj_real x) hM hs hφ)
  · exact absurd (by rw [← h, Complex.ofReal_im]) (dynRay_im_ne_zero (MLC.Quadratic.conj_real x) hM hs hφ')

lemma joinedIn_real {S : Set ℂ} {t u : ℝ} (h : ∀ v ∈ uIcc t u, (v : ℂ) ∉ S) : JoinedIn Sᶜ (t : ℂ) u := by
  have h1 : IsPathConnected ((fun v : ℝ => (v : ℂ)) '' uIcc t u) :=
    ((convex_uIcc t u).isPathConnected nonempty_uIcc).image' Complex.continuous_ofReal.continuousOn
  refine (h1.joinedIn _ ⟨t, left_mem_uIcc, rfl⟩ _ ⟨u, right_mem_uIcc, rfl⟩).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv

/-- **The rays `±φ` separate the real points on the two sides of their landing point.** -/
theorem real_pair_separation (hM : (x : ℂ) ∈ MandelbrotSet) {φ q t u : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) (hl : Lands (x : ℂ) φ q) (ht : t < q)
    (hu : q < u) : ¬ JoinedIn (pairSet x φ q)ᶜ (t : ℂ) u := by
  intro hJ
  have hsin : Real.sin (2 * π * φ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hG : eG (x : ℂ) = 1 := exp_green_zero_of_mem hM
  have hG' : ∀ {s : ℝ}, 1 < s → Real.exp (green_function (x : ℂ) 0) < s := fun hs => by rw [exp_green_zero_of_mem hM]; exact hs
  have hG0 : green_function (x : ℂ) 0 = 0 := (green_function_eq_zero_iff_mem_K _ 0).2 (zero_mem_K hM)
  obtain ⟨s, hs, h1, h2⟩ := exists_far hM (|t| + |u|)
  set v := (dynRay (x : ℂ) 0 s).re
  set w := (dynRay (x : ℂ) (1 / 2) s).re
  have ev : ((v : ℝ) : ℂ) = dynRay (x : ℂ) 0 s := Complex.ext rfl (by rw [Complex.ofReal_im, dynRay_zero_im hM hs])
  have ew : ((w : ℝ) : ℂ) = dynRay (x : ℂ) (1 / 2) s := Complex.ext rfl (by rw [Complex.ofReal_im, dynRay_half_im hM hs])
  have h3 : JoinedIn (pairSet x φ q)ᶜ (w : ℂ) t := joinedIn_real fun y hy hm => by
    have e := real_mem_pairSet hM hsin hm
    have := hy.2
    rw [sup_of_le_right (by linarith [neg_abs_le t, abs_nonneg u])] at this
    linarith
  have h4 : JoinedIn (pairSet x φ q)ᶜ (u : ℂ) v := joinedIn_real fun y hy hm => by
    have e := real_mem_pairSet hM hsin hm
    have := hy.1
    rw [inf_of_le_left (by linarith [le_abs_self u, abs_nonneg t])] at this
    linarith
  obtain ⟨γ, hγ⟩ := (h3.trans hJ).trans h4
  have hlog : Real.exp (Real.log s) = s := Real.exp_log (by linarith)
  have hneg : ∀ s : ℝ, 0 < s → dynRay (x : ℂ) (1 - φ) s = dynRay (x : ℂ) (-φ) s := fun s hs => by
    rw [show 1 - φ = -φ + ((1 : ℤ) : ℝ) by push_cast; ring]; exact dynRay_add_int _ _ _ hs
  have hl' : Lands (x : ℂ) (1 - φ) q := by
    rw [show 1 - φ = -φ + ((1 : ℤ) : ℝ) by push_cast; ring]; exact (hl.conj_real hM).add_int 1
  refine continued_curves_noPath (x : ℂ) (θ₁ := φ) (θ₂ := 1 - φ) (by linarith) (by linarith) (E₁ := fun s => dynRay (x : ℂ) φ s)
    (E₂ := fun s => dynRay (x : ℂ) (1 - φ) s) (hG ▸ continuousOn_dynRay_level (x : ℂ) _) (hG ▸ continuousOn_dynRay_level (x : ℂ) _) hl hl'
    (fun s _ => rfl) (fun s _ => rfl) (fun s hs => green_dynRay (hG' hs)) (fun s hs => green_dynRay (hG' hs)) (φ₁ := 1 / 2) (φ₂ := 1)
    ⟨hφ1, by linarith⟩ ⟨by linarith, by linarith⟩ (s₁ := Real.log s) (s₂ := Real.log s) (by rw [hG0]; exact Real.log_pos hs)
    (by rw [hG0]; exact Real.log_pos hs) ⟨γ.toContinuousMap, ?_, ?_, fun r hr => ?_⟩
  · rw [extRay_eq_dynRay, hlog, ← ew]; exact γ.source
  · rw [extRay_eq_dynRay, hlog, show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by norm_num, dynRay_add_int _ _ _ (by linarith), ← ev]; exact γ.target
  · refine hγ r ?_
    rcases hr with (hr | ⟨r', hr', e⟩) | ⟨r', hr', e⟩
    · exact Or.inl hr
    · exact Or.inr ⟨r', hr', Or.inl e.symm⟩
    · exact Or.inr ⟨r', hr', Or.inr (by rw [← hneg r' (by linarith [mem_Ioi.1 hr'])]; exact e.symm)⟩

/-! ## Systems with real landing points -/

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {a : I → ℝ} {p : ℕ}

/-- **A real system of rays**: periodic rays of a real `x ∈ M`, permuted by doubling, that land at real repelling points; the angles are in `(0, 1/2)`, up to
the sign and an integer, and with an angle its opposite occurs. -/
structure RealSystem (x : ℝ) (σ : I → I) (θ : I → ℝ) (a : I → ℝ) (p : ℕ) : Prop where
  mem : (x : ℂ) ∈ MandelbrotSet
  angle : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k
  one_le : 1 ≤ p
  per : ∀ i, σ^[p] i = i
  lands : ∀ i, Lands (x : ℂ) (θ i) (a i)
  rep : ∀ i, 1 < ‖deriv ((fc (x : ℂ))^[p]) (a i)‖
  half : ∀ i, ∃ φ, 0 < φ ∧ φ < 1 / 2 ∧ (∃ j, ∃ k : ℤ, φ = θ j + k ∧ a j = a i) ∧ (∃ j, ∃ k : ℤ, -φ = θ j + k ∧ a j = a i) ∧
    ∃ k : ℤ, θ i = φ + k ∨ θ i = -φ + k

/-- The point `a` is strictly between `t` and `u`. -/
def Btw (a t u : ℝ) : Prop := (t < a ∧ a < u) ∨ (u < a ∧ a < t)

namespace RealSystem

lemma system (h : RealSystem x σ θ a p) : RaySystem (x : ℂ) σ θ (fun i s => dynRay (x : ℂ) (θ i) s) (fun i => (a i : ℂ)) :=
  exists_raySystem h.mem h.angle h.lands h.one_le h.rep

/-- The graph contains the pair of rays of each landing point. -/
lemma pair_subset (h : RealSystem x σ θ a p) (i : I) : ∃ φ, 0 < φ ∧ φ < 1 / 2 ∧ Lands (x : ℂ) φ (a i) ∧ pairSet x φ (a i) ⊆ sysGraph σ θ (x : ℂ) := by
  obtain ⟨φ, h0, h1, ⟨j, k, e, hj⟩, ⟨j', k', e', hj'⟩, -⟩ := h.half i
  refine ⟨φ, h0, h1, ?_, ?_⟩
  · rw [e, ← hj]; exact (h.lands j).add_int k
  · rw [h.system.graph_eq]
    rintro z (rfl | ⟨s, hs, rfl | rfl⟩)
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨j, Or.inr ⟨s, hs, by rw [e]; exact dynRay_add_int _ _ _ (by linarith)⟩⟩
    · exact ⟨j', Or.inr ⟨s, hs, by rw [e']; exact dynRay_add_int _ _ _ (by linarith)⟩⟩

/-- The graph meets the real line only at the landing points. -/
lemma real_mem_graph (h : RealSystem x σ θ a p) {t : ℝ} (ht : (t : ℂ) ∈ sysGraph σ θ (x : ℂ)) : ∃ i, t = a i := by
  rw [h.system.graph_eq] at ht
  obtain ⟨i, e | ⟨s, hs, e⟩⟩ := ht
  · exact ⟨i, Complex.ofReal_injective e⟩
  exfalso
  obtain ⟨φ, h0, h1, -, -, k, hk⟩ := h.half i
  have hsin : Real.sin (2 * π * φ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hs0 : (0 : ℝ) < s := by linarith
  refine (?_ : (dynRay (x : ℂ) (θ i) s).im ≠ 0) (by
    have e' : (t : ℂ) = dynRay (x : ℂ) (θ i) s := e
    rw [← e', Complex.ofReal_im])
  rcases hk with hk | hk
  · rw [hk, dynRay_add_int _ _ _ hs0]; exact dynRay_im_ne_zero (MLC.Quadratic.conj_real x) h.mem hs hsin
  · rw [hk, dynRay_add_int _ _ _ hs0]
    exact dynRay_im_ne_zero (MLC.Quadratic.conj_real x) h.mem hs (by rwa [mul_neg, Real.sin_neg, neg_ne_zero])

variable [Finite I]

lemma isOpen_compl (h : RealSystem x σ θ a p) : IsOpen (sysGraph σ θ (x : ℂ))ᶜ := by
  rw [h.system.graph_eq]; exact h.system.isClosed_sysSet.isOpen_compl

/-- **A landing point between two real points separates them.** -/
theorem not_mem_component (h : RealSystem x σ θ a p) {i : I} {t u : ℝ} (hb : Btw (a i) t u) :
    (u : ℂ) ∉ connectedComponentIn (sysGraph σ θ (x : ℂ))ᶜ t := by
  intro hmem
  obtain ⟨φ, h0, h1, hl, hsub⟩ := h.pair_subset i
  have hJ : JoinedIn (pairSet x φ (a i))ᶜ (t : ℂ) u := by
    have hpc : IsPathConnected (connectedComponentIn (sysGraph σ θ (x : ℂ))ᶜ t) :=
      h.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.1 ⟨⟨_, hmem⟩, isPreconnected_connectedComponentIn⟩
    exact (hpc.joinedIn _ (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩)) _ hmem).mono
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 hsub))
  rcases hb with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact real_pair_separation h.mem h0 h1 hl h2 h3 hJ
  · exact real_pair_separation h.mem h0 h1 hl h2 h3 hJ.symm

variable {ρ : ℝ}

/-- A piece of depth `1` is in one component of the complement of `Γ`, and of `-Γ`. -/
lemma piece_one_component (h : RealSystem x σ θ a p) (hρ : 0 < ρ) {z w : ℂ} (hw : w ∈ (h.system.base hρ).piece 1 z) :
    w ∈ connectedComponentIn (sysGraph σ θ (x : ℂ))ᶜ z ∧ -w ∈ connectedComponentIn (sysGraph σ θ (x : ℂ))ᶜ (-z) := by
  set B := h.system.base hρ with hB
  have hz : z ∈ B.piece 1 z := B.mem_piece_self (connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩)
  have hsub : ∀ y ∈ B.piece 1 z, y ∉ sysGraph σ θ (x : ℂ) ∧ -y ∉ sysGraph σ θ (x : ℂ) := fun y hy => by
    have h1 : fc (x : ℂ) y ∉ sysGraph σ θ (x : ℂ) := (B.piece_subset_domain 1 z hy).2
    exact ⟨fun h => h1 (B.inv y h), fun h => h1 (by have := B.inv (-y) h; rwa [fc_neg] at this)⟩
  constructor
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz (fun y hy => (hsub y hy).1) hw
  · exact (isPreconnected_connectedComponentIn.image (fun y : ℂ => -y) continuous_neg.continuousOn).subset_connectedComponentIn ⟨z, hz, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact (hsub y hy).2) ⟨w, hw, rfl⟩

/-- **Two real points with a point of `Γ ∪ -Γ` between them are in different pieces of depth `1`.** -/
theorem not_mem_piece_one (h : RealSystem x σ θ a p) (hρ : 0 < ρ) {i : I} {t u : ℝ} (hb : Btw (a i) t u ∨ Btw (-a i) t u) :
    (u : ℂ) ∉ (h.system.base hρ).piece 1 t := by
  intro hm
  obtain ⟨h1, h2⟩ := h.piece_one_component hρ hm
  rcases hb with hb | hb
  · exact h.not_mem_component hb h1
  · refine h.not_mem_component (i := i) (t := -t) (u := -u) ?_ (by push_cast; exact h2)
    rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- **The closure of a piece of depth `1` misses the rays**, if for every landing point `a i` some landing point is between `-t` and `-a i`. -/
theorem closure_piece_disjoint (h : RealSystem x σ θ a p) (hρ : 0 < ρ) {t : ℝ} (ht : ∀ i, ∃ j, Btw (a j) (-t) (-a i)) :
    closure ((h.system.base hρ).piece 1 (t : ℂ)) ∩ sysGraph σ θ (x : ℂ) = ∅ := by
  have S := h.system
  refine eq_empty_of_forall_notMem ?_
  rintro g ⟨hg, hgΓ⟩
  have hneg : ∀ v ∈ sysGraph σ θ (x : ℂ), -v ∈ (sysGraph σ θ (x : ℂ))ᶜ := fun v hv => S.neg_not_mem h.one_le h.per hv
  -- `-g` and `-a i` are in one component, for the landing point of the ray of `g`
  obtain ⟨i, h1⟩ : ∃ i, ((-a i : ℝ) : ℂ) ∈ connectedComponentIn (sysGraph σ θ (x : ℂ))ᶜ (-g) := by
    have hg' := hgΓ
    rw [S.graph_eq] at hg'
    obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hg'
    · refine ⟨i, ?_⟩
      have := mem_connectedComponentIn (hneg g hgΓ)
      rwa [show ((-a i : ℝ) : ℂ) = -g by rw [e]; push_cast; ring]
    · refine ⟨i, ?_⟩
      have hc := (continuousOn_closeAt (S.cont i) (S.lands i)).neg
      refine (isPreconnected_Ici.image _ hc).subset_connectedComponentIn ⟨s, mem_Ici.2 hs.le, by
        show -closeAt _ _ s = -g
        rw [closeAt_of_ne hs.ne', e]⟩ ?_ ⟨1, self_mem_Ici, by simp [closeAt]⟩
      rintro _ ⟨r, hr, rfl⟩
      refine hneg _ ?_
      rw [S.graph_eq]
      rcases (mem_Ici.1 hr).eq_or_lt with e' | h'
      · exact ⟨i, Or.inl (by simp [closeAt, ← e'])⟩
      · exact ⟨i, Or.inr ⟨r, h', closeAt_of_ne h'.ne'⟩⟩
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hg _ (h.isOpen_compl.connectedComponentIn.preimage continuous_neg)
    (mem_connectedComponentIn (hneg g hgΓ))
  have h3 := (h.piece_one_component hρ hv2).2
  rw [connectedComponentIn_eq hv1, ← connectedComponentIn_eq h3] at h1
  obtain ⟨j, hj⟩ := ht i
  exact h.not_mem_component hj (by push_cast at h1 ⊢; exact h1)

omit [Finite I] in
/-- At least two rays land at every landing point. -/
lemma two (h : RealSystem x σ θ a p) (i : I) : ∃ j, (a j : ℂ) = a i ∧ ∀ l : ℤ, θ j ≠ θ i + l := by
  -- the other ray of the pair
  obtain ⟨φ, p0, p1, ⟨j, k, e, hj⟩, ⟨j', k', e', hj'⟩, m, hm | hm⟩ := h.half i
  · refine ⟨j', by rw [hj'], fun l hl => ?_⟩
    have : (2 : ℝ) * φ = ((-(k' + l + m) : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (0 : ℝ) < ((-(k' + l + m) : ℤ) : ℝ) := by rw [← this]; linarith
    have h4 : ((-(k' + l + m) : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by rw [← this]; push_cast; linarith
    have h5 : (0 : ℤ) < -(k' + l + m) := by exact_mod_cast h3
    have h6 := Int.cast_lt.1 h4
    omega
  · refine ⟨j, by rw [hj], fun l hl => ?_⟩
    have : (2 : ℝ) * φ = ((k + l + m : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (0 : ℝ) < ((k + l + m : ℤ) : ℝ) := by rw [← this]; linarith
    have h4 : ((k + l + m : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by rw [← this]; push_cast; linarith
    have h5 : (0 : ℤ) < k + l + m := by exact_mod_cast h3
    have h6 := Int.cast_lt.1 h4
    omega

/-- **Lemma T from the order on the line**, and every cycle is repelling. Let the critical orbit of the real `x` miss the landing points; for `j ≥ 1` let a point of `Γ ∪ -Γ` be between
some `z_n` and `z_{n+j}`; and infinitely often let `z_j` be a point as in `closure_piece_disjoint`. -/
theorem parameterRealization_and_repelling [Nonempty I] (h : RealSystem x σ θ a p) (h0 : ∀ n i, rorb x n ≠ a i)
    (hf : ∀ j, 1 ≤ j → ∃ n i, Btw (a i) (rorb x n) (rorb x (n + j)) ∨ Btw (-a i) (rorb x n) (rorb x (n + j)))
    (hB : ∀ X, ∃ n, X ≤ n ∧ ∀ i, ∃ j, Btw (a j) (-rorb x n) (-a i)) :
    (∀ bud : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud)) ∧ AllCyclesRepelling (x : ℂ) := by
  have hy : ∀ N, (0 : ℂ) ∈ (h.system.base one_pos).domain N := fun N => by
    refine PuzzleBase.mem_domain_of_mem_K _ (zero_mem_K h.mem) fun hm => ?_
    rw [iterate_eq_rorb] at hm
    obtain ⟨i, hi⟩ := h.real_mem_graph hm
    exact h0 N i hi
  have htwo := h.two
  have hfin : ∀ j, 1 ≤ j → ∃ n, (fc (x : ℂ))^[j] 0 ∉ (h.system.base one_pos).piece n 0 := fun j hj => by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, i, hi⟩ := hf j hj
    refine h.not_mem_piece_one one_pos hi ?_
    set B := h.system.base one_pos
    have key : ∀ i n : ℕ, ∀ z w : ℂ, z ∈ B.domain (n + i) → w ∈ B.piece (n + i) z → (fc (x : ℂ))^[i] w ∈ B.piece n ((fc (x : ℂ))^[i] z) := by
      intro i
      induction i with
      | zero => exact fun n z w _ h => h
      | succ i ih =>
        intro n z w hz hw
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        refine ih n _ _ ?_ ?_
        · have : z ∈ B.domain (n + i + 1) := hz
          rwa [B.domain_succ] at this
        · rw [← B.image_piece_succ (n := n + i) hz]; exact ⟨w, hw, rfl⟩
    have := key n 1 0 _ (hy _) (hcon (1 + n))
    rwa [← Function.iterate_add_apply, iterate_eq_rorb, iterate_eq_rorb] at this
  have hgood : ¬ CriticalTrapped (h.system.base one_pos) := by
    rw [not_criticalTrapped_iff]
    intro X
    obtain ⟨n, hn, hb⟩ := hB X
    exact ⟨n, hn, by rw [iterate_eq_rorb]; exact h.closure_piece_disjoint one_pos hb⟩
  exact ⟨nonempty_parameterRealization_of_rays h.mem h.angle h.one_le h.per h.lands h.rep htwo one_pos hy hfin hgood,
    allCyclesRepelling_of_rays h.mem h.angle h.one_le h.per h.lands h.rep htwo one_pos hy hfin⟩

end RealSystem

end

end MLC.Quadratic

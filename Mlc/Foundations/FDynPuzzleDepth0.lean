import Mlc.Foundations.FDynPuzzleChild
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic

/-!
# The pieces of depth `0` are finitely many

Over a ray datum `d` (finitely many rays at the fixed point `α`) and a level `ρ > 0`, the pieces of
depth `0` are the components of `{G < ρ} ∖ Γ`. There are finitely many of them (at most as many as
the sectors cut by the rays, `|Θ|`), so the count of the depth-`0` pieces is no longer a hypothesis
of the shrinking theorems.

The proof has two halves.

* **Exterior.** The points with `0 < G < ρ` off `Γ` are the images by the inverse Böttcher
  coordinate `ψ` of the points `exp (2πiφ + s)`, `0 < s < ρ`, with `φ` not in `Θ + ℤ`. The reals off
  a finite set are covered by finitely many order-connected sets, and every such set cuts a
  connected *sector* `ψ (exp (2πiφ + s))`, `s ∈ (0, ρ)`, `φ` in the set, inside `{G < ρ} ∖ Γ`.
* **Interior.** Every component of `{G < ρ} ∖ Γ` meets the exterior `{G > 0}`: otherwise it lies in
  the filled Julia set `K`, which meets `Γ` only at `α`; a component of `{G < ρ} ∖ Γ` inside `K` is
  open, closed in `ℂ ∖ {α}`, and bounded, which is absurd.

A component meeting a sector contains it, and a sector lies in one component: the number of
components is at most the number of sectors.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-! ## Finitely many intervals cover the complement of a finite set -/

/-- The reals off a finite set are covered by finitely many order-connected sets off this set. -/
lemma exists_finite_ordConnected_cover (F : Finset ℝ) :
    ∃ 𝓘 : Set (Set ℝ), 𝓘.Finite ∧ (∀ I ∈ 𝓘, I.OrdConnected ∧ ∀ x ∈ I, x ∉ F) ∧
      ∀ x, x ∉ F → ∃ I ∈ 𝓘, x ∈ I := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨{univ}, by simp, ?_, fun x _ => ⟨univ, rfl, trivial⟩⟩
    intro I hI
    rw [mem_singleton_iff] at hI
    subst hI
    exact ⟨ordConnected_univ, fun x _ => by simp⟩
  | insert a F ha ih =>
    obtain ⟨𝓘, hfin, hI, hcov⟩ := ih
    refine ⟨(fun I => I ∩ Iio a) '' 𝓘 ∪ (fun I => I ∩ Ioi a) '' 𝓘,
      (hfin.image _).union (hfin.image _), ?_, ?_⟩
    · rintro I (⟨J, hJ, rfl⟩ | ⟨J, hJ, rfl⟩)
      · refine ⟨(hI J hJ).1.inter ordConnected_Iio, fun x hx => ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hx.2.ne, (hI J hJ).2 x hx.1⟩
      · refine ⟨(hI J hJ).1.inter ordConnected_Ioi, fun x hx => ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hx.2.ne', (hI J hJ).2 x hx.1⟩
    · intro x hx
      simp only [Finset.mem_insert, not_or] at hx
      obtain ⟨J, hJ, hxJ⟩ := hcov x hx.2
      rcases lt_or_gt_of_ne hx.1 with hlt | hgt
      · exact ⟨J ∩ Iio a, Or.inl ⟨J, hJ, rfl⟩, hxJ, hlt⟩
      · exact ⟨J ∩ Ioi a, Or.inr ⟨J, hJ, rfl⟩, hxJ, hgt⟩

/-! ## The rays and the filled Julia set -/

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- The point `exp (2πiφ + s)` of the exterior of the unit disc. -/
def rayPt (φ s : ℝ) : ℂ := Complex.exp (((2 * π * φ : ℝ) : ℂ) * I + (s : ℂ))

lemma rayPt_eq_exp (φ s : ℝ) : rayPt φ s = Complex.exp (((2 * π * φ : ℝ) : ℂ) * I + (s : ℂ)) := rfl

lemma norm_rayPt (φ s : ℝ) : ‖rayPt φ s‖ = Real.exp s := norm_exp_ray _ _

lemma one_lt_norm_rayPt {φ s : ℝ} (hs : 0 < s) : 1 < ‖rayPt φ s‖ := one_lt_norm_exp_ray hs

lemma continuous_rayPt : Continuous fun p : ℝ × ℝ => rayPt p.2 p.1 := by
  unfold rayPt
  fun_prop

/-- Changing the angle by the integer part does not change the point. -/
lemma rayPt_fract (φ s : ℝ) : rayPt (Int.fract φ) s = rayPt φ s := by
  unfold rayPt
  have : ((2 * π * φ : ℝ) : ℂ) * I + (s : ℂ) =
      ((2 * π * Int.fract φ : ℝ) : ℂ) * I + (s : ℂ) + (⌊φ⌋ : ℤ) * (2 * π * I) := by
    have hf : φ = Int.fract φ + ⌊φ⌋ := (Int.fract_add_floor φ).symm
    conv_lhs => rw [hf]
    push_cast
    ring
  rw [this, Complex.exp_add (((2 * π * Int.fract φ : ℝ) : ℂ) * I + (s : ℂ)),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma rayPt_add_int (θ : ℝ) (n : ℤ) (s : ℝ) : rayPt (θ + n) s = rayPt θ s := by
  unfold rayPt
  have : ((2 * π * (θ + n) : ℝ) : ℂ) * I + (s : ℂ) =
      ((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ) + (n : ℤ) * (2 * π * I) := by
    push_cast
    ring
  rw [this, Complex.exp_add (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ)),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Points of the exterior with the same `rayPt` differ by an integer angle. -/
lemma exists_int_of_rayPt_eq {φ θ s s' : ℝ} (h : rayPt φ s = rayPt θ s') :
    ∃ n : ℤ, φ = θ + n := by
  rw [rayPt_eq_exp, rayPt_eq_exp, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h2 : 2 * π * φ = 2 * π * θ + n * (2 * π) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have : 2 * π * (φ - θ - n) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 (by positivity)
  · linarith

/-- `α` is in the filled Julia set. -/
lemma RayData.alpha_mem_K (h : IsInvBottcher c ψ) (d : RayData c ψ) : d.α ∈ K c := by
  obtain ⟨θ, hθ⟩ := d.nonempty
  exact (green_function_eq_zero_iff_mem_K c _).1 (d.green_landing h hθ)

/-- The rays meet `K` only at `α`. -/
lemma RayData.Γ_inter_K (h : IsInvBottcher c ψ) (d : RayData c ψ) {z : ℂ} (hzΓ : z ∈ d.Γ) (hzK : z ∈ K c) : z = d.α := by
  rcases hzΓ with hz | hz
  · exact hz
  · simp only [mem_iUnion] at hz
    obtain ⟨θ, hθ, s, hs, rfl⟩ := hz
    rcases (mem_Ici.1 hs).eq_or_lt with rfl | hpos
    · simp [rayG_zero]
    · rw [rayG_of_ne _ _ _ hpos.ne'] at hzK
      exact absurd hzK (h.not_mem _ (one_lt_norm_exp_ray hpos))

/-- A point `ψ (exp (2πiφ + s))` of the rays has an angle in `Θ + ℤ`. -/
lemma RayData.angle_of_mem_Γ (h : IsInvBottcher c ψ) (d : RayData c ψ) {φ s : ℝ} (hs : 0 < s) (hz : ψ (rayPt φ s) ∈ d.Γ) :
    ∃ θ ∈ d.Θ, ∃ n : ℤ, φ = (θ : ℝ) + n := by
  have hnotK : ψ (rayPt φ s) ∉ K c := h.not_mem _ (one_lt_norm_rayPt hs)
  rcases hz with hz | hz
  · exact absurd (hz ▸ d.alpha_mem_K h) hnotK
  · simp only [mem_iUnion] at hz
    obtain ⟨θ, hθ, s', hs', hEq⟩ := hz
    rcases (mem_Ici.1 hs').eq_or_lt with rfl | hpos
    · exact absurd (by rw [rayG_zero] at hEq; exact hEq ▸ d.alpha_mem_K h) hnotK
    · rw [rayG_of_ne _ _ _ hpos.ne'] at hEq
      have h1 : rayPt φ s = rayPt (θ : ℝ) s' :=
        h.inj (one_lt_norm_rayPt hs) (one_lt_norm_rayPt hpos) hEq.symm
      obtain ⟨n, hn⟩ := exists_int_of_rayPt_eq h1
      exact ⟨θ, hθ, n, hn⟩

/-! ## Sectors -/

/-- The sector over a set `I` of angles: `ψ (exp (2πiφ + s))`, `0 < s < ρ`, `φ ∈ I`. -/
def sectorSet (ψ : ℂ → ℂ) (ρ : ℝ) (I : Set ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => ψ (rayPt p.2 p.1)) '' (Ioo 0 ρ ×ˢ I)

lemma isPreconnected_sectorSet (h : IsInvBottcher c ψ) {ρ : ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    IsPreconnected (sectorSet ψ ρ I) := by
  refine (isPreconnected_Ioo.prod hI.isPreconnected).image _ ?_
  refine h.diff.continuousOn.comp continuous_rayPt.continuousOn ?_
  rintro ⟨s, φ⟩ ⟨hs, -⟩
  exact one_lt_norm_rayPt hs.1

lemma sectorSet_subset (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} {I : Set ℝ}
    (hI : ∀ φ ∈ I, ∀ θ ∈ d.Θ, ∀ n : ℤ, φ ≠ (θ : ℝ) + n) :
    sectorSet ψ ρ I ⊆ {z | green_function c z < ρ} \ d.Γ := by
  rintro _ ⟨⟨s, φ⟩, ⟨hs, hφ⟩, rfl⟩
  refine ⟨?_, fun hz => ?_⟩
  · show green_function c (ψ (rayPt φ s)) < ρ
    rw [h.green _ (one_lt_norm_rayPt hs.1), norm_rayPt, Real.log_exp]
    exact hs.2
  · obtain ⟨θ, hθ, n, hn⟩ := d.angle_of_mem_Γ h hs.1 hz
    exact hI φ hφ θ hθ n hn

/-- The exterior part of `{G < ρ} ∖ Γ` is covered by finitely many sectors. -/
lemma exists_sector_cover (h : IsInvBottcher c ψ) (d : RayData c ψ) (ρ : ℝ) :
    ∃ 𝓘 : Set (Set ℝ), 𝓘.Finite ∧
      (∀ I ∈ 𝓘, I.OrdConnected ∧ ∀ φ ∈ I, ∀ θ ∈ d.Θ, ∀ n : ℤ, φ ≠ (θ : ℝ) + n) ∧
      ∀ z, 0 < green_function c z → green_function c z < ρ → z ∉ d.Γ →
        ∃ I ∈ 𝓘, z ∈ sectorSet ψ ρ I := by
  classical
  obtain ⟨𝓘₀, hfin, hI, hcov⟩ :=
    exists_finite_ordConnected_cover (d.Θ.image fun θ : ℚ => Int.fract (θ : ℝ))
  refine ⟨(fun I => I ∩ Ico 0 1) '' 𝓘₀, hfin.image _, ?_, ?_⟩
  · rintro _ ⟨I, hIm, rfl⟩
    refine ⟨(hI I hIm).1.inter ordConnected_Ico, fun φ hφ θ hθ n hn => ?_⟩
    have hfr : Int.fract φ = φ := Int.fract_eq_self.2 hφ.2
    have : φ = Int.fract (θ : ℝ) := by
      rw [← hfr, hn, Int.fract_add_intCast]
    exact (hI I hIm).2 φ hφ.1 (by
      rw [this]; exact Finset.mem_image.2 ⟨θ, hθ, rfl⟩)
  · intro z hpos hlt hzΓ
    have hzK : z ∉ K c := (green_function_pos_iff_not_mem_K c z).1 hpos
    obtain ⟨w, hw, rfl⟩ := h.surj z hzK
    have hs : green_function c (ψ w) = Real.log ‖w‖ := h.green w hw
    set s := Real.log ‖w‖ with hsdef
    have hspos : 0 < s := Real.log_pos hw
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0] at hw; simp at hw; linarith
    have hww : w = rayPt (Complex.arg w / (2 * π)) s := by
      rw [rayPt_eq_exp]
      have e1 : (((2 * π * (Complex.arg w / (2 * π)) : ℝ) : ℂ) * I + (s : ℂ)) = Complex.log w := by
        have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
        rw [Complex.log, hsdef]
        push_cast
        field_simp
        ring
      rw [e1, Complex.exp_log hw0]
    have hGlt : s < ρ := hs ▸ hlt
    set φ := Int.fract (Complex.arg w / (2 * π)) with hφdef
    have hwφ : w = rayPt φ s := by rw [hφdef, rayPt_fract]; exact hww
    have hφ : φ ∉ d.Θ.image (fun θ : ℚ => Int.fract (θ : ℝ)) := by
      intro hmem
      obtain ⟨θ, hθ, hθφ⟩ := Finset.mem_image.1 hmem
      apply hzΓ
      rw [hwφ, ← hθφ, rayPt_fract]
      refine Or.inr (mem_iUnion₂.2 ⟨θ, hθ, ⟨s, mem_Ici.2 hspos.le, ?_⟩⟩)
      rw [rayG_of_ne _ _ _ hspos.ne']
      rfl
    obtain ⟨I₀, hI₀, hφI₀⟩ := hcov φ hφ
    refine ⟨I₀ ∩ Ico 0 1, ⟨I₀, hI₀, rfl⟩, ⟨s, φ⟩, ⟨⟨hspos, hGlt⟩, hφI₀, ?_, ?_⟩, ?_⟩
    · exact Int.fract_nonneg _
    · exact Int.fract_lt_one _
    · show ψ (rayPt φ s) = ψ w
      rw [← hwφ]

/-! ## The pieces of depth `0` meet the exterior -/

/-- Every piece of depth `0` contains a point of positive potential. -/
lemma exists_pos_green_of_piece_zero (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) {x : ℂ} (hx : x ∈ (d.toBase h hρ).domain 0) :
    ∃ y ∈ (d.toBase h hρ).piece 0 x, 0 < green_function c y := by
  set B := d.toBase h hρ with hB
  by_contra hno
  push_neg at hno
  have hUK : ∀ y ∈ B.piece 0 x, y ∈ K c := fun y hy =>
    (green_function_eq_zero_iff_mem_K c y).1 (le_antisymm (hno y hy) (green_function_nonneg c y))
  have hxU : x ∈ B.piece 0 x := B.mem_piece_self hx
  -- `U` is closed in `ℂ ∖ {α}`
  have hclosed : closure (B.piece 0 x) ∩ {d.α}ᶜ ⊆ B.piece 0 x := by
    rintro z ⟨hzc, hzα⟩
    have hG0 : green_function c z = 0 := by
      have hcl : closure (B.piece 0 x) ⊆ {w | green_function c w = 0} :=
        closure_minimal (fun y hy => le_antisymm (hno y hy) (green_function_nonneg c y))
          (isClosed_eq (continuous_green_function c) continuous_const)
      exact hcl hzc
    have hzK : z ∈ K c := (green_function_eq_zero_iff_mem_K c z).1 hG0
    have hzΓ : z ∉ d.Γ := fun hz => hzα (d.Γ_inter_K h hz hzK)
    have hzD : z ∈ B.domain 0 := by
      rw [B.domain_zero]
      exact ⟨by show green_function c z < ρ; rw [hG0]; exact hρ, hzΓ⟩
    obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 hzc (B.piece 0 z) (B.isOpen_piece 0 z)
      (B.mem_piece_self hzD)
    have e1 := B.piece_eq_of_mem hu1
    have e2 := B.piece_eq_of_mem hu2
    rw [← e2, e1]
    exact B.mem_piece_self hzD
  -- a point of `U` other than `α`
  have hne : ({d.α}ᶜ ∩ B.piece 0 x).Nonempty := by
    by_cases hxα : x = d.α
    · have h1 : ∀ᶠ y in 𝓝[≠] d.α, y ∈ B.piece 0 x :=
        mem_nhdsWithin_of_mem_nhds
          ((B.isOpen_piece 0 x).mem_nhds (by rw [← hxα]; exact hxU))
      obtain ⟨y, hy1, hy2⟩ := (h1.and eventually_mem_nhdsWithin).exists
      exact ⟨y, hy2, hy1⟩
    · exact ⟨x, hxα, hxU⟩
  have hall := (isConnected_compl_singleton_of_one_lt_rank
    (by rw [rank_real_complex]; norm_num) d.α).isPreconnected.subset_of_closure_inter_subset
    (B.isOpen_piece 0 x) hne hclosed
  -- the plane minus `α` is bounded: absurd
  set t : ℝ := R c + 1 + ‖d.α‖ with ht
  have hRpos : 0 ≤ R c := by linarith [R_ge_two c]
  have htpos : 1 ≤ t := by rw [ht]; linarith [norm_nonneg d.α]
  have hnorm : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hne_α : (t : ℂ) ≠ d.α := fun he => by
    have := congrArg norm he
    rw [hnorm] at this
    rw [ht] at this
    linarith
  have hmem : (t : ℂ) ∈ K c := hUK _ (hall hne_α)
  have := norm_le_R_of_mem_K hmem
  rw [hnorm] at this
  linarith [norm_nonneg d.α]

/-! ## The finiteness -/

/-- **The pieces of depth `0` are finitely many** (stage S3, the count of the depth-`0` pieces).
Over a ray datum, the components of `{G < ρ} ∖ Γ` are finite in number: every one of them meets the
exterior, where the rays cut `{0 < G < ρ}` into finitely many connected sectors. -/
theorem puzzle_depth0_finite (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) :
    (Set.range fun x : (d.toBase h hρ).domain 0 => (d.toBase h hρ).piece 0 x).Finite := by
  set B := d.toBase h hρ with hB
  obtain ⟨𝓘, hfin, hI, hcov⟩ := exists_sector_cover h d (ψ := ψ) ρ
  have hsub : ∀ I ∈ 𝓘, sectorSet ψ ρ I ⊆ B.domain 0 := fun I hI' => by
    rw [B.domain_zero]
    exact sectorSet_subset h d (hI I hI').2
  -- the pieces of depth `0` through the points of one sector
  have hsingle : ∀ I ∈ 𝓘, {U | ∃ y ∈ sectorSet ψ ρ I, B.piece 0 y = U}.Subsingleton := by
    rintro I hI' _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    have hconn := isPreconnected_sectorSet h (ρ := ρ) (hI I hI').1
    have hss : sectorSet ψ ρ I ⊆ B.piece 0 y :=
      hconn.subset_connectedComponentIn hy (by simpa [B.domain_zero] using hsub I hI')
    exact (B.piece_eq_of_mem (hss hy')).symm
  refine (hfin.biUnion fun I hI' => (hsingle I hI').finite).subset ?_
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨y, hy, hypos⟩ := exists_pos_green_of_piece_zero h d hρ hx
  have hyD : y ∈ B.domain 0 := B.piece_subset_domain 0 x hy
  rw [B.domain_zero] at hyD
  obtain ⟨I, hI', hyI⟩ := hcov y hypos hyD.1 hyD.2
  simp only [mem_iUnion]
  exact ⟨I, hI', y, hyI, B.piece_eq_of_mem hy⟩

end

end MLC.Quadratic

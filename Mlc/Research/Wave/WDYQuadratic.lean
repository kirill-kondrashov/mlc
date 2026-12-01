import Mlc.Research.Wave.WDYPolyLike
import Mlc.FilledJuliaConnected

/-!
# The quadratic polynomial `f_c` as a quadratic-like map

For `R` above the escape radius `R c = max 2 (1 + ‖c‖)` of `Yoccoz.Quadratic.Complex.Basic` the map
`f_c(z) = z² + c` restricts to a quadratic-like map `f_c : U_R → V_R` with the disc
`V_R = B(0, R)` and `U_R = f_c⁻¹(V_R) = {z : ‖z² + c‖ < R}` (`quadraticLike`). This is level `0` of the
renormalization tower of `c` in the dictionary of the programme: the domain `U_R` is star-shaped about
the critical point, hence simply connected, and `f_c` has degree `2` on it with the multiplicity count
of `fiberMult`.

* **`quadraticLike c R hR`**: the quadratic-like structure. Its fields are proved: simple connectivity
  (star-shapedness, `Mathlib`'s `StarConvex.contractibleSpace`), compact closure inside `V_R`,
  properness and degree `2` (the fibre of `w` is `{±s}` with `s² = w - c`, two simple zeros, or `{0}`
  with a double zero for `w = c`).
* **Theorem `filled_quadraticLike`**: the filled Julia set of this quadratic-like map is exactly the
  filled Julia set `K c` of the repository (`MLC.Quadratic.K`), and `J c = frontier K` is its Julia
  set. So the repository's `K c` is the filled Julia set of a quadratic-like map in the sense of
  `WDYPolyLike`, and `isCompact_filled` is a second proof of `filled_julia_set_compact`.

Dropped: the choice of `R`. Different `R` give different quadratic-like restrictions of `f_c` with the
same filled Julia set but different moduli `mod(V_R ∖ K c)`; that the width of a level is the
supremum over such choices is part of the node `FD.3`, not of this module.
-/

namespace MLC.Research.WDY

open Set Filter Topology Metric MLC.Quadratic

noncomputable section

/-- The derivative of `f_c` is `2 z`. -/
theorem hasDerivAt_fc (c z : ℂ) : HasDerivAt (fc c) (2 * z) z :=
  ((hasDerivAt_pow 2 z).add_const c).congr_deriv (by simp)

theorem differentiable_fc (c : ℂ) : Differentiable ℂ (fc c) := fun z =>
  (hasDerivAt_fc c z).differentiableAt

theorem deriv_fc (c z : ℂ) : deriv (fc c) z = 2 * z := (hasDerivAt_fc c z).deriv

/-- The domain `U_R = f_c⁻¹(B(0, R))` of the canonical quadratic-like restriction. -/
def qlDom (c : ℂ) (R : ℝ) : Set ℂ := {z | ‖fc c z‖ < R}

section Basic

variable {c : ℂ} {R : ℝ}

theorem isOpen_qlDom (c : ℂ) (R : ℝ) : IsOpen (qlDom c R) :=
  isOpen_lt (continuous_fc c).norm continuous_const

theorem mem_qlDom {z : ℂ} : z ∈ qlDom c R ↔ ‖z ^ 2 + c‖ < R := Iff.rfl

theorem zero_mem_qlDom (h : ‖c‖ < R) : (0 : ℂ) ∈ qlDom c R := by
  simpa [qlDom, fc] using h

theorem qlDom_subset_ball (hR2 : 2 ≤ R) (hc : ‖c‖ < R) : qlDom c R ⊆ ball 0 R := by
  intro z hz
  rw [mem_ball_zero_iff]
  have h1 : ‖z‖ ^ 2 ≤ ‖z ^ 2 + c‖ + ‖c‖ := by
    have := norm_sub_le (z ^ 2 + c) c
    rw [add_sub_cancel_right, norm_pow] at this
    linarith
  have h2 : ‖z ^ 2 + c‖ < R := hz
  by_contra hzR
  push_neg at hzR
  nlinarith [norm_nonneg c, norm_nonneg z]

theorem norm_sq_le_of_mem_qlDom {z : ℂ} (hz : z ∈ qlDom c R) : ‖z‖ ^ 2 ≤ R + ‖c‖ := by
  have := norm_sub_le (z ^ 2 + c) c
  rw [add_sub_cancel_right, norm_pow] at this
  have h2 : ‖z ^ 2 + c‖ < R := hz
  linarith

/-- The domain `U_R` is star-shaped about the critical point `0`. -/
theorem starConvex_qlDom (hc : ‖c‖ < R) : StarConvex ℝ (0 : ℂ) (qlDom c R) := by
  intro y hy a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hy' : ‖y ^ 2 + c‖ < R := hy
  have heq : (b • y) ^ 2 + c = ((b ^ 2 : ℝ) : ℂ) * (y ^ 2 + c) + ((1 - b ^ 2 : ℝ) : ℂ) * c := by
    rw [Complex.real_smul]
    push_cast
    ring
  have hmem : a • (0 : ℂ) + b • y ∈ qlDom c R := by
    rw [smul_zero, zero_add]
    show ‖(b • y) ^ 2 + c‖ < R
    rw [heq]
    calc ‖((b ^ 2 : ℝ) : ℂ) * (y ^ 2 + c) + ((1 - b ^ 2 : ℝ) : ℂ) * c‖
        ≤ ‖((b ^ 2 : ℝ) : ℂ) * (y ^ 2 + c)‖ + ‖((1 - b ^ 2 : ℝ) : ℂ) * c‖ := norm_add_le _ _
      _ = b ^ 2 * ‖y ^ 2 + c‖ + (1 - b ^ 2) * ‖c‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
      _ < R := by
          have hb0 : 0 ≤ b ^ 2 := by positivity
          rcases eq_or_lt_of_le hb0 with h0 | hpos
          · rw [← h0]
            simpa using hc
          · nlinarith [mul_pos hpos (sub_pos.2 hy'), mul_nonneg (sub_nonneg.2 hb2) (sub_pos.2 hc).le]
  exact hmem

end Basic

/-! ### The structure -/

section Structure

variable (c : ℂ) (R : ℝ)

theorem closure_qlDom_subset (hR2 : 2 ≤ R) (hc : ‖c‖ < R) : closure (qlDom c R) ⊆ ball 0 R := by
  have hcl : closure (qlDom c R) ⊆ {z | ‖fc c z‖ ≤ R} :=
    closure_minimal (fun z hz => show ‖fc c z‖ ≤ R from le_of_lt hz)
      (isClosed_le (continuous_fc c).norm continuous_const)
  intro z hz
  have h1 : ‖z ^ 2 + c‖ ≤ R := hcl hz
  have h2 : ‖z‖ ^ 2 ≤ R + ‖c‖ := by
    have := norm_sub_le (z ^ 2 + c) c
    rw [add_sub_cancel_right, norm_pow] at this
    linarith
  rw [mem_ball_zero_iff]
  by_contra hzR
  push_neg at hzR
  nlinarith [norm_nonneg c, norm_nonneg z]

theorem isBounded_qlDom (hR2 : 2 ≤ R) (hc : ‖c‖ < R) : Bornology.IsBounded (qlDom c R) :=
  (isBounded_ball (x := (0 : ℂ)) (r := R)).subset (qlDom_subset_ball hR2 hc)

theorem isCompact_closure_qlDom (hR2 : 2 ≤ R) (hc : ‖c‖ < R) : IsCompact (closure (qlDom c R)) :=
  (isBounded_qlDom c R hR2 hc).isCompact_closure

/-- The preimage of a compact subset of `B(0, R)` is compact. -/
theorem proper_fc (hR2 : 2 ≤ R) (hc : ‖c‖ < R) {K : Set ℂ} (hK : K ⊆ ball 0 R) (hKc : IsCompact K) :
    IsCompact (qlDom c R ∩ fc c ⁻¹' K) := by
  have hsub : fc c ⁻¹' K ⊆ qlDom c R := fun z hz => by
    have := hK hz
    rwa [mem_ball_zero_iff] at this
  have heq : qlDom c R ∩ fc c ⁻¹' K = fc c ⁻¹' K := inter_eq_right.2 hsub
  rw [heq]
  refine Metric.isCompact_of_isClosed_isBounded (hKc.isClosed.preimage (continuous_fc c)) ?_
  exact (isBounded_qlDom c R hR2 hc).subset hsub

end Structure

/-! ### The degree of `f_c` -/

section Degree

variable (c : ℂ)

/-- The fibre of `f_c` over `w`, with the multiplicities. For `w = c` it is the double zero `0`. -/
theorem fiberMult_fc_critical_value (S : Set ℂ) (h0 : (0 : ℂ) ∈ S) :
    fiberMult (fc c) S c = 2 := by
  have hset : {z | z ∈ S ∧ fc c z = c} = {0} := by
    ext z
    simp only [mem_setOf_eq, mem_singleton_iff, fc]
    constructor
    · rintro ⟨-, hz⟩
      have : z ^ 2 = 0 := by linear_combination hz
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · rintro rfl
      exact ⟨h0, by simp⟩
  unfold fiberMult
  rw [hset, finsum_mem_singleton]
  have hf : (fun x => fc c x - c) = (· - (0 : ℂ)) ^ 2 := by
    funext x
    simp [fc]
  rw [hf, analyticOrderAt_centeredMonomial]
  rfl

/-- At a point `s ≠ 0` the zero of `f_c - f_c(s)` is simple. -/
theorem analyticOrderAt_fc_sub_eq_one {s : ℂ} (hs : s ≠ 0) :
    analyticOrderAt (fun x => fc c x - fc c s) s = 1 := by
  have hf : AnalyticAt ℂ (fc c) s := (differentiable_fc c).analyticAt s
  refine hf.analyticOrderAt_sub_eq_one_of_deriv_ne_zero ?_
  rw [deriv_fc]
  exact mul_ne_zero two_ne_zero hs

/-- A point other than the critical value has two simple preimages. -/
theorem fiberMult_fc_of_ne (S : Set ℂ) {w : ℂ} (hw : w ≠ c) (hS : ∀ z, fc c z = w → z ∈ S) :
    fiberMult (fc c) S w = 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) (two_pos : 0 < 2)
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hw
    have : w - c = 0 := by rw [← hs]; ring
    linear_combination this
  have hws : fc c s = w := by
    simp only [fc]
    linear_combination hs
  have hne : s ≠ -s := by
    intro h
    apply hs0
    have : (2 : ℂ) * s = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hset : {z | z ∈ S ∧ fc c z = w} = {s, -s} := by
    ext z
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨-, hz⟩
      have h2 : z ^ 2 = s ^ 2 := by simp only [fc] at hz; linear_combination hz - hs
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h2
    · rintro (rfl | rfl)
      · exact ⟨hS _ hws, hws⟩
      · have : fc c (-s) = w := by simp only [fc] at hws ⊢; rw [neg_sq]; exact hws
        exact ⟨hS _ this, this⟩
  unfold fiberMult
  rw [hset, finsum_mem_pair hne]
  have h1 : analyticOrderAt (fun x => fc c x - w) s = 1 := by
    rw [← hws]; exact analyticOrderAt_fc_sub_eq_one c hs0
  have h2 : analyticOrderAt (fun x => fc c x - w) (-s) = 1 := by
    have hws' : fc c (-s) = w := by simp only [fc] at hws ⊢; rw [neg_sq]; exact hws
    rw [← hws']; exact analyticOrderAt_fc_sub_eq_one c (neg_ne_zero.2 hs0)
  rw [h1, h2]
  norm_num

end Degree

/-! ### The quadratic-like map -/

/-- **The quadratic polynomial `f_c` as a quadratic-like map** `f_c : {‖z² + c‖ < R} → B(0, R)`,
for `R` above the escape radius `R c = max 2 (1 + ‖c‖)`. -/
def quadraticLike (c : ℂ) (R : ℝ) (hR : MLC.Quadratic.R c < R) : QuadraticLike :=
  have hR2 : 2 ≤ R := (R_ge_two c).trans hR.le
  have hc : ‖c‖ < R := by linarith [R_ge_one_plus_c c]
  { dom := qlDom c R
    cod := ball 0 R
    toFun := fc c
    isOpen_dom := isOpen_qlDom c R
    isOpen_cod := isOpen_ball
    simplyConnected_dom := by
      haveI := (starConvex_qlDom hc).contractibleSpace ⟨0, zero_mem_qlDom hc⟩
      infer_instance
    simplyConnected_cod := by
      haveI := (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, mem_ball_self (by linarith)⟩
      infer_instance
    isCompact_closure_dom := isCompact_closure_qlDom c R hR2 hc
    closure_dom_subset := closure_qlDom_subset c R hR2 hc
    differentiableOn := (differentiable_fc c).differentiableOn
    mapsTo := fun z hz => by rw [mem_ball_zero_iff]; exact hz
    proper := fun K hK hKc => proper_fc c R hR2 hc hK hKc
    degree_pos := two_pos
    degree := fun w hw => by
      by_cases hwc : w = c
      · subst hwc
        exact fiberMult_fc_critical_value w _ (zero_mem_qlDom hc)
      · refine fiberMult_fc_of_ne c _ hwc (fun z hz => ?_)
        have := hw
        rw [mem_ball_zero_iff] at this
        show ‖fc c z‖ < R
        rw [hz]
        exact this }

variable {c : ℂ} {R : ℝ} (hR : MLC.Quadratic.R c < R)

@[simp] theorem quadraticLike_dom : (quadraticLike c R hR).dom = qlDom c R := rfl

@[simp] theorem quadraticLike_cod : (quadraticLike c R hR).cod = ball 0 R := rfl

@[simp] theorem quadraticLike_toFun : (quadraticLike c R hR).toFun = fc c := rfl

/-- **The filled Julia set of the quadratic-like map `f_c : U_R → V_R` is `K c`.** -/
theorem filled_quadraticLike : (quadraticLike c R hR).filled = K c := by
  ext z
  rw [PolynomialLike.mem_filled_iff]
  constructor
  · intro h
    refine ⟨max R ‖z‖, fun n => ?_⟩
    cases n with
    | zero => exact le_max_right R ‖z‖
    | succ n =>
      have h1 : ‖fc c ((fc c)^[n] z)‖ < R := h n
      rw [orbit_succ]
      exact (le_of_lt h1).trans (le_max_left _ _)
  · intro hz n
    have h1 := (mem_filled_julia_iff_orbit_le_escape_radius c z).1 hz (n + 1)
    rw [orbit_succ] at h1
    exact lt_of_le_of_lt h1 hR

/-- **The critical points of `f_c^q`**: the derivative of `f_c^q` vanishes at `z` iff some point `f_c^j(z)`,
`j < q`, is the critical point `0` of `f_c`. A quadratic-like restriction of `f_c^q` whose domain contains
`0` and no other such point has a single critical point. -/
theorem deriv_iterate_fc_eq_zero_iff (c : ℂ) (q : ℕ) (z : ℂ) :
    deriv ((fc c)^[q]) z = 0 ↔ ∃ j < q, (fc c)^[j] z = 0 := by
  induction q generalizing z with
  | zero => simp
  | succ q ih =>
    have hcomp : (fc c)^[q + 1] = (fc c)^[q] ∘ fc c := Function.iterate_succ _ _
    rw [hcomp, deriv_comp z ((differentiable_fc c).iterate q).differentiableAt (differentiable_fc c z),
      deriv_fc, mul_eq_zero, ih (fc c z)]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j + 1, by omega, by rwa [Function.iterate_succ_apply]⟩
      · refine ⟨0, by omega, ?_⟩
        simpa using (mul_eq_zero.1 h).resolve_left two_ne_zero
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero =>
        right
        have hz : z = 0 := by simpa using h
        rw [hz]
        ring
      | succ j =>
        left
        exact ⟨j, by omega, by rwa [Function.iterate_succ_apply] at h⟩

end

end MLC.Research.WDY

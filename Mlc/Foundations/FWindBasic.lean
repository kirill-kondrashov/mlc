import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Continuous logarithms and the winding number of a loop

Let `γ : [0,1] → ℂ` be continuous and avoid a point `z`. Since `exp : ℂ → ℂ ∖ {0}` is a covering
map (`Complex.isCoveringMap_exp`), the path `γ - z` has a continuous logarithm `L`
(`exp ∘ L = γ - z`), obtained by path lifting (`IsCoveringMap.liftPath`); two such logarithms
differ by a constant in `2πiℤ`. We define

* `logChange γ z = L 1 - L 0`, the change of a continuous logarithm of `γ - z` along `γ`;
* `windingNumber γ z = (logChange γ z).im / 2π`, rounded to an integer.

This is the definition of the winding number (index) of a loop through lifts to the universal
cover, as in Fulton, *Algebraic topology*, §3, or Burckel, *An introduction to classical complex
analysis*, Ch. 4. For a loop (`γ 0 = γ 1`) the number `logChange γ z / 2πi` is an integer
(`logChange_eq_windingNumber`), so the rounding is only a normalization of the junk value for
non-closed paths.

Proved here:

* existence of continuous logarithms of nonvanishing maps on `I` and on `I × I`
  (`exists_continuous_log`, `exists_continuous_log_square`); uniqueness up to `2πiℤ` on
  preconnected spaces (`continuous_log_unique`);
* `logChange_eq_of_lift`: independence of the lift;
* `logChange_eq_windingNumber`: integrality for loops;
* `windingNumber_const`, `windingNumber_circleLoop`: constant loops have winding `0`, the circle
  `t ↦ c + R e^{2πint}` has winding `n` around `c`.
-/

open Complex Set Topology
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-! ## Continuous logarithms -/

/-- The exponential map as a map to the punctured plane. -/
def expPunctured : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨exp z, exp_ne_zero z⟩

/-- Two continuous logarithms of the same function on a preconnected space differ by a constant
in `2πiℤ`. -/
theorem continuous_log_unique {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {L₁ L₂ : X → ℂ} (h₁ : Continuous L₁) (h₂ : Continuous L₂) (h : ∀ x, exp (L₁ x) = exp (L₂ x)) :
    ∃ n : ℤ, ∀ x, L₁ x = L₂ x + n * (2 * π * I) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => (IsEmpty.false x).elim⟩
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (h x₀)
  refine ⟨n, fun x => ?_⟩
  have key : L₁ = fun x => L₂ x + n * (2 * π * I) := by
    refine isCoveringMap_exp.eq_of_comp_eq h₁ (h₂.add continuous_const) ?_ x₀ hn
    funext x
    simp only [Function.comp_apply, Subtype.mk.injEq]
    rw [h x, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  exact congrFun key x

/-- Every continuous nonvanishing function on `[0,1]` has a continuous logarithm. -/
theorem exists_continuous_log (γ : C(𝕀, ℂ)) (hγ : ∀ t, γ t ≠ 0) :
    ∃ L : C(𝕀, ℂ), ∀ t, exp (L t) = γ t := by
  let γ' : C(𝕀, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩
  have h0 : γ' 0 = expPunctured (log (γ 0)) := Subtype.ext (exp_log (hγ 0)).symm
  refine ⟨isCoveringMap_exp.liftPath γ' (log (γ 0)) h0, fun t => ?_⟩
  have := congrFun (isCoveringMap_exp.liftPath_lifts γ' (log (γ 0)) h0) t
  exact congrArg Subtype.val this

/-- Every continuous nonvanishing function on the square `[0,1] × [0,1]` has a continuous
logarithm (homotopy lifting through `exp`). -/
theorem exists_continuous_log_square (H : C(𝕀 × 𝕀, ℂ)) (hH : ∀ x, H x ≠ 0) :
    ∃ L : C(𝕀 × 𝕀, ℂ), ∀ x, exp (L x) = H x := by
  let H' : C(𝕀 × 𝕀, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨H x, hH x⟩, by fun_prop⟩
  obtain ⟨f, hf⟩ := exists_continuous_log ⟨fun s => H (0, s), by fun_prop⟩ (fun s => hH _)
  have H0 : ∀ s, H' (0, s) = expPunctured (f s) := fun s => Subtype.ext (hf s).symm
  refine ⟨isCoveringMap_exp.liftHomotopy H' f H0, fun x => ?_⟩
  have := congrFun (isCoveringMap_exp.liftHomotopy_lifts H' f H0) x
  exact congrArg Subtype.val this

/-! ## The change of logarithm and the winding number -/

/-- The map `t ↦ γ t - z`. -/
def subConst (γ : C(𝕀, ℂ)) (z : ℂ) : C(𝕀, ℂ) := ⟨fun t => γ t - z, by fun_prop⟩

@[simp] theorem subConst_apply (γ : C(𝕀, ℂ)) (z : ℂ) (t : 𝕀) : subConst γ z t = γ t - z := rfl

open scoped Classical in
/-- The change `L 1 - L 0` of a continuous logarithm `L` of `γ - z` along `γ` (junk value `0` if
`γ` meets `z`). Its imaginary part is the change of argument of `γ` around `z`. -/
def logChange (γ : C(𝕀, ℂ)) (z : ℂ) : ℂ :=
  if h : ∀ t, γ t ≠ z then
    let L := Classical.choose
      (exists_continuous_log (subConst γ z) (fun t => sub_ne_zero.mpr (h t)))
    L 1 - L 0
  else 0

/-- The change of logarithm is computed by any continuous logarithm. -/
theorem logChange_eq_of_lift (γ : C(𝕀, ℂ)) (z : ℂ) {L : 𝕀 → ℂ} (hL : Continuous L)
    (h : ∀ t, exp (L t) = γ t - z) : logChange γ z = L 1 - L 0 := by
  have hz : ∀ t, γ t ≠ z := fun t ht => exp_ne_zero (L t) (by rw [h t, ht, sub_self])
  rw [logChange, dite_eq_left hz]
  set L' := Classical.choose
    (exists_continuous_log (subConst γ z) (fun t => sub_ne_zero.mpr (hz t)))
  have hL' := Classical.choose_spec
    (exists_continuous_log (subConst γ z) (fun t => sub_ne_zero.mpr (hz t)))
  obtain ⟨n, hn⟩ := continuous_log_unique L'.continuous hL (fun t => by
    rw [hL' t, h t]; rfl)
  simp only [hn]
  ring

/-- Existence of a continuous logarithm of `γ - z` when `γ` avoids `z`. -/
theorem exists_lift (γ : C(𝕀, ℂ)) {z : ℂ} (hz : ∀ t, γ t ≠ z) :
    ∃ L : C(𝕀, ℂ), ∀ t, exp (L t) = γ t - z :=
  exists_continuous_log (subConst γ z) (fun t => sub_ne_zero.mpr (hz t))

/-- `exp (logChange γ z) = (γ 1 - z) / (γ 0 - z)`. -/
theorem exp_logChange (γ : C(𝕀, ℂ)) {z : ℂ} (hz : ∀ t, γ t ≠ z) :
    exp (logChange γ z) = (γ 1 - z) / (γ 0 - z) := by
  obtain ⟨L, hL⟩ := exists_lift γ hz
  rw [logChange_eq_of_lift γ z L.continuous hL, exp_sub, hL, hL]

/-- The winding number (index) of `γ` around `z`: `logChange γ z / 2πi`, an integer for loops,
normalized by rounding the change of argument divided by `2π`. -/
def windingNumber (γ : C(𝕀, ℂ)) (z : ℂ) : ℤ := round ((logChange γ z).im / (2 * π))

/-- For a loop, `logChange γ z = 2πi · windingNumber γ z`: the winding number is an integer. -/
theorem logChange_eq_windingNumber (γ : C(𝕀, ℂ)) {z : ℂ} (hz : ∀ t, γ t ≠ z)
    (hloop : γ 0 = γ 1) : logChange γ z = windingNumber γ z * (2 * π * I) := by
  obtain ⟨L, hL⟩ := exists_lift γ hz
  have hc := logChange_eq_of_lift γ z L.continuous hL
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (show exp (L 1) = exp (L 0) by
    rw [hL, hL, hloop])
  have h1 : logChange γ z = n * (2 * π * I) := by rw [hc, hn]; ring
  have h2 : windingNumber γ z = n := by
    rw [windingNumber, h1]
    have : ((n : ℂ) * (2 * π * I)).im = n * (2 * π) := by simp
    rw [this, mul_div_assoc, div_self (by positivity), mul_one, round_intCast]
  rw [h1, h2]

/-- Characterization of the winding number of a loop by any continuous logarithm. -/
theorem windingNumber_eq_of_lift (γ : C(𝕀, ℂ)) (z : ℂ) {L : 𝕀 → ℂ} (hL : Continuous L)
    (h : ∀ t, exp (L t) = γ t - z) (n : ℤ) (hn : L 1 - L 0 = n * (2 * π * I)) :
    windingNumber γ z = n := by
  rw [windingNumber, logChange_eq_of_lift γ z hL h, hn]
  have : ((n : ℂ) * (2 * π * I)).im = n * (2 * π) := by simp
  rw [this, mul_div_assoc, div_self (by positivity), mul_one, round_intCast]

/-- Two loops whose changes of logarithm agree have the same winding number. -/
theorem windingNumber_eq_of_logChange_eq {γ₁ γ₂ : C(𝕀, ℂ)} {z₁ z₂ : ℂ}
    (h : logChange γ₁ z₁ = logChange γ₂ z₂) : windingNumber γ₁ z₁ = windingNumber γ₂ z₂ := by
  simp only [windingNumber, h]

/-- The winding number is determined by the change of logarithm: if `logChange = 2πi n` then
the winding number is `n`. -/
theorem windingNumber_eq_of_logChange (γ : C(𝕀, ℂ)) (z : ℂ) (n : ℤ)
    (h : logChange γ z = n * (2 * π * I)) : windingNumber γ z = n := by
  rw [windingNumber, h]
  have : ((n : ℂ) * (2 * π * I)).im = n * (2 * π) := by simp
  rw [this, mul_div_assoc, div_self (by positivity), mul_one, round_intCast]

/-! ## Basic examples -/

/-- A constant path has change of logarithm `0` around any point it avoids. -/
theorem logChange_const (w z : ℂ) (h : w ≠ z) : logChange (ContinuousMap.const 𝕀 w) z = 0 := by
  rw [logChange_eq_of_lift _ z (L := fun _ => log (w - z)) continuous_const
    (fun t => by simp [exp_log (sub_ne_zero.mpr h)])]
  ring

/-- A constant loop has winding number `0` (around every point). -/
@[simp] theorem windingNumber_const (w z : ℂ) : windingNumber (ContinuousMap.const 𝕀 w) z = 0 := by
  by_cases h : w = z
  · rw [windingNumber, logChange, dite_eq_right (by simp [h])]; simp
  · exact windingNumber_eq_of_logChange _ _ 0 (by rw [logChange_const w z h]; simp)

/-- The circle `t ↦ c + R e^{2πint}` traversed `n` times, as a loop parametrized by `[0,1]`. -/
def circleLoop (c : ℂ) (R : ℝ) (n : ℤ) : C(𝕀, ℂ) :=
  ⟨fun t => circleMap c R (2 * π * n * t), by unfold circleMap; fun_prop⟩

theorem circleLoop_apply (c : ℂ) (R : ℝ) (n : ℤ) (t : 𝕀) :
    circleLoop c R n t = c + R * exp ((2 * π * n * t : ℝ) * I) := rfl

theorem circleLoop_zero (c : ℂ) (R : ℝ) (n : ℤ) : circleLoop c R n 0 = c + R := by
  simp [circleLoop_apply]

theorem circleLoop_one (c : ℂ) (R : ℝ) (n : ℤ) : circleLoop c R n 1 = c + R := by
  rw [circleLoop_apply]
  have : exp (((2 * π * n * ((1 : 𝕀) : ℝ) : ℝ) : ℂ) * I) = 1 := by
    rw [exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩
  rw [this, mul_one]

theorem norm_circleLoop_sub (c : ℂ) (R : ℝ) (n : ℤ) (t : 𝕀) :
    ‖circleLoop c R n t - c‖ = |R| := by
  rw [circleLoop_apply, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- The circle `t ↦ c + R e^{2πint}` (`R ≠ 0`) has winding number `n` around its centre. -/
theorem windingNumber_circleLoop (c : ℂ) {R : ℝ} (hR : R ≠ 0) (n : ℤ) :
    windingNumber (circleLoop c R n) c = n := by
  refine windingNumber_eq_of_lift _ c (L := fun t => log R + (2 * π * n * t : ℝ) * I)
    (by fun_prop) (fun t => ?_) n ?_
  · rw [circleLoop_apply, add_sub_cancel_left, exp_add, exp_log (by exact_mod_cast hR)]
  · simp only [Set.Icc.coe_one, Set.Icc.coe_zero]; push_cast; ring

end MLC.Foundations.Wind

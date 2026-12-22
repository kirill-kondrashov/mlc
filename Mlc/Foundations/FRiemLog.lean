import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Holomorphic logarithms and square roots on simply connected domains

Let `U ⊆ ℂ` be open and simply connected (Mathlib's `IsSimplyConnected U`: the subtype `U` is a
`SimplyConnectedSpace`). Every zero-free holomorphic function `g` on `U` has a holomorphic
logarithm (`exists_log_of_isSimplyConnected`) and a holomorphic square root
(`exists_sqrt_of_isSimplyConnected`); Ahlfors, *Complex Analysis*, §4.4.4; Conway VIII.2.2.

Proof: `exp : ℂ → ℂ ∖ {0}` is a covering map (`Complex.isCoveringMapOn_exp`), so the continuous map
`g : U → ℂ ∖ {0}` lifts to a continuous `h : U → ℂ` with `exp ∘ h = g`
(`IsCoveringMapOn.existsUnique_continuousMap_lifts`; `U` is locally path connected as an open
subset of `ℂ`). A continuous logarithm is holomorphic: near `z₀` it differs from the holomorphic
branch `h z₀ + log (g z / g z₀)` by a continuous function with values in `2πiℤ` that vanishes at
`z₀`, hence vanishes near `z₀` (`differentiableAt_of_exp_eq`).

We also introduce `HasSqrtProperty U` (every zero-free holomorphic function on `U` has a
holomorphic square root), the hypothesis that Koebe's proof of the Riemann mapping theorem uses,
and prove it for simply connected open sets, convex open sets, discs and the plane.
-/

open Set Filter Topology Metric Complex

namespace MLC.Foundations.Riem

/-- A complex number with `exp w = 1` and `‖w‖ < 2π` is zero. -/
theorem eq_zero_of_exp_eq_one_of_norm_lt {w : ℂ} (h : exp w = 1) (hw : ‖w‖ < 2 * Real.pi) :
    w = 0 := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.mp h
  by_cases hn : n = 0
  · simp [hn]
  exfalso
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have h2 : ‖(n : ℂ) * (2 * Real.pi * I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast]
    simp [abs_of_pos Real.pi_pos]
  rw [h2] at hw
  nlinarith [Real.pi_pos]

/-- A logarithm of a holomorphic function that is continuous at a point is complex differentiable
there. -/
theorem differentiableAt_of_exp_eq {g h : ℂ → ℂ} {z₀ : ℂ} (hg : DifferentiableAt ℂ g z₀)
    (hg0 : g z₀ ≠ 0) (hh : ContinuousAt h z₀) (hexp : ∀ᶠ z in 𝓝 z₀, exp (h z) = g z) :
    DifferentiableAt ℂ h z₀ := by
  set L : ℂ → ℂ := fun z => h z₀ + log (g z / g z₀) with hL
  have hslit : g z₀ / g z₀ ∈ slitPlane := by rw [div_self hg0]; exact one_mem_slitPlane
  have hLd : DifferentiableAt ℂ L z₀ :=
    (differentiableAt_const _).add ((hg.div_const _).clog hslit)
  have hgc : ContinuousAt (fun z => log (g z / g z₀)) z₀ :=
    ((hg.div_const _).clog hslit).continuousAt
  have hdc : ContinuousAt (fun z => h z - L z) z₀ := hh.sub (continuousAt_const.add hgc)
  have hd0 : h z₀ - L z₀ = 0 := by simp [hL, div_self hg0]
  have hsmall : ∀ᶠ z in 𝓝 z₀, ‖h z - L z‖ < 2 * Real.pi := by
    have := hdc.norm.eventually (gt_mem_nhds (a := 2 * Real.pi) (b := ‖h z₀ - L z₀‖)
      (by rw [hd0, norm_zero]; linarith [Real.pi_pos]))
    exact this
  have hne : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have heq : h =ᶠ[𝓝 z₀] L := by
    filter_upwards [hsmall, hne, hexp] with z hz hgz hez
    have hez₀ : exp (h z₀) = g z₀ := hexp.self_of_nhds
    have h1 : exp (h z - L z) = 1 := by
      have hq : g z / g z₀ ≠ 0 := div_ne_zero hgz hg0
      rw [Complex.exp_sub, hL]
      simp only
      rw [Complex.exp_add, Complex.exp_log hq, hez, hez₀]
      field_simp
    exact sub_eq_zero.mp (eq_zero_of_exp_eq_one_of_norm_lt h1 hz)
  exact hLd.congr_of_eventuallyEq heq

/-- **Holomorphic logarithms on simply connected domains.** A zero-free holomorphic function on a
simply connected open set `U ⊆ ℂ` is `exp ∘ h` for a function `h` holomorphic on `U`. -/
theorem exists_log_of_isSimplyConnected {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hg0 : ∀ z ∈ U, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ ∀ z ∈ U, exp (h z) = g z := by
  have : SimplyConnectedSpace U := hsc
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨a₀⟩ : Nonempty U := inferInstance
  let f : C(U, ℂ) := ⟨U.domRestrict g, hg.continuousOn.domRestrict⟩
  have he : exp (log (g a₀)) = f a₀ := Complex.exp_log (hg0 a₀ a₀.2)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f he
    (fun a => hg0 a a.2)
  classical
  set h : ℂ → ℂ := fun z => if hz : z ∈ U then F ⟨z, hz⟩ else 0 with hh
  have hexp : ∀ z ∈ U, exp (h z) = g z := by
    intro z hz
    have := congrFun hF ⟨z, hz⟩
    have e1 : h z = F ⟨z, hz⟩ := by simp [hh, hz]
    rw [e1]; exact this
  have hcont : ContinuousOn h U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext z
    simp [hh, z.2]
  refine ⟨h, fun z hz => ?_, hexp⟩
  refine (differentiableAt_of_exp_eq (hg.differentiableAt (hU.mem_nhds hz)) (hg0 z hz)
    (hcont.continuousAt (hU.mem_nhds hz)) ?_).differentiableWithinAt
  filter_upwards [hU.mem_nhds hz] with w hw using hexp w hw

/-- **Holomorphic square roots on simply connected domains.** -/
theorem exists_sqrt_of_isSimplyConnected {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hg0 : ∀ z ∈ U, g z ≠ 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, q z ^ 2 = g z := by
  obtain ⟨h, hd, hexp⟩ := exists_log_of_isSimplyConnected hU hsc hg hg0
  refine ⟨fun z => exp (h z / 2), (hd.div_const 2).cexp, fun z hz => ?_⟩
  rw [← Complex.exp_nat_mul, ← hexp z hz]
  congr 1
  push_cast
  ring

/-- `U` has the *square root property* if every zero-free holomorphic function on `U` has a
holomorphic square root on `U`. This is the only topological input of Koebe's proof of the Riemann
mapping theorem (Rudin, *Real and Complex Analysis*, Thm. 13.11 (h) and 14.8). -/
def HasSqrtProperty (U : Set ℂ) : Prop :=
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → (∀ z ∈ U, g z ≠ 0) →
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, q z ^ 2 = g z

theorem hasSqrtProperty_of_isSimplyConnected {U : Set ℂ} (hU : IsOpen U)
    (hsc : IsSimplyConnected U) : HasSqrtProperty U :=
  fun _ hg hg0 => exists_sqrt_of_isSimplyConnected hU hsc hg hg0

/-- A nonempty convex set is simply connected (it is contractible). -/
theorem isSimplyConnected_of_convex {U : Set ℂ} (hc : Convex ℝ U) (hne : U.Nonempty) :
    IsSimplyConnected U := by
  have := hc.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible U

theorem hasSqrtProperty_empty : HasSqrtProperty ∅ :=
  fun _ _ _ => ⟨0, differentiableOn_empty, fun _ h => h.elim⟩

/-- Convex open sets have the square root property. -/
theorem hasSqrtProperty_of_convex {U : Set ℂ} (hc : Convex ℝ U) (hU : IsOpen U) :
    HasSqrtProperty U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact hasSqrtProperty_empty
  · exact hasSqrtProperty_of_isSimplyConnected hU (isSimplyConnected_of_convex hc hne)

/-- Discs have the square root property. -/
theorem hasSqrtProperty_ball (c : ℂ) (r : ℝ) : HasSqrtProperty (ball c r) :=
  hasSqrtProperty_of_convex (convex_ball c r) isOpen_ball

/-- The plane has the square root property. -/
theorem hasSqrtProperty_univ : HasSqrtProperty (univ : Set ℂ) :=
  hasSqrtProperty_of_convex convex_univ isOpen_univ

end MLC.Foundations.Riem

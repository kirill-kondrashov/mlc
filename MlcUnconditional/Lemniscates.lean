import MlcUnconditional.RayRings
import MlcUnconditional.CoveringLemma

/-!
# Rings between lemniscates in the parameter plane

A criterion for local connectivity at a parameter that speaks about the level sets of holomorphic functions of the parameter, and not about the dynamical plane. The rings are the preimages of the round ring `ρ < |w| < 8 ρ` under such a function, and the constant is its degree there.

* `lemniscate U G R c`: the component of `{x ∈ U : |G x| < R}` that contains `c`, for a function `G` that is holomorphic on the open set `U`.
* `exists_ring_fun`: if `G` takes every value at most `d` times on `Ω = lemniscate U G (8 ρ) c`, and `cl Ω` is a compact subset of `U`, some function is `1` where `|G| ≤ ρ` on `Ω`, `0` off `Ω`, and has energy `≤ d E`, with an absolute constant `E`.
* **`locallyConnectedAt_of_lemniscates`**: if such sets `Ω_n` are nested, `cl Ω_{n+1} ⊆ {|G_n| ≤ ρ_n} ∩ Ω_n`, contain copies at `c`, and the degrees `d_n` have `∑ 1/d_n = ∞`, then `M` is locally connected at `c`. So bounded degrees are enough, and no transfer from the dynamical to the parameter plane is needed.

**Which functions.** The first candidate was `G_q(x) = f_x^q(0) · (f_x^{q-1})'(x)`, the critical value of `f_x^q` in the coordinate in which this map is `w ↦ w² + …`. It does not work: `scripts/lemniscates.py` finds that the component of `{|G_q| < 16}` at `c` has the full degree `2^q - 1` of the polynomial for `q ≤ 4`. The reason: `(f_x^{q-1})'(x)` is small in the hyperbolic
components, so `|G_q|` is small there, and these components join the copy to the rest of `M`. A good function has to be large on a curve that crosses the main component of the copy before; so it can be holomorphic only in a part of the plane, and this is why `U` is in the statement. No such functions are given here.

Nothing of the external project is imported.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

open Quadratic

noncomputable section

/-- The component of `{|G| < R}` in `U` at `c`. -/
def lemniscate (U : Set ℂ) (G : ℂ → ℂ) (R : ℝ) (c : ℂ) : Set ℂ := connectedComponentIn {x | x ∈ U ∧ ‖G x‖ < R} c

variable {U : Set ℂ} {G : ℂ → ℂ} {R ρ : ℝ} {c : ℂ}

lemma isOpen_sublevel (hU : IsOpen U) (hG : ContinuousOn G U) : IsOpen {x | x ∈ U ∧ ‖G x‖ < R} := hG.norm.isOpen_inter_preimage hU isOpen_Iio

lemma isOpen_lemniscate (hU : IsOpen U) (hG : ContinuousOn G U) : IsOpen (lemniscate U G R c) := (isOpen_sublevel hU hG).connectedComponentIn

/-- **The ring function of a lemniscate.** -/
theorem exists_ring_fun : ∃ E > 0, ∀ (U : Set ℂ) (G : ℂ → ℂ) (ρ : ℝ) (c : ℂ) (d : ℕ), IsOpen U → DifferentiableOn ℂ G U → 0 < ρ → Bornology.IsBounded (lemniscate U G (8 * ρ) c) → closure (lemniscate U G (8 * ρ) c) ⊆ U →
    (∀ w : ℂ, {x | x ∈ lemniscate U G (8 * ρ) c ∧ G x = w}.encard ≤ d) →
    ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x ∈ lemniscate U G (8 * ρ) c, ‖G x‖ ≤ ρ → u x = 1) ∧ (∀ x ∉ lemniscate U G (8 * ρ) c, u x = 0) ∧ ∫ x, ‖fderiv ℝ u x‖ ^ 2 ≤ d * E := by
  obtain ⟨E, hE, hB⟩ := exists_scaled_bump
  refine ⟨E, hE, fun U G ρ c d hU hG hρ hbd hcl hd => ?_⟩
  set Ω := lemniscate U G (8 * ρ) c with hΩ
  have hO : IsOpen {x | x ∈ U ∧ ‖G x‖ < 8 * ρ} := isOpen_sublevel hU hG.continuousOn
  have hΩo : IsOpen Ω := isOpen_lemniscate hU hG.continuousOn
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := hB 0 (8 * ρ) (by positivity)
  have hws : tsupport w ⊆ closedBall 0 (4 * ρ) := closure_minimal (fun z hz => by
    by_contra h
    exact hz (w4 z fun h' => h (ball_subset_closedBall (by rwa [show 8 * ρ / 2 = 4 * ρ by ring] at h')))) isClosed_closedBall
  -- the preimage of the support in `Ω` is compact
  have hK : IsCompact (Ω ∩ G ⁻¹' tsupport w) := by
    have e : Ω ∩ G ⁻¹' tsupport w = closure Ω ∩ G ⁻¹' tsupport w := by
      refine Subset.antisymm (inter_subset_inter_left _ subset_closure) fun x ⟨hx, hxw⟩ => ⟨by_contra fun hxΩ => ?_, hxw⟩
      refine frontier_component_disjoint hO (x := x) (y := c) (by rw [hO.connectedComponentIn.frontier_eq]; exact ⟨hx, hxΩ⟩) ?_
      have := mem_closedBall_zero_iff.1 (hws hxw)
      exact ⟨hcl hx, by linarith⟩
    rw [e]
    exact hbd.isCompact_closure.of_isClosed_subset ((hG.continuousOn.mono hcl).preimage_isClosed_of_isClosed isClosed_closure (isClosed_tsupport w)) inter_subset_left
  have hGΩ : DifferentiableOn ℂ G Ω := hG.mono (subset_closure.trans hcl)
  have hsm := Covering.contDiff_pull hΩo hGΩ w1 hK
  have hcs : HasCompactSupport (Covering.pull Ω G w) := hK.of_isClosed_subset (isClosed_tsupport _) (Covering.tsupport_pull_subset hK)
  have hoff : ∀ x ∉ Ω, Covering.pull Ω G w x = 0 := fun x hx => indicator_of_notMem hx _
  refine ⟨Covering.pull Ω G w, hsm, fun x => ?_, fun x hx hxρ => ?_, hoff, ?_⟩
  · by_cases hx : x ∈ Ω
    · rw [Covering.pull_of_mem hx]; exact w2 _
    · rw [hoff x hx]
  · rw [Covering.pull_of_mem hx]
    exact w3 _ (mem_closedBall_zero_iff.2 (by linarith))
  · have hwc : HasCompactSupport w := (isCompact_closedBall (0 : ℂ) (4 * ρ)).of_isClosed_subset (isClosed_tsupport w) hws
    have h1 := Covering.energy_pull_le hΩo hGΩ w1 hK hd
    have e : ∀ {v : ℂ → ℝ}, ContDiff ℝ 1 v → HasCompactSupport v → Covering.energy v = ENNReal.ofReal (∫ x, ‖fderiv ℝ v x‖ ^ 2) := fun hv hc =>
      (ofReal_integral_eq_lintegral_ofReal (Covering.integrable_energy hv hc) (Eventually.of_forall fun _ => sq_nonneg _)).symm
    rw [e hsm hcs, e w1 hwc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left w5 (by positivity))

/-- **Nested lemniscates of bounded degree around copies give local connectivity.** -/
theorem locallyConnectedAt_of_lemniscates {c : ℂ} (hc : c ∈ MandelbrotSet) {U : ℕ → Set ℂ} (hU : ∀ n, IsOpen (U n)) {G : ℕ → ℂ → ℂ} (hG : ∀ n, DifferentiableOn ℂ (G n) (U n)) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) {d : ℕ → ℕ}
    (hcG : ∀ n, c ∈ U n ∧ ‖G n c‖ < 8 * ρ n) (hbd : ∀ n, Bornology.IsBounded (lemniscate (U n) (G n) (8 * ρ n) c)) (hcl : ∀ n, closure (lemniscate (U n) (G n) (8 * ρ n) c) ⊆ U n)
    (hd : ∀ n, ∀ w : ℂ, {x | x ∈ lemniscate (U n) (G n) (8 * ρ n) c ∧ G n x = w}.encard ≤ d n)
    (hnest : ∀ n, ∀ x ∈ closure (lemniscate (U (n + 1)) (G (n + 1)) (8 * ρ (n + 1)) c), x ∈ lemniscate (U n) (G n) (8 * ρ n) c ∧ ‖G n x‖ ≤ ρ n)
    (hcopy : ∀ n, ∃ (q : ℕ) (C : RayCopy c q), C.carrier ⊆ lemniscate (U n) (G n) (8 * ρ n) c) (hdiv : ¬ Summable fun n => 1 / (d n : ℝ)) : Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  obtain ⟨E, hE, h⟩ := exists_ring_fun
  choose u u1 u2 u3 u4 u5 using fun n => h (U n) (G n) (ρ n) c (d n) (hU n) (hG n) (hρ n) (hbd n) (hcl n) (hd n)
  have hcm : ∀ n, c ∈ lemniscate (U n) (G n) (8 * ρ n) c := fun n => mem_connectedComponentIn (hcG n)
  have hd0 : ∀ n, 0 < d n := fun n => by
    have h1 : {x | x ∈ lemniscate (U n) (G n) (8 * ρ n) c ∧ G n x = G n c}.Nonempty := ⟨c, hcm n, rfl⟩
    have h2 : (1 : ℕ∞) ≤ d n := (one_le_encard_iff_nonempty.2 h1).trans (hd n (G n c))
    exact_mod_cast h2
  refine locallyConnectedAt_of_nested hc (P := fun n => lemniscate (U n) (G n) (8 * ρ n) c) (fun n => isOpen_lemniscate (hU n) (hG n).continuousOn) (fun n => (hbd n).isCompact_closure) (fun n => isPreconnected_connectedComponentIn)
    (fun n x hx => (hnest n x hx).1) hcm (fun n => (hcopy n).imp fun q ⟨C, hC⟩ => ⟨C, hC.trans subset_closure⟩) (u := u) (E := fun n => d n * E)
    (fun n => ⟨u1 n, u2 n, fun x hx => u3 n x (hnest n x hx).1 (hnest n x hx).2, u4 n, mul_pos (by exact_mod_cast hd0 n) hE, u5 n⟩) fun hs => hdiv ?_
  refine (hs.mul_right E).congr fun n => ?_
  have := hE.ne'; have : (d n : ℝ) ≠ 0 := by exact_mod_cast (hd0 n).ne'
  field_simp

end

end MLC.Necklace

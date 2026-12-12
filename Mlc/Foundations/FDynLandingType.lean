import Mlc.Foundations.FDynRayDatum

/-!
# The type of a landing point: not attracting

A landing point of an external ray lies on the Julia set (`landing_mem_J`). A periodic point on the
Julia set is not attracting: an attracting periodic point has a neighbourhood whose points have
bounded orbits, so it lies in the interior of `K_c`, whereas `J_c = ∂K_c`. For a periodic landing ray
this says that the multiplier of the landing point has modulus `≥ 1`: the point is repelling, parabolic
or irrationally indifferent.

By hand, what is not here: to rule out the irrationally indifferent case (Cremer; a Siegel disc is
inside `K_c`, so it is excluded by the same argument as above once one knows the point is linearizable)
one needs the snail lemma or the hyperbolic metric of `ℂ ∖ closure (postcritical set)`; to identify the
parabolic case with the rays of rotation number `0`, the Leau–Fatou flower.
-/

open Complex Filter Topology Set Metric
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

/-- The orbit function against the iterates. -/
lemma orbit_eq_iterate_fc_aux (c : ℂ) (w : ℂ) (n : ℕ) : orbit c w n = (fc c)^[n] w := by
  induction n generalizing w with
  | zero => simp [orbit_zero]
  | succ n ih => rw [← orbit_fc, ih, Function.iterate_succ_apply]

/-- **A periodic point on the Julia set is not attracting.** -/
theorem not_attracting_of_mem_J {c z : ℂ} (hz : z ∈ J c) {p : ℕ} (hp : 1 ≤ p)
    (hfix : (fc c)^[p] z = z) : 1 ≤ ‖deriv ((fc c)^[p]) z‖ := by
  by_contra hlt
  push_neg at hlt
  set g : ℂ → ℂ := (fc c)^[p] with hg
  set lam : ℂ := deriv g z with hlam
  have hd : HasDerivAt g lam z := (differentiable_iterate_fc c p z).hasDerivAt
  set ε : ℝ := (1 - ‖lam‖) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hlo := hd.isLittleO.def hεpos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  -- the contraction on the ball
  have hcontr : ∀ w ∈ ball z r, ‖g w - z‖ ≤ (‖lam‖ + ε) * ‖w - z‖ := by
    intro w hw
    have h1 := hball (show dist w z < r from hw)
    rw [hfix] at h1
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at h1
    have h2 : ‖g w - z‖ ≤ ‖g w - z - (w - z) • lam‖ + ‖(w - z) • lam‖ := by
      have := norm_add_le (g w - z - (w - z) • lam) ((w - z) • lam)
      simpa using this
    rw [norm_smul] at h2
    nlinarith [norm_nonneg lam, norm_nonneg (w - z)]
  have hC : ‖lam‖ + ε ≤ 1 := by rw [hε]; linarith
  have hiter : ∀ w ∈ ball z r, ∀ n, ‖g^[n] w - z‖ ≤ ‖w - z‖ := by
    intro w hw n
    have hwr : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
    induction n with
    | zero => simp
    | succ n ih =>
      have hmem : g^[n] w ∈ ball z r := by
        rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt ih hwr
      rw [Function.iterate_succ_apply']
      refine (hcontr _ hmem).trans ?_
      calc (‖lam‖ + ε) * ‖g^[n] w - z‖ ≤ 1 * ‖g^[n] w - z‖ :=
            mul_le_mul_of_nonneg_right hC (norm_nonneg _)
        _ ≤ ‖w - z‖ := by rw [one_mul]; exact ih
  -- bounded orbits on the ball
  have hbd : Bornology.IsBounded (⋃ b ∈ Finset.range p, (fc c)^[b] '' closedBall z r) :=
    (Bornology.isBounded_biUnion_finset _).2 fun b _ =>
      ((isCompact_closedBall z r).image (continuous_iterate_fc c b)).isBounded
  obtain ⟨M, hM⟩ := hbd.exists_norm_le
  have hsub : ball z r ⊆ K c := by
    intro w hw
    refine ⟨M, fun n => ?_⟩
    rw [orbit_eq_iterate_fc_aux]
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < p ∧ n = b + p * a :=
      ⟨n / p, n % p, Nat.mod_lt _ (by omega), by rw [Nat.add_comm]; exact (Nat.div_add_mod n p).symm⟩
    rw [Function.iterate_add_apply, Function.iterate_mul]
    refine hM _ (Set.mem_biUnion (Finset.mem_range.2 hb) ⟨g^[a] w, ?_, rfl⟩)
    rw [mem_closedBall, dist_eq_norm]
    have hwr : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
    exact (hiter w hw a).trans hwr.le
  have hint : z ∈ interior (K c) := mem_interior_iff_mem_nhds.2
    (mem_of_superset (ball_mem_nhds z hr) hsub)
  exact (show z ∈ frontier (K c) from hz).2 hint

/-- **The landing point of a periodic ray is not attracting.** -/
theorem IsInvBottcher.landing_not_attracting {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) {θ : ℝ}
    {p : ℕ} (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * θ = θ + m) {z : ℂ}
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) : 1 ≤ ‖deriv ((fc c)^[p]) z‖ := by
  obtain ⟨w, hw, hfix⟩ := h.extRay_lands_periodic θ hp hm
  rw [tendsto_nhds_unique hz hw]
  exact not_attracting_of_mem_J (h.landing_mem_J hw) hp hfix

/-- **The fixed point of a ray datum has multiplier of modulus `≥ 1`**: `‖2 α‖ ≥ 1`. -/
theorem RayData.one_le_norm_two_mul {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) :
    1 ≤ ‖2 * d.α‖ := by
  obtain ⟨θ, hθ⟩ := d.nonempty
  have hJ : d.α ∈ J c := h.landing_mem_J (d.land θ hθ)
  have := not_attracting_of_mem_J hJ (p := 1) le_rfl (by simpa using d.fixed)
  have hd : deriv (fc c) d.α = 2 * d.α := by
    have : HasDerivAt (fc c) (2 * d.α) d.α := by
      have := ((hasDerivAt_id d.α).pow 2).add_const c
      convert this using 1
      simp
    exact this.deriv
  simpa [hd] using this

end

end MLC.Quadratic

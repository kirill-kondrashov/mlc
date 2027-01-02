module

public import MlcTwoPoint.OnePair
public import MlcTwoPoint.Mandelbrot

/-!
# The two-point criterion for the Mandelbrot set

The criterion (3.5) of the preprint, with the primitive test domains of Section 3.2: if the
pieces `g j` of the construction map the unit disc into `{‖B_{p_j}‖ < 4 ^ p_j}` with `p_j → ∞`,
then two points at bounded hyperbolic distance whose images are `η`-separated relative to
`diam N_j` along infinitely many `j` force `diam N_j → 0`.
-/

@[expose] public section

open Set Metric Filter Topology

namespace MlcTwoPoint

/-- The primitive test domain of level `p`. -/
def testDomain (p : ℕ) : Set ℂ := {c | ‖Bp p c‖ < 4 ^ p}

theorem mset_subset_testDomain {p : ℕ} (hp : 1 ≤ p) : Mset ⊆ testDomain p := fun _ hc =>
  (norm_Bp_le hc hp).trans_lt (half_lt_self (by positivity))

theorem testDomain_subset_ball (p : ℕ) : testDomain p ⊆ ball 0 8 := fun c hc => by
  rw [mem_ball_zero_iff]
  by_contra h
  exact absurd (le_norm_Bp (not_lt.1 h) p) (not_le.2 hc)

theorem eventually_not_mem_testDomain {b : ℂ} (hb : b ∉ Mset) :
    ∀ᶠ p in atTop, ∀ c ∈ testDomain p, c ≠ b := by
  filter_upwards [(tendsto_norm_Bp_div hb).eventually_ge_atTop 1] with p hp c hc rfl
  have h4 : (0 : ℝ) < 4 ^ p := by positivity
  rw [le_div_iff₀ h4, one_mul] at hp
  exact absurd hp (not_le.2 hc)

/-- The two-point criterion for the Mandelbrot set, on the unit disc. -/
theorem tendsto_diam_of_two_point_mandelbrot {N : ℕ → Set ℂ} (hN : Antitone N)
    (hbdd : Bornology.IsBounded (N 0)) {S : Set ℕ} (hS : S.Infinite)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {g : ℕ → ℂ → ℂ} {v : ℕ → ℂ} {η L : ℝ} (hη : 0 < η)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (hmaps : ∀ j, MapsTo (g j) (ball 0 1) (testDomain (p j)))
    (hv : ∀ j ∈ S, ‖v j‖ < 1 ∧ Real.log ((1 + ‖v j‖) / (1 - ‖v j‖)) ≤ L)
    (hx : ∀ j ∈ S, g j 0 ∈ frontier Mset)
    (hsep : ∀ j ∈ S, η * diam (N j) ≤ ‖g j 0 - g j (v j)‖) :
    Tendsto (fun j => diam (N j)) atTop (𝓝 0) :=
  tendsto_diam_of_two_point hN hbdd hS hη hg
    (fun j => (hmaps j).mono_right (testDomain_subset_ball (p j)))
    (fun _ hb => (hp.eventually (eventually_not_mem_testDomain hb)).mono fun j hj _ hz =>
      hj _ (hmaps j hz))
    hv hx hsep

end MlcTwoPoint

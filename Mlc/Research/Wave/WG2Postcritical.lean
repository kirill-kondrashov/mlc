import Mlc.FilledJuliaConnected

/-!
# Which sets are semicontinuous: the filled Julia set and the postcritical set

Hypothesis (S) of `WG2Closure.lean` asks that the degeneration of a fixed level be lower
semicontinuous in the parameter: the limit parameter has at most the liminf of the degenerations.
A degeneration `W = 1 / mod(V ∖ A)` is the reciprocal of the modulus of the annulus between a
compact full set `A` and the range domain `V`; a larger set `A` has a smaller modulus. So `W` is
lower semicontinuous when the limit set `A(c)` is contained in the liminf of the sets `A(c_j)`
(lower semicontinuity of the set), and upper semicontinuous when the limsup of the sets is contained
in `A(c)` (upper semicontinuity of the set).

This module proves, for the quadratic family `f_c(z) = z² + c` of the repository, the two facts
that the survey of Dudko (arXiv:2512.24171, §3.5 and §4) states in words:

* `isClosed_filledJulia_graph`: the graph of `c ↦ K c` is closed, so the filled Julia set is
  **upper** semicontinuous (a limit of points of `K c_j` lies in `K c`). The set can be smaller at
  the limit parameter than the limit of the sets only in the other direction: at a parabolic
  parameter the limit of the filled Julia sets can be smaller than the filled Julia set of the
  limit, which is a failure of lower semicontinuity (not proved here).
* `postcritical_lsc`: the closure of the postcritical set `{f_c^n(0) : n ≥ 1}` is **lower**
  semicontinuous: every point of the postcritical set of `c₀` is a limit of points of the
  postcritical sets of the nearby parameters, because each critical orbit point depends
  continuously on `c`; `postcritical_subset_thickening` is the uniform form for a compact
  postcritical set (the set of `c₀` lies in the `ε`-thickening of the set of `c`).

So a degeneration measured against the filled Julia set is, at best, upper semicontinuous in the
width (the wrong direction for the closure step), while a degeneration measured against a set that
contains the postcritical set and is built from it continuously has the semicontinuity that the
closure needs. What is not proved: the passage from the semicontinuity of the set to that of the
modulus (a Carathéodory-type estimate), and any statement about pseudo-Siegel disks.
-/

namespace MLC.Research.WG2

open MLC.Quadratic Set Filter Topology Metric

noncomputable section

/-- The pair `(c, z) ↦ f_c^n(z)` is continuous. -/
theorem continuous_orbit_pair (n : ℕ) : Continuous fun p : ℂ × ℂ => orbit p.1 p.2 n := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have : (fun p : ℂ × ℂ => orbit p.1 p.2 (n + 1)) = fun p => (orbit p.1 p.2 n) ^ 2 + p.1 := by
      funext p
      simp [orbit_succ, fc]
    rw [this]
    exact (ih.pow 2).add continuous_fst

theorem continuous_R : Continuous R := by
  unfold R
  exact continuous_const.max (continuous_const.add continuous_norm)

/-- **The filled Julia set is upper semicontinuous**: the graph `{(c, z) | z ∈ K c}` is closed. -/
theorem isClosed_filledJulia_graph : IsClosed {p : ℂ × ℂ | p.2 ∈ K p.1} := by
  have : {p : ℂ × ℂ | p.2 ∈ K p.1} = ⋂ n, {p : ℂ × ℂ | ‖orbit p.1 p.2 n‖ ≤ R p.1} := by
    ext p
    simp [mem_filled_julia_iff_orbit_le_escape_radius]
  rw [this]
  exact isClosed_iInter fun n =>
    isClosed_le (continuous_orbit_pair n).norm (continuous_R.comp continuous_fst)

/-- A limit of points of the filled Julia sets of converging parameters lies in the filled Julia
set of the limit. -/
theorem mem_filledJulia_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l] {c : ι → ℂ} {z : ι → ℂ}
    {c₀ z₀ : ℂ} (hc : Tendsto c l (𝓝 c₀)) (hz : Tendsto z l (𝓝 z₀))
    (hmem : ∀ i, z i ∈ K (c i)) : z₀ ∈ K c₀ :=
  isClosed_filledJulia_graph.mem_of_tendsto (hc.prodMk_nhds hz) (Eventually.of_forall hmem)

/-- The critical orbit point `f_c^n(0)` depends continuously on `c`. -/
theorem continuous_criticalOrbit (n : ℕ) : Continuous fun c : ℂ => orbit c 0 n :=
  (continuous_orbit_pair n).comp (continuous_id.prodMk continuous_const)

/-- The postcritical set of `f_c`: the closure of the critical orbit `c, f_c(c), …`. -/
def postcritical (c : ℂ) : Set ℂ := closure (range fun n : ℕ => orbit c 0 (n + 1))

/-- **The postcritical set is lower semicontinuous.** Every point of the postcritical set of `c₀`
is, for `c` close to `c₀`, within `ε` of a point of the postcritical set of `c`. -/
theorem postcritical_lsc (c₀ z : ℂ) (hz : z ∈ postcritical c₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 c₀, ∃ w ∈ postcritical c, dist z w < ε := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.1 hz (ε / 2) (by linarith)
  have hcont : ContinuousAt (fun c : ℂ => orbit c 0 (n + 1)) c₀ :=
    (continuous_criticalOrbit (n + 1)).continuousAt
  have hev : ∀ᶠ c in 𝓝 c₀, dist (orbit c 0 (n + 1)) (orbit c₀ 0 (n + 1)) < ε / 2 :=
    (Metric.tendsto_nhds.1 hcont.tendsto) (ε / 2) (by linarith)
  filter_upwards [hev] with c hc
  refine ⟨orbit c 0 (n + 1), subset_closure ⟨n, rfl⟩, ?_⟩
  calc dist z (orbit c 0 (n + 1)) ≤ dist z (orbit c₀ 0 (n + 1)) +
        dist (orbit c₀ 0 (n + 1)) (orbit c 0 (n + 1)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_comm (orbit c₀ 0 (n + 1)) (orbit c 0 (n + 1))] at *
        linarith [hn, hc]
    _ = ε := by ring

/-- **Thickening form of the lower semicontinuity.** If the postcritical set of `c₀` is compact (for
instance `c₀ ∈ M`), then for `c` close to `c₀` the whole postcritical set of `c₀` lies in the
`ε`-thickening of the postcritical set of `c` (a finite `ε/2`-net and `postcritical_lsc`). -/
theorem postcritical_subset_thickening {c₀ : ℂ} (hK : IsCompact (postcritical c₀)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ c in 𝓝 c₀, postcritical c₀ ⊆ Metric.thickening ε (postcritical c) := by
  obtain ⟨t, htK, htf, hcov⟩ := hK.finite_cover_balls (half_pos hε)
  have hev : ∀ᶠ c in 𝓝 c₀, ∀ x ∈ t, ∃ w ∈ postcritical c, dist x w < ε / 2 :=
    (Filter.eventually_all_finite htf).2 fun x hx => postcritical_lsc c₀ x (htK hx) (half_pos hε)
  filter_upwards [hev] with c hc z hz
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
  obtain ⟨w, hw, hxw⟩ := hc x hx
  refine Metric.mem_thickening_iff.2 ⟨w, hw, ?_⟩
  calc dist z w ≤ dist z x + dist x w := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.1 hzx) hxw
    _ = ε := by ring

end

end MLC.Research.WG2

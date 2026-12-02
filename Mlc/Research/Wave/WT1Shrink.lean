import Mlc.Research.Wave.WT1OpenLC
/-!
# The Grötzsch–Teichmüller chain and the assembly of a nest from a fibre system
(cluster T: nodes T.2.2.4 and T.2.2.3)

The repository proves that a nest whose moduli add up to infinity shrinks
(`Mlc/Research/NestModulus.lean`). This module restates the steps of that proof under the prefix of
the cluster, with their statements unchanged, so that every node of the decomposition of `T.2.2.4`
has a Lean name, and adds the two assembly theorems that close the chain.

* **Restatements** (`parallel_law_annuli`, `loop_meets_every_ray`, `area_inequality_dim_one`,
  `hasDerivAt_arg_sub'`, `abs_im_div_le'`, `hasDerivAt_log_norm_sub'`, `abs_deriv_log_norm_le'`,
  `loop_length_angular`, `loop_length_radial`, `loop_length_ge_log_two`, `ring_area_bound`,
  `grotzsch_sum_bound`, `divergent_shrinking`): the theorems of `NestModulus.lean` that the proof of
  the divergence criterion uses; `parallel_law_annuli` is the parallel law specialised to the annuli
  of a nest.
* **`divergent_chain`**: divergent moduli give the shrinking of the pieces, the kernel `{c}`, and
  open local connectivity at `c`, in one statement.
* **`exists_connectedNest_of_trivialFibre`** (node T.2.2.3): a compact set with a directed
  fibre system of open sets with connected traces and trivial fibre at `c` carries a connected nest
  with kernel `{c}`.

Nothing here is new mathematics beyond the two assembly statements; the restatements record which
repository theorem proves which step.
-/

namespace MLC.Research.WT1

open MeasureTheory ENNReal Set Real Topology Metric

noncomputable section

/-! ### The steps of the divergence criterion -/

/-- **The parallel law for the annuli of a nest** (the annuli are pairwise disjoint and carry their
loops): the extremal widths of the annuli `Pⱼ ∖ cl P_{j+1}`, `j ∈ s`, add up to at most the
extremal width of the union of their loop families. -/
theorem parallel_law_annuli {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c) (s : Finset ℕ) :
    ∑ j ∈ s, extWidth volume (D.loops j) ≤ extWidth volume (⋃ j ∈ s, D.loops j) :=
  extWidth_parallel_finset (m := volume) s (Γ := D.loops) (Ω := D.annulus)
    (fun j _ => D.measurableSet_annulus j) (D.pairwiseDisjoint_annulus _)
    (fun _ _ _ hμ => D.loops_compl_null hμ)

/-- A loop that separates a point `z ∈ K` from the complement of a bounded `O` and avoids `K` meets
every ray from `z`. -/
theorem loop_meets_every_ray {γ : ℝ → ℂ} {K O : Set ℂ} (hsep : Separates γ K O)
    (hO : Bornology.IsBounded O) (hγK : ∀ s, γ s ∉ K) {z : ℂ} (hz : z ∈ K) {u : ℂ}
    (hu : ‖u‖ = 1) : ∃ t : ℝ, ∃ s : ℝ, 0 < s ∧ γ t = z + (s : ℂ) * u :=
  hsep.exists_ray hO hγK hz hu

/-- The area inequality of Mathlib in dimension one: the measure of the image of a measurable set
under a function differentiable on it is at most the integral of `|f'|`. -/
theorem area_inequality_dim_one {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) :
    volume (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |f' x| :=
  volume_image_le_lintegral_abs_deriv hs hf

/-- The derivative of `arg (γ - c)` where `γ - c` is off the negative real axis. -/
theorem hasDerivAt_arg_sub' {γ : ℝ → ℂ} {c : ℂ} (hγ : IsLoop γ) {t : ℝ}
    (ht : γ t - c ∈ Complex.slitPlane) :
    HasDerivAt (fun t => Complex.arg (γ t - c)) ((deriv γ t / (γ t - c)).im) t :=
  hasDerivAt_arg_sub hγ ht

/-- The speed of `arg (γ - c)` is at most the speed of `γ` over the distance to `c`. -/
theorem abs_im_div_le' (w v : ℂ) : |(v / w).im| ≤ ‖v‖ / ‖w‖ := abs_im_div_le w v

/-- The derivative of `log |γ - c|` along a `C¹` curve that avoids `c`. -/
theorem hasDerivAt_log_norm_sub' {γ : ℝ → ℂ} {c : ℂ} (hγ : IsLoop γ) (hne : ∀ t, γ t ≠ c)
    (t : ℝ) : HasDerivAt (fun t => Real.log ‖γ t - c‖)
      (inner ℝ (γ t - c) (deriv γ t) / ‖γ t - c‖ ^ 2) t :=
  hasDerivAt_log_norm_sub hγ hne t

/-- The speed of `log |γ - c|` is at most the speed of `γ` over the distance to `c`. -/
theorem abs_deriv_log_norm_le' {γ : ℝ → ℂ} {c : ℂ} (hne : ∀ t, γ t ≠ c) (t : ℝ) :
    |inner ℝ (γ t - c) (deriv γ t) / ‖γ t - c‖ ^ 2| ≤ ‖deriv γ t‖ / ‖γ t - c‖ :=
  abs_deriv_log_norm_le hne t

/-- **Angular case**: a loop around `c` outside the disk of radius `r` has `ρ`-length at least `2π`
for `ρ = 1/|z - c|` on the ring `r ≤ |z - c| ≤ R`. -/
theorem loop_length_angular {γ : ℝ → ℂ} {c : ℂ} (hγ : IsLoop γ) {r R : ℝ} (hr : 0 < r)
    (hout : ∀ t, r ≤ ‖γ t - c‖) (hin : ∀ t, ‖γ t - c‖ ≤ R)
    (hcover : ∀ u : ℂ, ‖u‖ = 1 → ∃ t : ℝ, ∃ s : ℝ, 0 < s ∧ γ t = c + (s : ℂ) * u) :
    ENNReal.ofReal (2 * π) ≤ rhoLength (ringMetric c r R) (loopMeasure γ) :=
  two_pi_le_rhoLength hγ hr hout hin hcover

/-- **Radial case**: a loop that meets the disk of radius `r` and reaches distance `2r` has
`ρ`-length at least `log 2`. -/
theorem loop_length_radial {γ : ℝ → ℂ} {c : ℂ} (hγ : IsLoop γ) {r R : ℝ} (hr : 0 < r)
    (h2r : 2 * r ≤ R) (hne : ∀ t, γ t ≠ c) {a b : ℝ} (ha : ‖γ a - c‖ < r)
    (hb : 2 * r < ‖γ b - c‖) :
    ENNReal.ofReal (Real.log 2) ≤ rhoLength (ringMetric c r R) (loopMeasure γ) :=
  log_two_le_rhoLength hγ hr h2r hne ha hb

/-- **One long loop**: every `C¹` loop that avoids `c`, goes around `c` and reaches distance `2r`
has `ρ`-length at least `log 2`. -/
theorem loop_length_ge_log_two {γ : ℝ → ℂ} {c : ℂ} (hγ : IsLoop γ) {r R : ℝ} (hr : 0 < r)
    (h2r : 2 * r ≤ R) (hne : ∀ t, γ t ≠ c) (hin : ∀ t, ‖γ t - c‖ ≤ R)
    (hcover : ∀ u : ℂ, ‖u‖ = 1 → ∃ t : ℝ, ∃ s : ℝ, 0 < s ∧ γ t = c + (s : ℂ) * u) {b : ℝ}
    (hb : 2 * r < ‖γ b - c‖) :
    ENNReal.ofReal (Real.log 2) ≤ rhoLength (ringMetric c r R) (loopMeasure γ) :=
  log_two_le_rhoLength_of_cover hγ hr h2r hne hin hcover hb

/-- **The area of the ring metric** `1/|z - c|` on `r ≤ |z - c| ≤ R` is at most
`2π log (2R/r)`. -/
theorem ring_area_bound (c : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    rhoArea volume (ringMetric c r R) ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (2 * R / r)) :=
  rhoArea_ringMetric_le c hr hrR

/-- **The Grötzsch–Teichmüller sum bound.** While the closure of the piece `n` has a point at
distance `δ` from `c`, the moduli of the first `n` annuli add up to at most
`2π log (4 (R + δ) / δ) / (log 2)²`. -/
theorem grotzsch_sum_bound {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c) {R δ : ℝ} (hδ : 0 < δ)
    (hR : closure (D.piece 0) ⊆ closedBall c R) {n : ℕ} {z : ℂ} (hz : z ∈ closure (D.piece n))
    (hzδ : δ ≤ dist z c) :
    ∑ j ∈ Finset.range n, extWidth volume (D.loops j) ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (4 * (R + δ) / δ)) /
        ENNReal.ofReal (Real.log 2) ^ 2 :=
  D.sum_extWidth_loops_le hδ hR hz hzδ

/-- **Divergent moduli force shrinking.** -/
theorem divergent_shrinking {S : Set ℂ} {c : ℂ} {D : ConnectedNest S c} (h : D.DivergentModuli)
    {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε :=
  h.shrinking hε

/-- **The whole chain.** A nest whose annuli have moduli with an infinite sum shrinks to `c`, has
kernel `{c}`, and its pieces are the relatively open connected neighbourhoods that make `S` openly
locally connected at `c`. -/
theorem divergent_chain {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c) (hc : c ∈ S)
    (h : D.DivergentModuli) :
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε) ∧ D.kernel = {c} ∧
      OpenLCAt S c := by
  have hshr : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε :=
    fun _ hε => h.shrinking hε
  exact ⟨hshr, kernel_eq_singleton_of_shrinking hshr, openLCAt_of_divergent D hc h⟩

/-! ### From a fibre system to a nest (node T.2.2.3) -/

/-- **A connected nest from a trivial fibre.** `K` is compact, `𝓦` a nonempty downward directed
family of open sets each containing `c` and with connected trace on `K`, and every point of `K`
other than `c` is cut off from `c` by a member. Then there is a `ConnectedNest K c` with kernel
`{c}`: nested open pieces with connected trace on `K` and compact closures that shrink to `c`. -/
theorem exists_connectedNest_of_trivialFibre {K : Set ℂ} (hK : IsCompact K) {c : ℂ} (hcK : c ∈ K)
    {𝓦 : Set (Set ℂ)} (hne : 𝓦.Nonempty) (hdir : DirectedOn (· ⊇ ·) 𝓦)
    (hopen : ∀ W ∈ 𝓦, IsOpen W) (hc : ∀ W ∈ 𝓦, c ∈ W)
    (hconn : ∀ W ∈ 𝓦, IsPreconnected (W ∩ K))
    (hsep : ∀ z ∈ K, z ≠ c → ∃ W ∈ 𝓦, z ∉ closure W) :
    ∃ D : ConnectedNest K c, D.kernel = {c} :=
  (exists_nest_iff_openLCAt hcK).2 (openLCAt_of_directed_fibre hK hcK hne hdir hopen hc hconn hsep)

end

end MLC.Research.WT1

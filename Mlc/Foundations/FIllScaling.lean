import Mlc.Research.Wave.WALRoutes

/-!
# The scaling datum restates its conclusion (register entry R219, nodes `V.8.2.1`, `T.3.1.4.2.3`)

`WALRoutes.lean` packages the parameter half of a uniformly hyperbolic renormalization as a
`ScalingDatum S c`: a connected nest around `c` whose closed pieces are expanded by maps `R_k` with a
constant factor `λ > 1`, the straightened pieces having bounded diameter. It proves that a scaling
datum gives kernel `{c}` and local connectivity at `c`. The register entry R219 says that for
arbitrary maps `R_k` the datum exists exactly when some nest has kernel `{c}`, so that the
implication "scaling datum ⇒ local connectivity" has its conclusion among its hypotheses.

* **Theorem `nonempty_scalingDatum_iff`**: `Nonempty (ScalingDatum S c) ↔ ∃ D : ConnectedNest S c,
  D.kernel = {c}`. From a nest with kernel `{c}` the proof thins the nest so that the `n`-th closed
  piece lies in `B(c, 2^{-(n+2)})` and takes `R_k z = 2 z`, `λ = 2`.

Consequently the scaling datum carries content only when `R_k` is the actual parameter
renormalization; that is the correct form of the entry and it is not proved here.
-/

namespace MLC.Foundations.Ill

open Set Filter Topology Metric MLC.Research MLC.Research.WAL

noncomputable section

variable {S : Set ℂ} {c : ℂ}

/-- The nest along a monotone sequence of indices. -/
def thinNest (D : ConnectedNest S c) (n : ℕ → ℕ) (hn : Monotone n) : ConnectedNest S c where
  piece k := D.piece (n k)
  open_piece _ := D.open_piece _
  contains _ := D.contains _
  connected _ := D.connected _
  compact_closure _ := D.compact_closure _
  nested k := D.antitone_piece (hn (Nat.le_succ k))

/-- **A nest with kernel `{c}` has a scaling datum**, for the straightening `z ↦ 2 z`. -/
theorem scalingDatum_of_kernel (D : ConnectedNest S c) (h : D.kernel = {c}) :
    Nonempty (ScalingDatum S c) := by
  have hb := D.closure_basis_of_singleton h
  have hex : ∀ n : ℕ, ∃ m, closure (D.piece m) ⊆ ball c (1 / 2 ^ (n + 2)) := fun n => by
    obtain ⟨m, -, hm⟩ := hb.mem_iff.1 (ball_mem_nhds c (show (0 : ℝ) < 1 / 2 ^ (n + 2) by positivity))
    exact ⟨m, hm⟩
  choose φ hφ using hex
  set ψ : ℕ → ℕ := fun n => ∑ i ∈ Finset.range (n + 1), φ i with hψ
  have hmono : Monotone ψ := by
    refine monotone_nat_of_le_succ fun n => ?_
    simp only [hψ, Finset.sum_range_succ _ (n + 1)]
    omega
  have hge : ∀ n, φ n ≤ ψ n := fun n =>
    Finset.single_le_sum (f := φ) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)
  refine ⟨⟨thinNest D ψ hmono, fun _ w => 2 * w, 2, one_lt_two, ?_, ⟨1, ?_⟩⟩⟩
  · intro k x _ y _
    simp only [chain_double, dist_eq_norm, ← mul_sub, norm_mul, norm_pow, pow_succ]
    norm_num
    ring_nf
    exact le_refl _
  · intro n x hx y hy
    have hsub : closure ((thinNest D ψ hmono).piece n) ⊆ ball c (1 / 2 ^ (n + 2)) :=
      (closure_mono (D.antitone_piece (hge n))).trans (hφ n)
    have hx' := hsub hx
    have hy' := hsub hy
    have hxy : dist x y < 2 * (1 / 2 ^ (n + 2)) := by
      have := dist_triangle_right x y c
      rw [mem_ball] at hx' hy'
      linarith
    rw [chain_double, chain_double, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, norm_pow]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    calc (2 : ℝ) ^ n * dist x y ≤ 2 ^ n * (2 * (1 / 2 ^ (n + 2))) := by gcongr
      _ = 1 / 2 := by rw [pow_add]; field_simp
      _ ≤ 1 := by norm_num

/-- **The scaling datum exists exactly when some nest has kernel `{c}`.** -/
theorem nonempty_scalingDatum_iff :
    Nonempty (ScalingDatum S c) ↔ ∃ D : ConnectedNest S c, D.kernel = {c} :=
  ⟨fun ⟨D⟩ => ⟨D.nest, D.kernel_eq⟩, fun ⟨D, hD⟩ => scalingDatum_of_kernel D hD⟩

/-- **Local connectivity at `c` follows from the existence of a nest with kernel `{c}`, and the
scaling datum adds nothing**: the datum exists for the Mandelbrot set at `c` if and only if `M` has
a connected nest at `c` shrinking to `c`, which is the repository's form of local connectivity of
`M` at `c` (`ConnectedNest.locallyConnectedAt_of_singleton`). -/
theorem nonempty_scalingDatum_iff_mandelbrot {c : ℂ} :
    Nonempty (ScalingDatum MLC.Quadratic.MandelbrotSet c) ↔
      ∃ D : ConnectedNest MLC.Quadratic.MandelbrotSet c, D.kernel = {c} :=
  nonempty_scalingDatum_iff

end

end MLC.Foundations.Ill

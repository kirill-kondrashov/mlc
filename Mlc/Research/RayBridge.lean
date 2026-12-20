import Ray.Multibrot.Basic
import Ray.Multibrot.Connected
import Yoccoz.Quadratic.Complex.Basic

/-!
# Bridge to Girving's `ray`: the Multibrot set of degree 2 is our Mandelbrot set

`Ray/` is vendored from `girving/ray` (commit 75d38a90, Apache License 2.0). It defines the
Multibrot set by non-escape, `multibrot d = {c | ¬ (f d c)^[n] c → ∞}` on the Riemann sphere, and
proves Böttcher's theorem for the family, the Böttcher isomorphism of the exterior of `multibrot d`
onto the punctured disk, and the connectedness of `multibrot d` and of its complement.

The tree defines `MandelbrotSet` by bounded orbits (`Yoccoz/Quadratic/Complex/Basic.lean`). This file
proves that the two definitions agree for `d = 2` (`multibrot_two_eq`), so every theorem of `ray`
about `multibrot 2` is a theorem about `MandelbrotSet`. It also proves that bounded and non-escaping
critical orbits are the same (`mem_mandelbrot_iff_not_tendsto`): the statement `Mandelbrot.MLC` of
Formal Conjectures, written with non-escape, is the statement of the tree (question Q15).
-/

open Filter Bornology Topology

namespace MLC.Research.RayBridge

open MLC.Quadratic

instance : Fact (2 ≤ 2) := ⟨le_rfl⟩

/-- The iterates of `ray` started at `c` are the critical orbit of the tree shifted by one. -/
lemma iterate_f'_eq_orbit (c : ℂ) (n : ℕ) : (_root_.f' 2 c)^[n] c = orbit c 0 (n + 1) := by
  have h : _root_.f' 2 c = fc c := rfl
  rw [h, orbit, Function.iterate_succ_apply]
  simp [fc]

lemma not_tendsto_of_bounded {u : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ¬Tendsto u atTop (cobounded ℂ) := by
  intro h
  obtain ⟨n, hn⟩ := ((tendsto_norm_cobounded_atTop.comp h).eventually_gt_atTop M).exists
  exact (lt_irrefl _ (lt_of_lt_of_le hn (hM n)))

/-- **The Multibrot set of degree 2 of `ray` is the Mandelbrot set of the tree.** -/
theorem mem_multibrot_two_iff {c : ℂ} : c ∈ _root_.multibrot 2 ↔ c ∈ MandelbrotSet := by
  constructor
  · intro hc
    refine ⟨2, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [← iterate_f'_eq_orbit]
      by_contra h
      exact not_multibrot_of_two_lt (lt_of_not_ge h) hc
  · rintro ⟨M, hM⟩
    rw [multibrot_coe]
    exact not_tendsto_of_bounded (M := M) fun n => by rw [iterate_f'_eq_orbit]; exact hM _

theorem multibrot_two_eq : _root_.multibrot 2 = MandelbrotSet :=
  Set.ext fun _ => mem_multibrot_two_iff

/-- Bounded and non-escaping critical orbits agree: the non-escape definition of Formal Conjectures
(`Mandelbrot.MLC`) describes `MandelbrotSet`. -/
theorem mem_mandelbrot_iff_not_tendsto {c : ℂ} :
    c ∈ MandelbrotSet ↔ ¬Tendsto (orbit c 0) atTop (cobounded ℂ) := by
  constructor
  · rintro ⟨M, hM⟩
    exact not_tendsto_of_bounded hM
  · intro h
    rw [← mem_multibrot_two_iff, multibrot_coe]
    intro h'
    apply h
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [iterate_f'_eq_orbit] using h'

/-- Connectedness of `M`, transported from `ray` (a second, independent proof besides
`MLC.Quadratic.isConnected_mandelbrot_set` of `Mlc/Foundations`). -/
theorem isConnected_mandelbrot_via_ray : IsConnected MandelbrotSet :=
  multibrot_two_eq ▸ isConnected_multibrot 2

/-- The complement of `M` is connected, transported from `ray`. -/
theorem isConnected_compl_mandelbrot_via_ray : IsConnected (MandelbrotSetᶜ : Set ℂ) :=
  multibrot_two_eq ▸ isConnected_compl_multibrot 2

/-- MLC in the form of `ray`'s Multibrot set is MLC of the tree. -/
theorem mlc_iff_multibrot :
    LocallyConnectedSpace (_root_.multibrot 2) ↔ LocallyConnectedSpace MandelbrotSet := by
  rw [multibrot_two_eq]

end MLC.Research.RayBridge

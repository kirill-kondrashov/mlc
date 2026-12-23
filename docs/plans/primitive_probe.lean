import Mlc.Foundations.FWindHurwitz
import Mlc.Foundations.FRiemMontel

/-!
Probe for docs/plans/primitive_roots.md, step P2 (not part of the library).
A holomorphic self-map of a connected open set does not attract two of its points to two different points of the complement.
-/

open Complex Filter Topology Set

theorem no_two_limits {A : Set ℂ} (hA : IsOpen A) (hAc : IsPreconnected A) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g A) (hgA : MapsTo g A A)
    (hb : MLC.Foundations.Riem.LocallyUniformlyBoundedOn (fun m => g^[m]) A) {x y w w' : ℂ} (hx : x ∈ A) (hy : y ∈ A) (hw : w ∉ A)
    (h1 : Tendsto (fun m => g^[m] x) atTop (𝓝 w)) (h2 : Tendsto (fun m => g^[m] y) atTop (𝓝 w')) : w = w' := by
  have hd : ∀ m, DifferentiableOn ℂ g^[m] A := fun m => by
    induction m with
    | zero => exact differentiableOn_id
    | succ m ih => rw [Function.iterate_succ']; exact hg.comp ih (hgA.iterate m)
  obtain ⟨h, φ, hφ, hlim, -⟩ := MLC.Foundations.Riem.montel hA hd hb
  have hpt : ∀ z ∈ A, Tendsto (fun m => g^[φ m] z) atTop (𝓝 (h z)) := fun z hz => hlim.tendsto_at hz
  have e1 : h x = w := tendsto_nhds_unique (hpt x hx) (h1.comp hφ.tendsto_atTop)
  have e2 : h y = w' := tendsto_nhds_unique (hpt y hy) (h2.comp hφ.tendsto_atTop)
  have hconv : TendstoLocallyUniformlyOn (fun m z => g^[φ m] z - w) (fun z => h z - w) atTop A := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hlim ⊢
    simpa only [dist_sub_right] using hlim
  rcases MLC.Foundations.Wind.hurwitz_ne_zero hA hAc (fun m => (hd (φ m)).sub_const w)
    (fun m z hz e => hw (sub_eq_zero.1 e ▸ hgA.iterate (φ m) hz)) hconv with h0 | h0
  · rw [← e2]; exact (sub_eq_zero.1 (h0 y hy)).symm
  · exact absurd (sub_eq_zero.2 e1) (h0 x hx)

#print axioms no_two_limits

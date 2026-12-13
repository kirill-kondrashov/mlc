import Mlc.Foundations.FDynBottcher
import Mlc.FilledJuliaConnected

/-!
# Connected pull-backs of a closed set along an orbit of the critical value

`FilledJuliaConnected` proves that the pull-back of a closed connected set `A ∋ c` under
`z ↦ z² + c` is connected (`isPreconnected_quadratic_preimage`). Iterating, the set
`{z | f_cⁿ z ∈ C}` is connected for a closed connected `C` as soon as the critical value `c`
enters `C` at each of the first `n` steps: `f_c^j(c) ∈ C` for `j < n`.

This is the topological input for extending the Böttcher coordinate over `{G_c > G_c(0)}` for
`c ∉ M`: the sets `{z | ‖f_cⁿ z‖ ≤ r}` are connected, contain `0` and `±√-c`, and (for suitable
`n, r`) miss any compact subset of `{G_c > G_c(0)}` (`FDynLogLiftOutside`).
-/

open Set

namespace MLC.Quadratic

noncomputable section

/-- **Pull-backs of a closed connected set along the orbit of the critical value.** -/
theorem isPreconnected_orbit_preimage (c : ℂ) {C : Set ℂ} (hC : IsClosed C)
    (hC' : IsPreconnected C) :
    ∀ n : ℕ, (∀ j < n, orbit c c j ∈ C) → IsPreconnected ((fun z => orbit c z n) ⁻¹' C)
  | 0, _ => by simpa using hC'
  | n + 1, h => by
    have h2 := isPreconnected_orbit_preimage c hC hC' n (fun j hj => h j (by omega))
    have hcn : c ∈ (fun z => orbit c z n) ⁻¹' C := h n (by omega)
    have hcl : IsClosed ((fun z => orbit c z n) ⁻¹' C) :=
      hC.preimage (continuous_orbit c n)
    have heq : (fun z => orbit c z (n + 1)) ⁻¹' C =
        {z : ℂ | z ^ 2 + c ∈ (fun z => orbit c z n) ⁻¹' C} := by
      ext z
      show orbit c z (n + 1) ∈ C ↔ orbit c (z ^ 2 + c) n ∈ C
      rw [← orbit_fc]; rfl
    rw [heq]
    exact isPreconnected_quadratic_preimage h2 hcl hcn

end

end MLC.Quadratic

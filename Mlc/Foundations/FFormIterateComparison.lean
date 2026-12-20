import Mlc.Foundations.FFormIterate
import Mlc.Research.LevelGeometry

/-!
# The comparison of Lemma VT from bounded degrees

Split from `FFormIterate.lean`, which keeps only the dynamics of the iterates and does not import
the programme (so the external rays and their landing do not depend on the certified grid).
-/

namespace MLC.Foundations.Form

noncomputable section

open MeasureTheory ENNReal MLC.Research in
/-- **Assembly of the comparison of Lemma VT from bounded degrees.** If, under the hypotheses of
`LevelGeometry.VirtualComparison`, the modulus of each virtual level is at most `d_k` times the
width of the loops of the `k`-th annulus of a parameter nest, with `d_k ≤ D`, then the comparison
holds with the constant `K_d = D`, and the virtual transfer follows. -/
theorem virtualComparison_of_degree_bound (LG : LevelGeometry) (D : ℕ) (hD : 0 < D)
    (h : ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
      LG.toGeometry.IsVirtual c → ∀ (B : ℝ), 0 < B →
        (∃ T, LG.toGeometry.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
          ∃ L : LevelTower, LG.vlevels c = some L ∧
            ∃ (N : ConnectedNest MLC.Quadratic.MandelbrotSet c) (d : ℕ → ℕ), (∀ k, d k ≤ D) ∧
              ∀ k, L.modulus k ≤ (d k : ℝ≥0∞) * extWidth volume (N.loops k)) :
    LG.VirtualComparison ∧ LG.toGeometry.VirtualTransfer := by
  have hcmp : LG.VirtualComparison := by
    intro c hc hi hv B hB hbound
    obtain ⟨L, hL, N, d, hd, hmod⟩ := h c hc hi hv B hB hbound
    refine ⟨L, hL, N, D, by exact_mod_cast hD, fun k => (hmod k).trans ?_⟩
    gcongr
    rw [ENNReal.ofReal_natCast]
    exact_mod_cast hd k
  exact ⟨hcmp, LG.virtualTransfer hcmp⟩

end

end MLC.Foundations.Form

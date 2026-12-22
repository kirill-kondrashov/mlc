import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Complex.Basic

/-!
# The pullback argument preserves a conjugacy on an invariant central object

The abstract core of register entry R90 (Dudko–Lyubich–Selinger, arXiv:1703.01206, proof of
Theorem 3.11). Let `f : X → X`, `g : Y → Y`, and let `h₀ : X → Y` conjugate `f` to `g` on a
forward invariant set `Z ⊆ U` (`h₀ ∘ f = g ∘ h₀` on `Z`). Let `ginv` be a branch of `g⁻¹` on
`h₀(Z)` (`ginv (g y) = y` for `y ∈ h₀(Z)`). The pullback sequence

  `h_{n+1} = ginv ∘ h_n ∘ f` on `U`,  `h_{n+1} = h_n` off `U`

agrees with `h₀` on `Z` for every `n` (`pullback_eqOn`), hence so does every pointwise limit
(`limit_eqOn`); if `h₀` is holomorphic on an open part of `Z`, so is the limit there
(`limit_differentiableOn`).

What this does **not** give (and what blocks R90 for satellite classes): an initial conjugacy
`h₀` that is conformal on the central object (the flower); and conformality of the limit almost
everywhere on the filled Julia set, which is what equality of the parameters needs.
-/

namespace MLC.Foundations.New

open Filter Topology

variable {X Y : Type*}

/-- The pullback sequence of `h₀` by `f` and the branch `ginv` of `g⁻¹`, on the domain `U`. -/
def pullbackSeq (f : X → X) (ginv : Y → Y) (U : Set X) [DecidablePred (· ∈ U)] (h₀ : X → Y) :
    ℕ → X → Y
  | 0 => h₀
  | n + 1 => fun z => if z ∈ U then ginv (pullbackSeq f ginv U h₀ n (f z))
      else pullbackSeq f ginv U h₀ n z

/-- **The pullback keeps the conjugacy on the central object.** -/
theorem pullback_eqOn {f : X → X} {g ginv : Y → Y} {U Z : Set X} [DecidablePred (· ∈ U)]
    {h₀ : X → Y} (hZU : Z ⊆ U) (hZ : ∀ z ∈ Z, f z ∈ Z) (hconj : ∀ z ∈ Z, h₀ (f z) = g (h₀ z))
    (hinv : ∀ z ∈ Z, ginv (g (h₀ z)) = h₀ z) (n : ℕ) :
    Set.EqOn (pullbackSeq f ginv U h₀ n) h₀ Z := by
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z hz
    simp only [pullbackSeq, ite_eq_left (hZU hz), ih (hZ z hz), hconj z hz, hinv z hz]

/-- Every pointwise limit of a subsequence of the pullback sequence (DLS extract it by compactness
of qc maps of bounded dilatation) agrees with `h₀` on the central object. -/
theorem limit_eqOn [TopologicalSpace Y] [T2Space Y] {f : X → X} {g ginv : Y → Y} {U Z : Set X}
    [DecidablePred (· ∈ U)] {h₀ H : X → Y} (hZU : Z ⊆ U) (hZ : ∀ z ∈ Z, f z ∈ Z)
    (hconj : ∀ z ∈ Z, h₀ (f z) = g (h₀ z)) (hinv : ∀ z ∈ Z, ginv (g (h₀ z)) = h₀ z)
    (ns : ℕ → ℕ)
    (hlim : ∀ z, Tendsto (fun k => pullbackSeq f ginv U h₀ (ns k) z) atTop (𝓝 (H z))) :
    Set.EqOn H h₀ Z := by
  intro z hz
  have hc : Tendsto (fun k => pullbackSeq f ginv U h₀ (ns k) z) atTop (𝓝 (h₀ z)) := by
    have : (fun k => pullbackSeq f ginv U h₀ (ns k) z) = fun _ => h₀ z :=
      funext fun k => pullback_eqOn hZU hZ hconj hinv (ns k) hz
    rw [this]; exact tendsto_const_nhds
  exact tendsto_nhds_unique (hlim z) hc

/-- **Conformality on the central object.** If `h₀` is holomorphic on an open `W ⊆ Z`, so is the
limit `H` of the pullback sequence. -/
theorem limit_differentiableOn {f : ℂ → ℂ} {g ginv : ℂ → ℂ} {U Z W : Set ℂ}
    [DecidablePred (· ∈ U)] {h₀ H : ℂ → ℂ} (hZU : Z ⊆ U) (hZ : ∀ z ∈ Z, f z ∈ Z)
    (hconj : ∀ z ∈ Z, h₀ (f z) = g (h₀ z)) (hinv : ∀ z ∈ Z, ginv (g (h₀ z)) = h₀ z)
    (ns : ℕ → ℕ)
    (hlim : ∀ z, Tendsto (fun k => pullbackSeq f ginv U h₀ (ns k) z) atTop (𝓝 (H z)))
    (hWZ : W ⊆ Z) (hh₀ : DifferentiableOn ℂ h₀ W) : DifferentiableOn ℂ H W :=
  hh₀.congr fun _ hz => limit_eqOn hZU hZ hconj hinv ns hlim (hWZ hz)

/-- Non-vacuity: for `f = g = ginv = id` and `h₀ = id` the pullback sequence is constant. -/
theorem pullbackSeq_id (U : Set ℂ) [DecidablePred (· ∈ U)] (n : ℕ) :
    pullbackSeq id id U id n = id := by
  induction n with
  | zero => rfl
  | succ n ih => funext z; simp [pullbackSeq, ih]

end MLC.Foundations.New

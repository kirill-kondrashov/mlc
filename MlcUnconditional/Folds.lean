import MlcUnconditional.RoundOuter
import MlcUnconditional.FoldMap
import MlcUnconditional.AmplificationDynamics

/-!
# The tower of discs of a quadratic-like map

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Primitive levels inside a bush". No code of Kurik, no result of Jaswal.

A quadratic-like map near its filled Julia set is `f_c ∘ ω`, where `f_c = z² + c` and `ω` is a homeomorphism of the plane that is holomorphic on the domain. For `ω = id` this is the polynomial. So the topological facts on preimages under `f_c` carry over.

* `FoldTower ω c D`: `D` is a bounded simply connected domain with `g⁻¹ D ⊆ D`, `ω` is holomorphic on `g⁻¹ D`, and the orbit of the critical value stays in `D`.
* **`FoldTower.isSimplyConnected`**: all domains `g⁻ⁿ D` are simply connected.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ}

/-- **The tower of discs of a quadratic-like map.** -/
structure FoldTower (ω : ℂ ≃ₜ ℂ) (c : ℂ) (D : Set ℂ) : Prop where
  isOpen : IsOpen D
  simply : IsSimplyConnected D
  bounded : Bornology.IsBounded D
  sub : fold ω c ⁻¹' D ⊆ D
  holo : DifferentiableOn ℂ ω (fold ω c ⁻¹' D)
  crit : ∀ n, (fold ω c)^[n] c ∈ D

/-- The discs of the tower. -/
def foldDisc (ω : ℂ ≃ₜ ℂ) (c : ℂ) (D : Set ℂ) (n : ℕ) : Set ℂ := (fold ω c)^[n] ⁻¹' D

namespace FoldTower

variable {D : Set ℂ} (T : FoldTower ω c D)
include T

lemma isOpen_disc (n : ℕ) : IsOpen (foldDisc ω c D n) := T.isOpen.preimage (continuous_fold.iterate n)

omit T in
lemma disc_succ (n : ℕ) : foldDisc ω c D (n + 1) = fold ω c ⁻¹' foldDisc ω c D n := by rw [foldDisc, foldDisc, Function.iterate_succ, preimage_comp]

lemma disc_anti {m n : ℕ} (h : m ≤ n) : foldDisc ω c D n ⊆ foldDisc ω c D m := by
  have h1 : ∀ n, foldDisc ω c D (n + 1) ⊆ foldDisc ω c D n := fun n z hz => by
    show (fold ω c)^[n] z ∈ D
    refine T.sub ?_
    show fold ω c ((fold ω c)^[n] z) ∈ D
    have h2 : (fold ω c)^[n + 1] z ∈ D := hz
    rwa [Function.iterate_succ_apply'] at h2
  exact antitone_nat_of_succ_le h1 h

lemma bounded_disc (n : ℕ) : Bornology.IsBounded (foldDisc ω c D n) := T.bounded.subset (T.disc_anti (Nat.zero_le n))

lemma crit_mem (n : ℕ) : c ∈ foldDisc ω c D n := T.crit n

/-- **All discs of the tower are simply connected.** -/
theorem isSimplyConnected (n : ℕ) : IsSimplyConnected (foldDisc ω c D n) := by
  induction n with
  | zero => exact T.simply
  | succ n ih =>
    obtain ⟨ψ, hψ⟩ := exists_conf_preimage (T.isOpen_disc n) ih (T.bounded_disc n) (T.crit_mem n)
    have h1 : IsSimplyConnected (fc c ⁻¹' foldDisc ω c D n) := MLC.Foundations.Riem.isSimplyConnected_of_isConformalOntoDisc ((T.isOpen_disc n).preimage (continuous_fc' c)) hψ
    rw [disc_succ, preimage_fold]
    exact (ω.symm.isSimplyConnected_image).2 h1

/-- The surfaces of the tower have the properties that the theorems on classes need. -/
theorem exists_holed (h3 : 3 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (n : ℕ) (hKD : ∀ i, K i ⊆ foldDisc ω c D n) :
    ∃ z₀ Pa, HoledDomain (foldDisc ω c D n \ ⋃ i, K i) (foldDisc ω c D n)ᶜ K z₀ Pa :=
  holedDomain_disc (T.isOpen_disc n) (T.isSimplyConnected n) (T.bounded_disc n) h3 hK hKc hKf hKn hKd hKD

/-- Arcs in a later disc can be compared with arcs in an earlier one. -/
theorem escapes (m n : ℕ) (hKD : ∀ i, K i ⊆ foldDisc ω c D n) : Escapes (foldDisc ω c D m \ ⋃ i, K i) (foldDisc ω c D n \ ⋃ i, K i) :=
  escapes_disc (T.isOpen_disc m) (T.isOpen_disc n) (T.isSimplyConnected n) (T.bounded_disc n) hKD

end FoldTower

end

end MLC.Waves

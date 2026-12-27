import MlcUnconditional.Separators
import Mlc.Research.YoccozCut
import Mlc.Research.YoccozTools
import MlcUnconditional.ReturnCount

/-!
# The energy bound for a family of parameter domains

`GraphFamily.energy_bound` is for the parameter pieces of one centre. Here is the same estimate for any family of parameter domains `V i` with times `τ i`, with one constant.

* `ParaFamily 𝒯 V τ D`: `𝒯` is open in `ℂ²`; `V i` is open, and closed where the graph of `F_i(x) = f_x^{τ i}(x)` is in `𝒯`; `Φ_M(x)^(2^{τ i}) = w` has at most `D` solutions in `V i ∖ M`; every
  component of the fibre of `𝒯` over a parameter of `M` has a point off the filled Julia set.
* **`ParaFamily.energy_bound`**, `ParaFamily.energy_bound_compact`: `∫ |F_i'|² ≤ C` near a compact subset of `𝒯` over `M`, with `C` independent of `i`.
* **`ParaFamily.exists_separator`**: so there are functions `u_i`, `1` where the graph of `F_i` is in the compact set, `0` off `V i`, with energy `≤ C`.
* `paraFamily_of_pieces`: the parameter pieces of many centres are such a family, if the numbers of critical returns are bounded.
* `Domains S`: near a nest that does not shrink the copies of `S` have such domains. **`shrinks_of_domains`**: then nests with fast levels from `S` shrink.

So what is left for the fast primitive levels has no estimate in it: `Domains` is a statement on the position of the critical orbit in finitely many moving regions, and on the number of angles.
The proofs follow `Mlc/Research/YoccozEnergy.lean`.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

open Quadratic

noncomputable section

/-- **The domains that are needed at a point `c` of the intersection of the nest `l`.** All but finitely many copies `i` of the family that come near `c` have parameter domains `V i`
and times `τ i`, which form one `ParaFamily` for a moving region `𝒯`; over the copy, near `c`, the graph of `F_i` is in one compact subset `A` of `𝒯`; and the intersection of the nest does not meet `V i` near `c`. -/
def DomainsAt (S : Set T.P) (l : ℕ → T.P) (c : M) : Prop :=
  ∃ s > 0, ∃ W ∈ 𝓝 c, ∃ J : Set T.P, J.Finite ∧ ∃ (𝒯 : Set (ℂ × ℂ)) (V : {i // i ∈ S ∧ i ∉ J ∧ (T.copy [i] ∩ W).Nonempty} → Set ℂ) (τ : {i // i ∈ S ∧ i ∉ J ∧ (T.copy [i] ∩ W).Nonempty} → ℕ) (D : ℕ)
    (A : Set (ℂ × ℂ)), ParaFamily 𝒯 V τ D ∧ IsCompact A ∧ (∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q ∈ 𝒯) ∧
    (∀ i, ∀ x ∈ T.copy [i.1], dist x c < s → (x : ℂ) ∈ V i ∧ ((x : ℂ), critF (τ i) x) ∈ A) ∧ ∀ i, ∀ x ∈ ⋂ n, T.copy (T.pre l n), dist x c < s → (x : ℂ) ∉ V i

/-- The domains exist at all nests that do not shrink. -/
def Domains (S : Set T.P) : Prop := ∀ l : ℕ → T.P, ¬ Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) → ∀ c ∈ ⋂ n, T.copy (T.pre l n), DomainsAt S l c

/-- The domains give separating functions. -/
theorem separated_of_domains {S : Set T.P} (h : Domains S) : Separated S := fun l hl c hc => by
  obtain ⟨s, hs, W, hW, J, hJ, 𝒯, V, τ, D, A, F, hA, hAD, h1, h2⟩ := h l hl c hc
  obtain ⟨C, hC, hu⟩ := F.exists_separator hA hAD
  refine ⟨s, hs, C, hC, W, hW, J, hJ, fun i hi hiJ hiW => ?_⟩
  obtain ⟨u, u1, u2, u3, u4⟩ := hu ⟨i, hi, hiJ, hiW⟩
  exact ⟨u, u1, fun x hx hxs => u2 x (h1 _ x hx hxs).1 (h1 _ x hx hxs).2, fun x hx hxs => u3 x (h2 _ x hx hxs), u4⟩

/-- **Nests with fast levels from a family with such domains shrink.** -/
theorem shrinks_of_domains {S : Set T.P} (hS : Domains S) : ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m, l m ∈ S ∧ Q (T.pre l m) k ≤ T.period (l m)) →
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := shrinks_of_separated (separated_of_domains hS)

end

end MLC.Necklace

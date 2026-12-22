import Mlc.Research.Wave.WDYGeometry
import Mlc.Foundations.FFormProperFibre
/-!
# Chain independence of the relative periods and of the classes of `c`

A `RenormalizationChain c` (`Mlc/Research/Wave/WDYRenorm.lean`) is a sequence of first
renormalizations of `f_c`. The register entry R227 asks that the relative periods do not depend
on the chain, so that `BoundedTypeDyn c` and `UnboundedSatelliteDyn c` are properties of `c` and
mutually exclusive. This needs two published facts about quadratic-like renormalization, taken
here as explicit hypotheses on the restrictions involved:

* `TransferHyp` (FD.2.5.3.1, renormalizations are nested; McMullen, *Complex dynamics and
  renormalization*, Theorem 7.1 and §7.3): a renormalization of period `r` (with `0` in its filled
  set) of one quadratic-like restriction gives a renormalization of the same period of every other
  restriction with the same filled Julia set;
* `UniqueFilledHyp` (FD.2.5.3.2, the filled Julia set of a renormalization does not depend on the
  restriction; McMullen, Theorem 7.1): two such renormalizations of the same period have the same
  filled Julia set.

Under these hypotheses:

* `rel_eq_of_hyps`: any two infinite chains of `c` have the same relative periods and the same
  filled Julia sets at every level;
* `boundedTypeDyn_iff`: `BoundedTypeDyn c` holds iff **every** infinite chain has bounded relative
  periods;
* `not_boundedTypeDyn_and_unboundedSatelliteDyn`: the two classes are mutually exclusive, also for
  different chains.

Not proved: the hypotheses themselves (published, not formalized), and the equality of the kinds
(primitive/satellite) of two chains, which needs the level maps on the filled sets.
-/

namespace MLC.Foundations.Form

open MLC.Research MLC.Research.WDY MLC.Quadratic

variable {c : ℂ}

/-- **Nestedness of renormalizations** (published, FD.2.5.3.1), as a hypothesis on the
quadratic-like restrictions: if `f` and `f'` have the same filled Julia set, every renormalization
of `f` of period `r` with `0` in its filled set yields one of `f'` of the same period. -/
def TransferHyp : Prop :=
  ∀ f f' : QuadraticLike, f.filled = f'.filled → ∀ (r : ℕ) (g : QuadraticLike),
    IsIterateRestriction f r g → (0 : ℂ) ∈ g.filled →
      ∃ g' : QuadraticLike, IsIterateRestriction f' r g' ∧ (0 : ℂ) ∈ g'.filled

/-- **Uniqueness of the filled Julia set of a renormalization** (published, FD.2.5.3.2). -/
def UniqueFilledHyp : Prop :=
  ∀ f f' : QuadraticLike, f.filled = f'.filled → ∀ (r : ℕ) (g g' : QuadraticLike),
    IsIterateRestriction f r g → IsIterateRestriction f' r g' →
      (0 : ℂ) ∈ g.filled → (0 : ℂ) ∈ g'.filled → g.filled = g'.filled

/-- One step of the comparison: equal filled sets at the level `k` give equal relative periods. -/
theorem rel_eq_of_filled_eq (hT : TransferHyp) (C C' : RenormalizationChain c)
    (hC : C.len = ⊤) (hC' : C'.len = ⊤) {k : ℕ}
    (hk : (C.level k).filled = (C'.level k).filled) : C.rel k = C'.rel k := by
  have hlt : ∀ (D D' : RenormalizationChain c), D.len = ⊤ → D'.len = ⊤ →
      (D.level k).filled = (D'.level k).filled → ¬ D.rel k < D'.rel k := by
    intro D D' hD hD' hkD hlt
    have hkl : ((k : ℕ) : ℕ∞) < D.len := by rw [hD]; exact ENat.natCast_lt_top k
    have hkl' : ((k : ℕ) : ℕ∞) < D'.len := by rw [hD']; exact ENat.natCast_lt_top k
    have h0 : (0 : ℂ) ∈ (D.level (k + 1)).filled :=
      D.zero_mem_filled (k + 1) (by rw [hD]; exact le_top)
    obtain ⟨g', hg', h0'⟩ := hT _ _ hkD (D.rel k) _ (D.step k hkl) h0
    exact D'.first k hkl' (D.rel k) (D.two_le_rel k hkl) hlt g' hg' h0'
  rcases lt_trichotomy (C.rel k) (C'.rel k) with h | h | h
  · exact absurd h (hlt C C' hC hC' hk)
  · exact h
  · exact absurd h (hlt C' C hC' hC hk.symm)

/-- **Chain independence**: under the two published hypotheses, any two infinite chains of `c`
have the same filled Julia sets and the same relative periods at every level. -/
theorem rel_eq_of_hyps (hT : TransferHyp) (hU : UniqueFilledHyp) (C C' : RenormalizationChain c)
    (hC : C.len = ⊤) (hC' : C'.len = ⊤) :
    ∀ k, (C.level k).filled = (C'.level k).filled ∧ C.rel k = C'.rel k := by
  have hfilled : ∀ k, (C.level k).filled = (C'.level k).filled := by
    intro k
    induction k with
    | zero => rw [C.filled_zero, C'.filled_zero]
    | succ k ih =>
      have hkl : ((k : ℕ) : ℕ∞) < C.len := by rw [hC]; exact ENat.natCast_lt_top k
      have hkl' : ((k : ℕ) : ℕ∞) < C'.len := by rw [hC']; exact ENat.natCast_lt_top k
      have hrel := rel_eq_of_filled_eq hT C C' hC hC' ih
      have hstep' := C'.step k hkl'
      rw [← hrel] at hstep'
      exact hU _ _ ih (C.rel k) _ _ (C.step k hkl) hstep'
        (C.zero_mem_filled (k + 1) (by rw [hC]; exact le_top))
        (C'.zero_mem_filled (k + 1) (by rw [hC']; exact le_top))
  exact fun k => ⟨hfilled k, rel_eq_of_filled_eq hT C C' hC hC' (hfilled k)⟩

/-- **`BoundedTypeDyn c` is a property of `c`**: it holds iff every infinite chain has bounded
relative periods (under the published hypotheses). -/
theorem boundedTypeDyn_iff (hT : TransferHyp) (hU : UniqueFilledHyp) (hinf : InfinitelyRenormalizable c) :
    BoundedTypeDyn c ↔
      ∀ C : RenormalizationChain c, C.len = ⊤ → ∃ P : ℕ, ∀ k, C.rel k ≤ P := by
  constructor
  · rintro ⟨C₀, hC₀, P, hP⟩ C hC
    exact ⟨P, fun k => (rel_eq_of_hyps hT hU C C₀ hC hC₀ k).2 ▸ hP k⟩
  · intro h
    obtain ⟨C, hC⟩ := hinf
    exact ⟨C, hC, h C hC⟩

/-- **The two classes are mutually exclusive**, also when they are witnessed by different chains
(under the published hypotheses). -/
theorem not_boundedTypeDyn_and_unboundedSatelliteDyn (hT : TransferHyp) (hU : UniqueFilledHyp) :
    ¬ (BoundedTypeDyn c ∧ UnboundedSatelliteDyn c) := by
  rintro ⟨⟨C, hC, P, hP⟩, ⟨C', hC', hunb⟩⟩
  obtain ⟨k, -, hk⟩ := hunb P
  have := (rel_eq_of_hyps hT hU C C' hC hC' k).2
  rw [← this] at hk
  exact absurd (hP k) (not_le.2 hk)

/-- The polynomial-like maps of the repository (`PolynomialLike d`: simply connected domains
`U ⋐ V`, proper holomorphic of degree `d` counted by `fiberMult`) are proper holomorphic maps in the
sense of `ProperHolomorphic`, so their fibres are finite and their critical points isolated. -/
theorem PolynomialLike.properHolomorphic {d : ℕ} (f : PolynomialLike d) :
    ProperHolomorphic f.toFun f.dom f.cod :=
  ⟨f.isOpen_dom, f.isOpen_cod, f.mapsTo, f.differentiableOn, f.proper⟩

theorem PolynomialLike.finite_fibre {d : ℕ} (f : PolynomialLike d) (w : ℂ) :
    (f.dom ∩ f.toFun ⁻¹' {w}).Finite :=
  (PolynomialLike.properHolomorphic f).finite_fibre ((PolynomialLike.properHolomorphic f).nonconst_of_bounded (f.isCompact_closure_dom.isBounded.subset subset_closure)) w

theorem PolynomialLike.critical_isolated {d : ℕ} (f : PolynomialLike d) {z : ℂ} (hz : z ∈ f.dom) :
    ∀ᶠ y in nhdsWithin z {z}ᶜ, deriv f.toFun y ≠ 0 :=
  (PolynomialLike.properHolomorphic f).critical_isolated ((PolynomialLike.properHolomorphic f).nonconst_of_bounded (f.isCompact_closure_dom.isBounded.subset subset_closure)) hz

end MLC.Foundations.Form

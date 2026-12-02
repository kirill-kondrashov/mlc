import Mathlib

/-!
# Polynomial-like maps and their filled Julia sets

Dudko's survey (arXiv:2512.24171, §3.1) takes a quadratic-like map to be a degree `2` holomorphic
branched covering `f : U → V` between open discs `U ⋐ V ⋐ ℂ`, with the filled Julia set
`K_f = {z ∈ U : fⁿ(z) ∈ U for all n}` (Douady–Hubbard, *On the dynamics of polynomial-like mappings*).
The programme of `Mlc/Research/CaseTree.lean` assigns to a parameter a tower of abstract widths and
nothing ties these to maps of this kind. This module is the first layer of a dictionary from the
dynamics of `f_c` to the towers of the programme: it defines the maps and proves their elementary
topological dynamics.

* **`fiberMult f S w`**: the number of preimages of `w` in `S`, counted with multiplicity (the order of
  the zero of `f - w`), as an element of `ℕ∞`.
* **`PolynomialLike d`**: a map `f : dom → cod` with `dom`, `cod` open and simply connected,
  `closure dom` compact inside `cod`, `f` holomorphic on `dom`, proper (the preimage of a compact
  subset of `cod` is compact) and of degree `d ≥ 1` (every point of `cod` has exactly `d` preimages in
  `dom` counted with multiplicity). `QuadraticLike = PolynomialLike 2`.
* **`filled f`** is the filled Julia set; **theorems**: `filled` is compact
  (`isCompact_filled`) and equals the intersection of the nested compact sets `stage n`
  (`filled_eq_iInter`), `f` maps `filled` onto itself (`image_filled`), `filled` is completely
  invariant in `dom` (`dom_inter_preimage_filled`), and the filled Julia set of a restriction is
  contained in the filled Julia set of the map (`filled_subset_of_restrict`).

Simple connectivity of `dom` and `cod` is a field of the structure, taken in the sense of
`SimplyConnectedSpace` of the subtype. The degree is the multiplicity count, so no Riemann–Hurwitz
statement (such as the existence of a unique critical point of a degree `2` map) is used or proved.
What is not modelled: the straightening theorem and hybrid equivalence (they need quasiconformal
maps), and the connectedness of `K_f` (`K_f` is connected iff the critical point does not escape,
Douady–Hubbard).
-/

namespace MLC.Research.WDY

open Set Filter Topology Metric

noncomputable section

/-- The number of preimages of `w` in `S` under `f`, counted with multiplicity: the sum over the
points `z ∈ S` with `f z = w` of the order of vanishing of `f - w` at `z`. If the fibre is infinite
the sum is `0` (a convention of `finsum`) and the maps below are never in that case. -/
def fiberMult (f : ℂ → ℂ) (S : Set ℂ) (w : ℂ) : ℕ∞ :=
  ∑ᶠ z ∈ {z | z ∈ S ∧ f z = w}, analyticOrderAt (fun x => f x - w) z

/-- **A polynomial-like map of degree `d`** in the sense of Douady–Hubbard: a proper holomorphic map
`toFun : dom → cod` of degree `d ≥ 1` between simply connected open subsets of the plane with
`closure dom` compact inside `cod`. The domain is the `U` and the range domain the `V` of the survey. -/
structure PolynomialLike (d : ℕ) where
  dom : Set ℂ
  cod : Set ℂ
  toFun : ℂ → ℂ
  isOpen_dom : IsOpen dom
  isOpen_cod : IsOpen cod
  simplyConnected_dom : SimplyConnectedSpace dom
  simplyConnected_cod : SimplyConnectedSpace cod
  isCompact_closure_dom : IsCompact (closure dom)
  closure_dom_subset : closure dom ⊆ cod
  differentiableOn : DifferentiableOn ℂ toFun dom
  mapsTo : MapsTo toFun dom cod
  proper : ∀ K : Set ℂ, K ⊆ cod → IsCompact K → IsCompact (dom ∩ toFun ⁻¹' K)
  degree_pos : 0 < d
  degree : ∀ w ∈ cod, fiberMult toFun dom w = d

/-- A quadratic-like map: a polynomial-like map of degree `2`. -/
abbrev QuadraticLike := PolynomialLike 2

namespace PolynomialLike

variable {d : ℕ} (f : PolynomialLike d)

theorem dom_subset_cod : f.dom ⊆ f.cod :=
  subset_closure.trans f.closure_dom_subset

theorem dom_nonempty : f.dom.Nonempty := by
  haveI := f.simplyConnected_dom
  haveI : PathConnectedSpace f.dom := inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty f.dom)
  exact ⟨x.1, x.2⟩

theorem isConnected_dom : IsConnected f.dom := by
  haveI := f.simplyConnected_dom
  haveI : PathConnectedSpace f.dom := inferInstance
  exact isConnected_iff_connectedSpace.mpr inferInstance

theorem isConnected_cod : IsConnected f.cod := by
  haveI := f.simplyConnected_cod
  haveI : PathConnectedSpace f.cod := inferInstance
  exact isConnected_iff_connectedSpace.mpr inferInstance

theorem isBounded_dom : Bornology.IsBounded f.dom :=
  f.isCompact_closure_dom.isBounded.subset subset_closure

/-- Every point of the range domain has a preimage in the domain: a map of positive degree is
surjective. -/
theorem exists_preimage {w : ℂ} (hw : w ∈ f.cod) : ∃ z ∈ f.dom, f.toFun z = w := by
  have h := f.degree w hw
  by_contra hne
  push_neg at hne
  have hempty : {z | z ∈ f.dom ∧ f.toFun z = w} = ∅ := by
    ext z
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun hz => hne z hz
  have h0 : fiberMult f.toFun f.dom w = 0 := by
    unfold fiberMult
    rw [hempty]
    exact finsum_mem_empty
  rw [h0] at h
  exact absurd (by exact_mod_cast h.symm) f.degree_pos.ne'

theorem surjOn : SurjOn f.toFun f.dom f.cod := fun _ hw => f.exists_preimage hw

theorem analyticAt {z : ℂ} (hz : z ∈ f.dom) : AnalyticAt ℂ f.toFun z :=
  f.differentiableOn.analyticAt (f.isOpen_dom.mem_nhds hz)

theorem continuousOn : ContinuousOn f.toFun f.dom := f.differentiableOn.continuousOn

/-! ### The filled Julia set -/

/-- The **filled Julia set** `K_f = {z ∈ U : fⁿ(z) ∈ U for all n}` of a polynomial-like map. -/
def filled : Set ℂ := {z | z ∈ f.dom ∧ ∀ n : ℕ, f.toFun^[n] z ∈ f.dom}

theorem mem_filled_iff {z : ℂ} : z ∈ f.filled ↔ ∀ n : ℕ, f.toFun^[n] z ∈ f.dom :=
  ⟨fun h => h.2, fun h => ⟨h 0, h⟩⟩

theorem filled_subset_dom : f.filled ⊆ f.dom := fun _ h => h.1

theorem iterate_mem_filled {z : ℂ} (hz : z ∈ f.filled) (n : ℕ) : f.toFun^[n] z ∈ f.filled := by
  rw [mem_filled_iff] at hz ⊢
  intro m
  rw [← Function.iterate_add_apply]
  exact hz (m + n)

theorem mapsTo_filled : MapsTo f.toFun f.filled f.filled := fun z hz => by
  have := f.iterate_mem_filled hz 1
  simpa using this

/-- A point of the domain whose image is in the filled Julia set is in it. -/
theorem mem_filled_of_map {z : ℂ} (hz : z ∈ f.dom) (h : f.toFun z ∈ f.filled) : z ∈ f.filled := by
  rw [mem_filled_iff] at h ⊢
  intro n
  cases n with
  | zero => exact hz
  | succ n => rw [Function.iterate_succ_apply]; exact h n

/-- The filled Julia set is completely invariant in the domain: `K_f = dom ∩ f⁻¹(K_f)`. -/
theorem dom_inter_preimage_filled : f.dom ∩ f.toFun ⁻¹' f.filled = f.filled := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    exact f.mem_filled_of_map hz h
  · intro hz
    exact ⟨hz.1, f.mapsTo_filled hz⟩

/-- **The filled Julia set is mapped onto itself.** -/
theorem image_filled : f.toFun '' f.filled = f.filled := by
  refine Subset.antisymm (image_subset_iff.2 f.mapsTo_filled) ?_
  intro w hw
  obtain ⟨z, hz, hzw⟩ := f.exists_preimage (f.dom_subset_cod hw.1)
  refine ⟨z, f.mem_filled_of_map hz (hzw ▸ hw), hzw⟩

/-- The nested compact sets of the intersection formula: `stage 0 = cl U` and
`stage (n+1) = U ∩ f⁻¹(stage n)`. -/
def stage : ℕ → Set ℂ
  | 0 => closure f.dom
  | n + 1 => f.dom ∩ f.toFun ⁻¹' stage n

theorem stage_subset_cod : ∀ n, f.stage n ⊆ f.cod
  | 0 => f.closure_dom_subset
  | _ + 1 => inter_subset_left.trans f.dom_subset_cod

theorem isCompact_stage : ∀ n, IsCompact (f.stage n)
  | 0 => f.isCompact_closure_dom
  | n + 1 => f.proper _ (f.stage_subset_cod n) (isCompact_stage n)

theorem stage_succ_subset (n : ℕ) : f.stage (n + 1) ⊆ f.stage n := by
  induction n with
  | zero => exact inter_subset_left.trans subset_closure
  | succ n ih => exact fun z hz => ⟨hz.1, ih hz.2⟩

theorem antitone_stage : Antitone f.stage := antitone_nat_of_succ_le f.stage_succ_subset

/-- **The filled Julia set is the intersection of the compact sets `stage n`.** It is the set of
points whose `n`-th iterates lie in the domain for every `n`, the Douady–Hubbard formula
`K_f = ⋂ f^{-n}(U)`. -/
theorem filled_eq_iInter : f.filled = ⋂ n, f.stage n := by
  ext z
  constructor
  · intro hz
    refine mem_iInter.2 fun n => ?_
    induction n generalizing z with
    | zero => exact subset_closure hz.1
    | succ n ih => exact ⟨hz.1, ih _ (f.mapsTo_filled hz)⟩
  · intro hz
    have hz' := mem_iInter.1 hz
    have hdom : ∀ y ∈ ⋂ n, f.stage n, y ∈ f.dom := fun y hy => (mem_iInter.1 hy 1).1
    have hmap : ∀ y ∈ ⋂ n, f.stage n, f.toFun y ∈ ⋂ n, f.stage n := by
      intro y hy
      refine mem_iInter.2 fun n => ?_
      exact (mem_iInter.1 hy (n + 1)).2
    refine (f.mem_filled_iff).2 fun n => hdom _ ?_
    induction n with
    | zero => exact hz
    | succ n ih => rw [Function.iterate_succ_apply']; exact hmap _ ih

/-- **The filled Julia set is compact.** -/
theorem isCompact_filled : IsCompact f.filled := by
  rw [f.filled_eq_iInter]
  exact (f.isCompact_stage 0).of_isClosed_subset
    (isClosed_iInter fun n => (f.isCompact_stage n).isClosed) (iInter_subset _ 0)

theorem isClosed_filled : IsClosed f.filled := f.isCompact_filled.isClosed

theorem isBounded_filled : Bornology.IsBounded f.filled := f.isCompact_filled.isBounded

/-- The filled Julia set is a subset of the closure of the domain, and in fact of the domain. -/
theorem filled_subset_closure_dom : f.filled ⊆ closure f.dom :=
  f.filled_subset_dom.trans subset_closure

/-- The filled Julia set is a compact subset of the range domain. -/
theorem filled_subset_cod : f.filled ⊆ f.cod := f.filled_subset_dom.trans f.dom_subset_cod

/-! ### Restrictions -/

/-- **The filled Julia set of a restriction lies in the filled Julia set.** If `g` is defined on a
subset of the domain of `f` and agrees with `f` there, every point whose `g`-orbit stays in `g.dom`
has an `f`-orbit that stays in `f.dom`. -/
theorem filled_subset_of_restrict {e : ℕ} (g : PolynomialLike e) (hdom : g.dom ⊆ f.dom)
    (heq : ∀ z ∈ g.dom, g.toFun z = f.toFun z) : g.filled ⊆ f.filled := by
  have key : ∀ z ∈ g.filled, ∀ n, g.toFun^[n] z = f.toFun^[n] z := by
    intro z hz n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact heq _ ((g.mem_filled_iff).1 hz n)
  intro z hz
  refine (f.mem_filled_iff).2 fun n => ?_
  rw [← key z hz n]
  exact hdom ((g.mem_filled_iff).1 hz n)

/-- The preimage of a compact subset of the range domain is compact; as `dom` is open this makes
the preimage a compact subset of `dom` that is closed in `cod`. -/
theorem isCompact_preimage {K : Set ℂ} (hK : K ⊆ f.cod) (hKc : IsCompact K) :
    IsCompact (f.dom ∩ f.toFun ⁻¹' K) :=
  f.proper K hK hKc

/-- At a point of the domain the map is analytic. -/
theorem differentiableAt {z : ℂ} (hz : z ∈ f.dom) : DifferentiableAt ℂ f.toFun z :=
  f.differentiableOn.differentiableAt (f.isOpen_dom.mem_nhds hz)

/-- **The elementary topological dynamics of the filled Julia set, in one statement**: it is the
intersection of the nested compact sets `stage n`, it is compact, it is mapped onto itself, it is
completely invariant in the domain, and the filled Julia set of a restriction lies in it. -/
theorem filled_spec :
    f.filled = ⋂ n, f.stage n ∧ IsCompact f.filled ∧ f.toFun '' f.filled = f.filled ∧
      f.dom ∩ f.toFun ⁻¹' f.filled = f.filled ∧
      ∀ {e : ℕ} (g : PolynomialLike e), g.dom ⊆ f.dom → (∀ z ∈ g.dom, g.toFun z = f.toFun z) →
        g.filled ⊆ f.filled :=
  ⟨f.filled_eq_iInter, f.isCompact_filled, f.image_filled, f.dom_inter_preimage_filled,
    fun g h1 h2 => f.filled_subset_of_restrict g h1 h2⟩

end PolynomialLike

end

end MLC.Research.WDY

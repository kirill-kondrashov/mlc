import Mlc.Research.VirtualMolecule
import Mlc.Foundations.FFormProperFibre
/-!
# A faithful virtual Julia nest

The structure `VirtualJuliaNest c` of `Mlc/Research/VirtualMolecule.lean` asks that each small
Julia set be a nonempty compact, totally disconnected, perfect subset of `J_c` and that the
critical windows lie in `J_c`, but it ties the small Julia sets neither to each other nor to the
dynamics (register entry R237, audit node V.9.11). This file defines, next to it and without
changing it, the structure `FaithfulVirtualJuliaNest c` that adds:

* **the tie to a quadratic-like family**: periods `P n`, domains `U n ⊆ V n` with `closure (U n) ⊆ V n`
  and `V n` bounded, `f_c^{P n} : U n → V n` proper holomorphic (`ProperHolomorphic`), the periods
  dividing each other and increasing, and the small Julia set equal to the filled Julia set
  `{z | (f_c^{P n})^j z ∈ U n ∀ j}` of the restriction (for a Cantor small Julia set the filled and
  the Julia set coincide);
* **hulls chosen as data and nested**: compact connected `hull n ⊆ J_c` containing the small Julia
  set and the window, with `hull (n+1) ⊆ hull n` (this avoids the non-unique minimal hull of
  V.9.6);
* **windows with `stop > start`** at return times of the critical orbit to `U n`, and the partial
  invariance `f_c^{stop - start}(invariantPart n) ⊆ hull n`.

Results:

* `FaithfulVirtualJuliaNest.toVirtualJuliaNest`: the faithful nest embeds into the old one
  (forgetting the new fields);
* `FaithfulVirtualJuliaNest.smallJulia_subset_hull`: nestedness: `smallJulia m ⊆ hull n` for
  `n ≤ m`; `hull_antitone`;
* `VirtualJuliaNest.oneWindow` and `oneWindow_not_faithful`: the converse embedding fails: every old
  nest gives an old nest with the same small Julia sets and one-point windows `start = stop`,
  which extends to no faithful nest (V.9.7);
* `VirtualJuliaNest.constant`: every old nest gives an old nest whose small Julia sets are all
  equal to the first one (the constant nest of V.6.2.1): the old structure carries no nestedness
  of the small Julia sets along their generations.

Existence of faithful nests at the parameters of the virtual Molecule is the open content of the
register entries R92 and R160 and is not claimed here.
-/

namespace MLC.Foundations.Form

open Set MLC.Research MLC.Quadratic

/-- **A faithful virtual Julia nest** of `f_c`. -/
structure FaithfulVirtualJuliaNest (c : ℂ) extends VirtualJuliaNest c where
  /-- the periods of the renormalizations -/
  period : ℕ → ℕ
  period_pos : ∀ n, 0 < period n
  period_dvd : ∀ n, period n ∣ period (n + 1)
  period_lt : ∀ n, period n < period (n + 1)
  /-- the domain and the range of the quadratic-like restriction `f_c^{P n} : U n → V n` -/
  dom : ℕ → Set ℂ
  cod : ℕ → Set ℂ
  closure_dom_subset : ∀ n, closure (dom n) ⊆ cod n
  cod_bounded : ∀ n, Bornology.IsBounded (cod n)
  proper : ∀ n, ProperHolomorphic ((fc c)^[period n]) (dom n) (cod n)
  /-- the small Julia set is the filled Julia set of the restriction -/
  smallJulia_eq : ∀ n, smallJulia n = {z | ∀ j, ((fc c)^[period n])^[j] z ∈ dom n}
  /-- the hulls, as data -/
  hull : ℕ → Set ℂ
  hull_compact : ∀ n, IsCompact (hull n)
  hull_connected : ∀ n, IsConnected (hull n)
  generating_subset_hull : ∀ n, smallJulia n ∪ CriticalOrbitWindow c returns n ⊆ hull n
  hull_subset_julia : ∀ n, hull n ⊆ J c
  /-- nestedness -/
  hull_nested : ∀ n, hull (n + 1) ⊆ hull n
  /-- windows of positive length at return times to `U n` -/
  start_lt_stop : ∀ n, returns.start n < returns.stop n
  start_mem_dom : ∀ n, orbit c 0 (returns.start n) ∈ dom n
  stop_mem_dom : ∀ n, orbit c 0 (returns.stop n) ∈ dom n
  /-- partial invariance -/
  partialInvariance :
    ∀ n, MapsTo ((fc c)^[returns.stop n - returns.start n]) (invariantPart n) (hull n)

namespace FaithfulVirtualJuliaNest

variable {c : ℂ} (F : FaithfulVirtualJuliaNest c)

/-- The hulls decrease. -/
theorem hull_antitone {n m : ℕ} (h : n ≤ m) : F.hull m ⊆ F.hull n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact (F.hull_nested _).trans ih

/-- **Nestedness**: the small Julia sets of the later generations lie in the earlier hulls. -/
theorem smallJulia_subset_hull {n m : ℕ} (h : n ≤ m) : F.smallJulia m ⊆ F.hull n :=
  (subset_union_left.trans (F.generating_subset_hull m)).trans (F.hull_antitone h)

/-- The windows of the later generations lie in the earlier hulls. -/
theorem window_subset_hull {n m : ℕ} (h : n ≤ m) :
    CriticalOrbitWindow c F.returns m ⊆ F.hull n :=
  (subset_union_right.trans (F.generating_subset_hull m)).trans (F.hull_antitone h)

/-- The small Julia set is forward invariant under the return map. -/
theorem mapsTo_smallJulia (n : ℕ) :
    MapsTo ((fc c)^[F.period n]) (F.smallJulia n) (F.smallJulia n) := by
  intro z hz
  rw [F.smallJulia_eq] at hz ⊢
  intro j
  have := hz (j + 1)
  rwa [Function.iterate_succ_apply] at this

/-- The small Julia set lies in the domain of the quadratic-like restriction. -/
theorem smallJulia_subset_dom (n : ℕ) : F.smallJulia n ⊆ F.dom n := by
  intro z hz
  rw [F.smallJulia_eq] at hz
  simpa using hz 0

/-- The hull is a continuum hull in the filled Julia set, as the minimal carrier of the old
structure. -/
theorem hull_subset_filled (n : ℕ) : F.hull n ⊆ K c :=
  (F.hull_subset_julia n).trans (julia_subset_filled_julia c)

end FaithfulVirtualJuliaNest

namespace VirtualJuliaNest

variable {c : ℂ}

/-- The first-return schedule with one-point windows `start = stop = start n`. -/
def oneWindowSchedule (R : FirstReturnSchedule) : FirstReturnSchedule where
  start := R.start
  stop := R.start
  start_le_stop := fun _ => le_rfl
  disjoint_successive := fun n => lt_of_le_of_lt (R.start_le_stop n) (R.disjoint_successive n)

lemma window_oneWindow_subset (R : FirstReturnSchedule) (n : ℕ) :
    CriticalOrbitWindow c (oneWindowSchedule R) n ⊆ CriticalOrbitWindow c R n := by
  rintro _ ⟨j, hj, rfl⟩
  refine ⟨j, ⟨hj.1, hj.2.trans (R.start_le_stop n)⟩, rfl⟩

/-- **One-point windows**: every old nest gives an old nest with the same small Julia sets and
the windows shrunk to their first point. -/
def oneWindow (V : VirtualJuliaNest c) : VirtualJuliaNest c where
  smallJulia := V.smallJulia
  returns := oneWindowSchedule V.returns
  parameter_mem := V.parameter_mem
  smallJulia_nonempty := V.smallJulia_nonempty
  smallJulia_compact := V.smallJulia_compact
  smallJulia_totallyDisconnected := V.smallJulia_totallyDisconnected
  smallJulia_no_isolated := V.smallJulia_no_isolated
  smallJulia_subset_julia := V.smallJulia_subset_julia
  critical_window_subset_julia := fun n =>
    (window_oneWindow_subset V.returns n).trans (V.critical_window_subset_julia n)
  invariantPart := V.invariantPart
  critical_window_subset_invariant := fun n =>
    (window_oneWindow_subset V.returns n).trans (V.critical_window_subset_invariant n)

/-- **The old structure does not embed into the faithful one**: the one-point-window nest of any
old nest extends to no faithful nest. -/
theorem oneWindow_not_faithful (V : VirtualJuliaNest c) :
    ¬ ∃ F : FaithfulVirtualJuliaNest c, F.toVirtualJuliaNest = oneWindow V := by
  rintro ⟨F, hF⟩
  have h := F.start_lt_stop 0
  rw [hF] at h
  exact lt_irrefl _ h

/-- **The constant nest**: every old nest gives an old nest whose small Julia sets are all equal
to the first one, with the same windows. -/
def constant (V : VirtualJuliaNest c) : VirtualJuliaNest c where
  smallJulia := fun _ => V.smallJulia 0
  returns := V.returns
  parameter_mem := V.parameter_mem
  smallJulia_nonempty := fun _ => V.smallJulia_nonempty 0
  smallJulia_compact := fun _ => V.smallJulia_compact 0
  smallJulia_totallyDisconnected := fun _ => V.smallJulia_totallyDisconnected 0
  smallJulia_no_isolated := fun _ => V.smallJulia_no_isolated 0
  smallJulia_subset_julia := fun _ => V.smallJulia_subset_julia 0
  critical_window_subset_julia := V.critical_window_subset_julia
  invariantPart := V.invariantPart
  critical_window_subset_invariant := V.critical_window_subset_invariant

theorem constant_smallJulia (V : VirtualJuliaNest c) (n : ℕ) :
    (constant V).smallJulia n = V.smallJulia 0 := rfl

end VirtualJuliaNest

end MLC.Foundations.Form

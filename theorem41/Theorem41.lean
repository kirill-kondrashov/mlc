module

public import MLC.Main

@[expose] public section

/-! # Theorem 4.1 of the preprint: the Mandelbrot set is locally connected

The proof of Theorem 4.1 in `docs/independent/ch_conclusion.tex`, step by step. Fix `c ∈ M`.

* `c` is not infinitely renormalizable: the theorem of Yoccoz [Hub93] (`yoccoz`).
* Otherwise `c` has a nest of levels (Lemma 2.1, `TuningData.InfRen.exists_itin`), and one of
  * infinitely many primitive levels: the levels shrink (`shrink_primitive`);
  * finitely many primitive levels, bounded relative periods: the theorem of Dudko and Lyubich
    [DL23, Theorem B] (`dudkoLyubich`);
  * finitely many primitive levels, unbounded relative periods: the levels shrink along the
    satellite records (`shrink_satellite`).
  In the last two cases the nest is straightened once at its last primitive level (Lemma 2.2),
  and the result is carried back through the fixed prefix (Lemma 2.5, `lcAt_of_tail`).
* The closing step: local connectivity at every point gives `LocallyConnectedSpace` (`closing`).

The cited inputs are the theorems of K. Kurik's Lean library `MLC`
(https://github.com/KaarelKurik/mandelbrot-mlc, Apache-2.0), pinned in `lakefile.toml`:
the tuning maps of Douady and Hubbard (`Tn.dht`), the theorem of Yoccoz (`Bd.yoc_countable`, with
a countable exceptional set that `Bd.lcAt_of_countable` removes), the primitive size bound of
[Jas26a, Theorem 1.1], the satellite record bounds of [Jas26b] and rigidity of satellite nests
of bounded type (`Bus.dlfib_of_wave`). In the paper the shrinking in the primitive and satellite
cases comes from the two-point criterion of Section 3; here it comes from these size bounds. -/

open Set Filter Topology Metric

namespace MLC.Theorem41
open MLC.Bd MLC.Wr

/-- **The closing step of Theorem 4.1.** If every point has arbitrarily small connected
neighbourhoods, the space is locally connected. -/
theorem closing {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected V) : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨V, hV, hVU, hc⟩ := h x U hU
  exact ⟨V, hV, hc.isPreconnected, hVU⟩

/-- The tuning maps of Douady and Hubbard, prime small copies and their straightenings. -/
noncomputable abbrev T : TuningData := Tn.TT Tn.dht

/-- The facts about the levels used below: tuning, renormalization, [Jas26a, Theorem 1.1] and
[Jas26b, Theorems 1.2, 1.3]. -/
theorem inputs : Out₀ T :=
  Bd.out₁_of Tn.dht (Ly.lyu417B_graphs (Lg.graphs Ly.matingF Ly.uniqLine))
    fun F => Ly.transverseB (Lg.graphs Ly.matingF Ly.uniqLine) F.renorm F.fin F.period

/-- **[Hub93] (Yoccoz).** `M` is locally connected at each parameter that is not infinitely
renormalizable, outside a countable set. -/
theorem yoccoz : ∃ E : Set M, E.Countable ∧ ∀ c ∉ E, ¬ T.InfRen c → LCAt c :=
  Bd.yoc_countable inputs.ren Yoc.core (Tr.ren Tn.dht inputs)

/-- **[DL23, Theorem B] (Dudko and Lyubich)** for nests that are satellite from `M` with relative
periods at most `b`: such a parameter is the only one in its small copies. -/
theorem dudkoLyubich (b : ℕ) : DLFib b := Bus.dlfib_of_wave waveBd b

/-- The size bounds of the primitive and the satellite levels. -/
theorem sizes : ∃ rot, SizeClaims T rot := by
  obtain ⟨rot, θ, C, p₀, h0, h1, hrec⟩ := inputs.record
  exact ⟨rot, inputs.primitive, θ, C, p₀, h0, h1,
    fun l hl n hn hp hr => hrec l hl n hn hp fun k hk => (hr k hk).le⟩

/-- **The nest step with Lemma 2.5 (fixed prefix).** If a tail of the nest of `c` shrinks,
`M` is locally connected at `c`. -/
theorem lcAt_of_tail {c : M} {l : ℕ → T.P} (hl : T.Itin c l) (s : ℕ)
    (h : ∀ ε > 0, ∃ n, ∀ x ∈ T.copy (T.pre (fun k => l (s + k)) n),
      ∀ y ∈ T.copy (T.pre (fun k => l (s + k)) n), ‖(x : ℂ) - y‖ ≤ ε) : LCAt c :=
  inputs.fiber c l hl fun c' hc' => by
    obtain ⟨d, rfl, hd⟩ := shift s hl
    obtain ⟨d', rfl, hd'⟩ := shift s hc'
    rw [unique_of_small h hd hd']

/-- **Theorem 4.1 at an infinitely renormalizable parameter.** -/
theorem lcAt_of_infRen {c : M} (hc : T.InfRen c) : LCAt c := by
  obtain ⟨rot, Sz⟩ := sizes
  obtain ⟨l, hl⟩ := hc.exists_itin T
  by_cases hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)
  · -- infinitely many primitive levels
    exact inputs.fiber c l hl fun c' hc' =>
      unique_of_small (shrink_primitive inputs.tuning Sz hp) hl hc'
  simp only [not_frequently, not_not, eventually_atTop] at hp
  obtain ⟨r, hr⟩ := hp
  by_cases hb : ∃ b, ∀ k, T.period (l (r + k)) ≤ b
  · -- bounded relative periods after the last primitive level
    obtain ⟨b, hb⟩ := hb
    refine inputs.fiber c l hl fun c' hc' => ?_
    obtain ⟨d, rfl, hd⟩ := shift r hl
    obtain ⟨d', rfl, hd'⟩ := shift r hc'
    rw [dudkoLyubich b d d' (satFrom_zero (Tn.sys Tn.dht) Tn.dht inputs.ren hd
        fun n => hr _ (by omega))
      (T.feigType_of_bounded (inputs.level_mem d _ hd) hb fun m hm => hm.1.le)
      ((sameCopies_iff (Tn.sys Tn.dht) Tn.dht inputs.ren hd).2 hd')]
  · -- unbounded relative periods: the satellite records
    push Not at hb
    exact lcAt_of_tail hl r (shrink_satellite inputs.tuning Sz (fun n => hr _ (by omega)) hb)

/-- `M` is locally connected at each of its points. -/
theorem lcAt_all (c : M) : LCAt c := by
  obtain ⟨E, hE, hY⟩ := yoccoz
  refine Bd.lcAt_of_countable Btt.conn_M hE (fun d hdE => ?_) c
  by_cases hd : T.InfRen d
  · exact lcAt_of_infRen hd
  · exact hY d hdE hd

/-- **Theorem 4.1.** The Mandelbrot set is locally connected. -/
theorem theorem_4_1 : LocallyConnectedSpace
    {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} :=
  closing (X := M) fun c U hU => lcAt_all c U hU

end MLC.Theorem41

import Mlc.Research.VirtualNest
import Mlc.Research.Consistency

/-!
# Lemma VT is open local connectivity at the virtual parameters with a bound

`Geometry.VirtualTransfer` (Lemma VT of Problem 4.4) asks, at every boundary parameter `c` of the
virtual Molecule that has a degeneration bound `B` on its virtual levels, for a parameter
realization of the canonical budget of `B`: a connected nest of open pieces around `c` in `M` with
the separation estimate.  `VirtualTransfer.lean`-side facts of the repository
(`Geometry.virtualTransfer_iff_virtualNest`) say that this is the same as a connected nest with
divergent moduli.  This module proves the third reformulation, the one that makes Lemma VT a
statement about the topology of `M`:

* **`OpenLC S c`** (Mathlib's pointwise form of local connectivity): the neighbourhood filter of `c`
  in the subspace `S` has a basis of open connected sets.
* **`openLC_of_kernel_eq_singleton`**: a connected nest whose kernel is `{c}` gives `OpenLC S c`.
* **`exists_shrinkingNest_of_openLC`**: `OpenLC S c` gives a connected nest of open pieces of the
  plane with closures in the balls `B(c, 1/(n+1))` (the pointwise form of
  `exists_shrinkingNest_of_locallyConnectedSpace`).
* **`Geometry.virtualTransfer_iff_virtualOpenLC`**: Lemma VT holds if and only if `M` is open
  locally connected (in the sense above) at every boundary parameter of the virtual Molecule that
  has a degeneration bound on its virtual levels.

What this does not say: Lemma VT is not proved, and no a priori control enters.  The equivalence is
for every dictionary `G`; the hypothesis "has a degeneration bound on its virtual levels" is the
only place where the dictionary is used, so the open Problem 4.4 (a priori control of the virtual
levels) sits on the hypothesis side, and Lemma VT carries the content of MLC at the virtual
parameters with a bound.  The connected-im-kleinen form `LocallyConnectedAtSet` of the repository
is weaker than `OpenLC` at a single point, and is equivalent to it when imposed at all points of a
set (`locallyConnectedSpace_iff_connected_subsets` against
`LocallyConnectedSpace.open_connected_basis` in Mathlib).
-/

namespace MLC.Research.WVT

open Set Filter Topology Metric

noncomputable section

/-- **Open local connectivity of `S` at `c`**: every neighbourhood of `c` in `S` contains an open
connected neighbourhood of `c`. This is the pointwise form of Mathlib's
`LocallyConnectedSpace.open_connected_basis`. -/
def OpenLC (S : Set ℂ) (c : S) : Prop :=
  (𝓝 c).HasBasis (fun s : Set S => IsOpen s ∧ c ∈ s ∧ IsConnected s) id

/-- Open local connectivity at `c` gives the weaker connected-im-kleinen statement used by the
repository. -/
theorem OpenLC.locallyConnectedAtSet {S : Set ℂ} {c : S} (h : OpenLC S c) :
    LocallyConnectedAtSet S c := by
  intro U hU
  obtain ⟨s, ⟨hs, hcs, hconn⟩, hsU⟩ := h.mem_iff.1 hU
  exact ⟨s, hs.mem_nhds hcs, hconn.isPreconnected, hsU⟩

/-- **A connected nest with kernel `{c}` gives open local connectivity at `c`.** The relative pieces
are open, connected, contain `c`, and are cofinal in the neighbourhood filter. -/
theorem openLC_of_kernel_eq_singleton {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c) (hc : c ∈ S)
    (hker : D.kernel = {c}) : OpenLC S ⟨c, hc⟩ := by
  refine ⟨fun t => ?_⟩
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := D.relativePiece_cofinal hc hker t ht
    refine ⟨D.relativePiece n, ⟨D.relativePiece_open n, D.relativePiece_contains hc n, ?_⟩, hn⟩
    exact ⟨⟨⟨c, hc⟩, D.relativePiece_contains hc n⟩, D.relativePiece_preconnected n⟩
  · rintro ⟨s, ⟨hs, hcs, -⟩, hst⟩
    exact mem_of_superset (hs.mem_nhds hcs) hst

/-- **Open local connectivity at `c` gives a shrinking nest of open connected pieces.** The pieces
are open sets of the plane that meet `S` in a connected set, and their closures lie in the balls of
radius `1/(n+1)`. This is the pointwise form of `exists_shrinkingNest_of_locallyConnectedSpace`; the
proof is the same, with the basis hypothesis in place of the instance. -/
theorem exists_shrinkingNest_of_openLC {S : Set ℂ} {c : ℂ} (hc : c ∈ S)
    (hb : OpenLC S ⟨c, hc⟩) :
    ∃ D : ConnectedNest S c,
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε := by
  set c' : S := ⟨c, hc⟩ with hc'
  obtain ⟨x, hx, hbasis⟩ := hb.exists_antitone_subbasis
  have hsmall : ∀ n : ℕ, ∃ i, x i ⊆ Subtype.val ⁻¹' ball c (1 / ((n : ℝ) + 1)) := fun n => by
    have hmem : Subtype.val ⁻¹' ball c (1 / ((n : ℝ) + 1)) ∈ 𝓝 c' :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds c (by positivity))
    exact hbasis.mem_iff.1 hmem
  choose i hi using hsmall
  let j : ℕ → ℕ := fun n => (Finset.range (n + 1)).sup i
  have hj : Monotone j := fun m n hmn =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  have hij : ∀ n, i n ≤ j n := fun n => Finset.le_sup (f := i) (Finset.self_mem_range_succ n)
  let y : ℕ → Set S := fun n => x (j n)
  have hy_anti : Antitone y := fun m n hmn => hbasis.antitone (hj hmn)
  have hy_small : ∀ n, y n ⊆ Subtype.val ⁻¹' ball c (1 / ((n : ℝ) + 1)) :=
    fun n => (hbasis.antitone (hij n)).trans (hi n)
  choose t ht using fun n =>
    (Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff).1 (hx (j n)).1
  let piece : ℕ → Set ℂ := fun n =>
    (⋂ k ∈ Finset.range (n + 1), t k) ∩ ball c (1 / ((n : ℝ) + 1))
  have htrace : ∀ n, piece n ∩ S = Subtype.val '' y n := by
    intro n
    ext z
    constructor
    · rintro ⟨⟨hz1, -⟩, hzS⟩
      have hzt : z ∈ t n := Set.mem_iInter₂.1 hz1 n (Finset.self_mem_range_succ n)
      refine ⟨⟨z, hzS⟩, ?_, rfl⟩
      rw [show y n = Subtype.val ⁻¹' t n from (ht n).2.symm]
      exact hzt
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨?_, ?_⟩, w.2⟩
      · refine Set.mem_iInter₂.2 fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hwk : w ∈ y k := hy_anti hkn hw
        rw [show y k = Subtype.val ⁻¹' t k from (ht k).2.symm] at hwk
        exact hwk
      · exact hy_small n hw
  have hradius : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let D : ConnectedNest S c :=
    { piece := piece
      open_piece := fun n =>
        (isOpen_biInter_finset fun k _ => (ht k).1).inter isOpen_ball
      contains := fun n => by
        refine ⟨Set.mem_iInter₂.2 fun k _ => ?_, mem_ball_self (by positivity)⟩
        have hck : c' ∈ y k := (hx (j k)).2.1
        rw [show y k = Subtype.val ⁻¹' t k from (ht k).2.symm] at hck
        exact hck
      connected := fun n => by
        rw [htrace n]
        exact (hx (j n)).2.2.image _ continuous_subtype_val.continuousOn
      compact_closure := fun n => by
        refine (isCompact_closedBall c 1).of_isClosed_subset isClosed_closure ?_
        refine closure_minimal ?_ isClosed_closedBall
        exact inter_subset_right.trans
          ((ball_subset_ball (hradius n)).trans ball_subset_closedBall)
      nested := fun n z hz => by
        refine ⟨Set.mem_iInter₂.2 fun k hk => ?_, ?_⟩
        · exact Set.mem_iInter₂.1 hz.1 k
            (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hk)))
        · refine ball_subset_ball (one_div_le_one_div_of_le (by positivity) ?_) hz.2
          push_cast
          linarith }
  refine ⟨D, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  have hr : 1 / ((n : ℝ) + 1) < ε :=
    lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
  exact (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
    isClosed_closedBall).trans (closedBall_subset_ball hr)

/-- **Open local connectivity at `c` realizes every budget.** The shrinking nest satisfies the
separation estimate of every cost sequence. -/
theorem nonempty_realization_of_openLC {S : Set ℂ} {c : ℂ} (hc : c ∈ S) (h : OpenLC S ⟨c, hc⟩)
    (b : ReturnBudget) : Nonempty (ParameterRealization S c b) := by
  obtain ⟨D, hD⟩ := exists_shrinkingNest_of_openLC hc h
  exact ⟨⟨D, D.separationEstimate_of_shrinking hD b.cost⟩⟩

/-- **A realization of a budget with divergent costs gives open local connectivity.** -/
theorem openLC_of_realization {S : Set ℂ} {c : ℂ} (hc : c ∈ S) {b : ReturnBudget}
    (hb : b.LinearLossControl) (R : ParameterRealization S c b) : OpenLC S ⟨c, hc⟩ :=
  openLC_of_kernel_eq_singleton R.nest hc
    (R.nest.kernel_eq_singleton R.separation (b.unbounded_of_linearLossControl hb))

/-- **Open local connectivity at `c` and at all points of `S` is local connectivity of `S`.** -/
theorem locallyConnectedSpace_of_openLC {S : Set ℂ} (h : ∀ c : S, OpenLC S c) :
    LocallyConnectedSpace S :=
  ⟨fun x => h x⟩

/-- **Open local connectivity at an interior point.** Small balls inside `S` form a basis of open
connected neighbourhoods. -/
theorem openLC_of_mem_interior {S : Set ℂ} {c : ℂ} (hc : c ∈ S) (hi : c ∈ interior S) :
    OpenLC S ⟨c, hc⟩ := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hi
  have hballS : ball c r₀ ⊆ S := hball.trans interior_subset
  refine ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    have hr : 0 < min ε r₀ := lt_min hε hr₀
    refine ⟨ball (⟨c, hc⟩ : S) (min ε r₀), ⟨isOpen_ball, mem_ball_self hr, ?_⟩, ?_⟩
    · exact ⟨⟨⟨c, hc⟩, mem_ball_self hr⟩,
        subtype_ball_preconnected hc ((ball_subset_ball (min_le_right _ _)).trans hballS)⟩
    · exact (ball_subset_ball (min_le_left _ _)).trans hεt
  · rintro ⟨s, ⟨hs, hcs, -⟩, hst⟩
    exact mem_of_superset (hs.mem_nhds hcs) hst

namespace Geometry

variable (G : MLC.Research.Geometry)

/-- **Lemma VT as a statement about the topology of `M`.** At every boundary parameter `c` of the
virtual Molecule whose virtual tower has a degeneration bound, `M` is open locally connected at `c`. -/
def VirtualOpenLC : Prop :=
  ∀ c : ℂ, ∀ hc : c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    G.IsVirtual c → ∀ (B : ℝ), 0 < B → (∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
      OpenLC MLC.Quadratic.MandelbrotSet ⟨c, hc⟩

/-- Lemma VT gives open local connectivity of `M` at the virtual parameters with a bound. -/
theorem virtualOpenLC_of_virtualTransfer (h : G.VirtualTransfer) : VirtualOpenLC G := by
  intro c hc hi hv B hB hbound
  obtain ⟨R⟩ := h c hc hi hv B hB hbound
  exact openLC_of_realization hc (ReturnBudget.ofBound_linearLossControl B hB) R

/-- Open local connectivity of `M` at the virtual parameters with a bound gives Lemma VT. -/
theorem virtualTransfer_of_virtualOpenLC (h : VirtualOpenLC G) : G.VirtualTransfer := by
  intro c hc hi hv B hB hbound
  exact nonempty_realization_of_openLC hc (h c hc hi hv B hB hbound) _

/-- **Lemma VT is equivalent to open local connectivity of `M` at the virtual parameters with a
bound.** -/
theorem virtualTransfer_iff_virtualOpenLC : G.VirtualTransfer ↔ VirtualOpenLC G :=
  ⟨virtualOpenLC_of_virtualTransfer G, virtualTransfer_of_virtualOpenLC G⟩

/-- **The moduli form of Lemma VT is equivalent to open local connectivity of `M` at the virtual
parameters with a bound.** Together with `virtualTransfer_iff_virtualNest` the three statements
Lemma VT, the nest with divergent moduli, and open local connectivity coincide. -/
theorem virtualNest_iff_virtualOpenLC : G.VirtualNest ↔ VirtualOpenLC G :=
  (G.virtualTransfer_iff_virtualNest).symm.trans (virtualTransfer_iff_virtualOpenLC G)

/-- **MLC gives Lemma VT's topological form at every virtual parameter.** -/
theorem virtualOpenLC_of_mlc (h : LocallyConnectedSpace MLC.Quadratic.MandelbrotSet) :
    VirtualOpenLC G := fun c hc _ _ _ _ _ => h.open_connected_basis ⟨c, hc⟩

/-- **The three formulations of Lemma VT.** Lemma VT is equivalent to the nest with divergent moduli
(the repository), and the nest is equivalent to open local connectivity at the virtual parameters
with a bound. -/
theorem virtualTransfer_nest_openLC :
    (G.VirtualTransfer ↔ G.VirtualNest) ∧ (G.VirtualNest ↔ VirtualOpenLC G) :=
  ⟨G.virtualTransfer_iff_virtualNest, virtualNest_iff_virtualOpenLC G⟩

/-- A dictionary gives every boundary parameter of `M` a virtual class and a degeneration bound
on its virtual tower. -/
def VirtualCover : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    G.IsVirtual c ∧ ∃ B : ℝ, 0 < B ∧ ∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B

/-- **For a dictionary that covers the boundary virtually, open local connectivity at the virtual
parameters is MLC.** Interior points are locally connected, and the boundary points are the virtual
ones. -/
theorem locallyConnectedSpace_of_virtualOpenLC (hcov : VirtualCover G) (h : VirtualOpenLC G) :
    LocallyConnectedSpace MLC.Quadratic.MandelbrotSet := by
  refine locallyConnectedSpace_of_openLC fun c => ?_
  by_cases hi : c.1 ∈ interior MLC.Quadratic.MandelbrotSet
  · exact openLC_of_mem_interior c.2 hi
  · obtain ⟨hv, B, hB, hbound⟩ := hcov c.1 c.2 hi
    exact h c.1 c.2 hi hv B hB hbound

/-- **Lemma VT is MLC for a dictionary that covers the boundary virtually.** -/
theorem virtualTransfer_iff_mlc_of_cover (hcov : VirtualCover G) :
    G.VirtualTransfer ↔ LocallyConnectedSpace MLC.Quadratic.MandelbrotSet :=
  (virtualTransfer_iff_virtualOpenLC G).trans
    ⟨locallyConnectedSpace_of_virtualOpenLC G hcov, virtualOpenLC_of_mlc G⟩

end Geometry

end

end MLC.Research.WVT

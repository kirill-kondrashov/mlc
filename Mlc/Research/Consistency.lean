import Mlc.ProgrammeRoot
import Mlc.Research.NestModulus

/-!
# The programme is consistent with MLC

Every statement of the programme that concludes with a parameter realization is a consequence of the
local connectivity of `M`, for every dictionary: a locally connected set has, around each of its
points, a nest of connected open pieces whose closures shrink to the point, and the pieces of a
shrinking nest satisfy the separation estimate of every budget
(`ConnectedNest.separationEstimate_of_shrinking`). So `Geometry.Transfer`, `Geometry.Yoccoz`,
`Geometry.Neutral`, `Geometry.QuadraticGrowth` and `Geometry.VirtualTransfer` cannot be refuted
by the choice of a dictionary unless MLC itself fails (`Geometry.realizations_of_mlc`).

The other fields of `ProgrammeInput` speak about the towers that the dictionary assigns, and the
dictionary is a parameter. The dictionary with the class `finite` and no tower at every parameter
(`Geometry.towerless`) makes them vacuous, so MLC gives `ProgrammeInput Geometry.towerless`
(`programmeInput_towerless`), and with `mlc_of_programme` MLC is equivalent to the existence of a
dictionary that satisfies the programme (`mlc_iff_exists_programme`), and to the existence of a
root input (`mlc_iff_nonempty_rootInput`).

What this shows is consistency and its price. The programme asks for a dictionary that satisfies
fifteen statements, and for the towerless dictionary it is equivalent to MLC: the content of the
programme is in the faithfulness of the dictionary, whose towers and level sets must be the
dynamical ones, and the existence of a dictionary carries none of it. Nothing here proves a
statement of the programme without MLC.
-/

namespace MLC.Research

open Set Filter Topology Metric

noncomputable section

/-- **A locally connected set has a shrinking nest of connected open pieces around each of its
points.** The pieces are open sets of the plane that meet `S` in a connected set; their closures lie
in the balls of radius `1/(n+1)`. -/
theorem exists_shrinkingNest_of_locallyConnectedSpace {S : Set ℂ} [LocallyConnectedSpace S]
    {c : ℂ} (hc : c ∈ S) :
    ∃ D : ConnectedNest S c,
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε := by
  set c' : S := ⟨c, hc⟩ with hc'
  obtain ⟨x, hx, hbasis⟩ :=
    (LocallyConnectedSpace.open_connected_basis c').exists_antitone_subbasis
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

/-- **A locally connected set realizes every budget at each of its points.** -/
theorem nonempty_parameterRealization_of_locallyConnectedSpace {S : Set ℂ}
    [LocallyConnectedSpace S] {c : ℂ} (hc : c ∈ S) (b : ReturnBudget) :
    Nonempty (ParameterRealization S c b) := by
  obtain ⟨D, hD⟩ := exists_shrinkingNest_of_locallyConnectedSpace hc
  exact ⟨⟨D, D.separationEstimate_of_shrinking hD b.cost⟩⟩

namespace Geometry

variable (G : Geometry)

/-- **MLC gives the realization statements of the programme for every dictionary.** The statements
of Lemmas T, Y, N, QG and VT conclude with a parameter realization, which does not depend on the
dictionary: it exists at every parameter of `M` if `M` is locally connected. -/
theorem realizations_of_mlc (h : LocallyConnectedSpace MLC.mandelbrotSet) :
    G.Transfer ∧ G.Yoccoz ∧ G.Neutral ∧ G.QuadraticGrowth ∧ G.VirtualTransfer := by
  have hreal : ∀ c ∈ MLC.Quadratic.MandelbrotSet, ∀ b : ReturnBudget,
      Nonempty (ParameterRealization MLC.Quadratic.MandelbrotSet c b) :=
    fun c hc b => nonempty_parameterRealization_of_locallyConnectedSpace hc b
  have hcanon : ∀ c ∈ MLC.Quadratic.MandelbrotSet, ∃ b : ReturnBudget, b.LinearLossControl ∧
      Nonempty (ParameterRealization MLC.Quadratic.MandelbrotSet c b) :=
    fun c hc => ⟨ReturnBudget.ofBound 1 one_pos, ReturnBudget.ofBound_linearLossControl 1 one_pos,
      hreal c hc _⟩
  exact ⟨fun c hc B hB _ => hreal c hc _, fun c hc _ _ => hcanon c hc,
    fun c hc _ _ => hcanon c hc, fun c hc _ _ => hcanon c hc,
    fun c hc _ _ B hB _ => hreal c hc _⟩

/-- The dictionary with the class `finite` and no tower at every parameter. -/
def towerless : Geometry where
  cls := fun _ => .finite
  tower := fun _ => none
  vtower := fun _ => none
  bounded_spec := fun _ h => absurd h (by decide)
  virtualBounded_spec := fun _ h => absurd h (by decide)

end Geometry

/-- **MLC gives the programme for the towerless dictionary.** The class of every parameter is
`finite` and no parameter has a tower, so the statements about the other classes and about the
towers are vacuous, and the realization statements follow from MLC
(`Geometry.realizations_of_mlc`). -/
theorem programmeInput_towerless (h : LocallyConnectedSpace MLC.mandelbrotSet) :
    ProgrammeInput Geometry.towerless := by
  obtain ⟨hT, hY, hN, hQ, hVT⟩ := Geometry.realizations_of_mlc Geometry.towerless h
  have hne : ∀ (c : ℂ) (k : BoundaryClass), k ≠ .finite → Geometry.towerless.cls c ≠ k :=
    fun c k hk hck => hk hck.symm
  exact
    { transfer := hT
      yoccoz := hY
      teichmuller := fun c _ _ hc => absurd hc (hne c _ (by decide))
      boundedType := fun c _ _ hc => absurd hc (hne c _ (by decide))
      antiMolecule := fun c _ _ hc => absurd hc (hne c _ (by decide))
      neutral := hN
      quadraticGrowth := hQ
      unboundedTeichmuller := fun c _ _ hc => absurd hc (hne c _ (by decide))
      unboundedJumpCap := fun c _ _ hc => absurd hc (hne c _ (by decide))
      unboundedDichotomy := fun c _ _ hc => absurd hc (hne c _ (by decide))
      virtualTeichmuller := fun c _ _ hv => by
        rcases hv with hv | hv <;> exact absurd hv (hne c _ (by decide))
      virtualDichotomy := fun c _ _ hc => absurd hc (hne c _ (by decide))
      virtualJumpCap := fun c _ _ hc => absurd hc (hne c _ (by decide))
      virtualLinearDichotomy := fun c _ _ hc => absurd hc (hne c _ (by decide))
      virtualTransfer := hVT }

/-- **MLC is equivalent to the existence of a dictionary that satisfies the programme.** The
direction from the programme is `mlc_of_programme`; the other direction uses the towerless
dictionary, which is why the statement shows the consistency of the programme and no more: the
content of the programme is in the faithfulness of the dictionary. -/
theorem mlc_iff_exists_programme :
    LocallyConnectedSpace MLC.mandelbrotSet ↔ ∃ G : Geometry, ProgrammeInput G :=
  ⟨fun h => ⟨Geometry.towerless, programmeInput_towerless h⟩, fun ⟨_, h⟩ => mlc_of_programme h⟩

/-- **MLC is equivalent to the existence of a root input.** The two open inputs of the root, as
formalized, are jointly satisfiable exactly when `M` is locally connected. -/
theorem mlc_iff_nonempty_rootInput :
    LocallyConnectedSpace MLC.mandelbrotSet ↔ Nonempty RootInput :=
  ⟨fun h => ⟨RootInput.ofProgramme (programmeInput_towerless h)⟩,
    fun ⟨r⟩ => r.locallyConnectedSpace⟩

end

end MLC.Research

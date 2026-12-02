import Mlc.Research.PhaseParameter

/-!
# Open local connectivity, shrinking nests and fibres (cluster T: nodes T.1, T.2.1.4, T.2.2.4)

This module closes the purely topological part of Lemma T.

* `OpenLCAt S c` is *open local connectivity* of `S` at `c`: every neighbourhood of `c` contains a
  set `V ∩ S` with `V` open in `ℂ`, `c ∈ V` and `V ∩ S` connected, that is, `c` has a basis of
  relatively open connected neighbourhoods in `S`. It is stronger at one point than the
  connectedness im kleinen that `LocallyConnectedAtSet` records
  (`openLCAt.locallyConnectedAt`).
* **Theorem `exists_nest_iff_openLCAt`** (node T.1): a `ConnectedNest S c` with kernel `{c}`
  exists exactly when `S` is openly locally connected at `c`. Both directions are proved, the
  second one by a recursive choice of nested open pieces inside shrinking balls.
* **Theorems `transfer_iff_openLC`, `phaseParameter_iff_openLC`**: Lemma T
  (`Geometry.Transfer`) and its moduli form (`Geometry.PhaseParameter`) are *equivalent* to the
  open local connectivity of the Mandelbrot set at every parameter that carries a degeneration
  bound. So Lemma T has no content beyond MLC at the parameters with a bounded tower; the moduli
  quantify the shrinking only.
* **Theorem `openLCAt_of_divergent`** (node T.2.2.4): the divergence of the moduli of
  a nest gives *open* local connectivity at its centre (the repository had the weaker
  `ConnectedNest.locallyConnectedAt_of_divergent`).
* **Theorem `exists_mem_subset_of_trivialFibre`, `openLCAt_of_directed_fibre`** (node T.2.1.4): the
  compactness argument of Schleicher (`math/9902155`, Proposition 3.5), in an abstract form. Let
  `K` be compact and `𝓦` a downward directed family of open sets that contain `c` and have
  connected trace on `K`. If every point of `K` other than `c` is cut off from `c` by some
  `W ∈ 𝓦` (the fibre of `c` is trivial), then `K` is openly locally connected at `c`.
  `openLCAt_of_nested_fibre` is the form for a nested sequence (`Com(c) = ⋂ Mₙ = {c}`).

What is not proved: that the wakes of the Mandelbrot set form such a family (Schleicher's Branch
Theorem and Lemma 3.4), and that the combinatorial class of an infinitely renormalizable `c` is its
fibre. These are the published inputs recorded in the nodes of `docs/problems/T.json`.
-/

namespace MLC.Research.WT1

open Set Filter Topology Metric

noncomputable section

/-! ### Open local connectivity -/

/-- **Open local connectivity of `S` at `c`**: `c ∈ S`, and every neighbourhood `U` of `c` in `ℂ`
contains a set `V ∩ S`, with `V` open, `c ∈ V` and `V ∩ S` connected. Equivalently (see
`openLCAt_iff_hasBasis`) the point has a basis of relatively open connected neighbourhoods in the
subspace `S`. -/
def OpenLCAt (S : Set ℂ) (c : ℂ) : Prop :=
  c ∈ S ∧ ∀ U ∈ 𝓝 c, ∃ V : Set ℂ, IsOpen V ∧ c ∈ V ∧ IsConnected (V ∩ S) ∧ V ∩ S ⊆ U

/-- A subset of a subspace is connected exactly when its image in the ambient space is. -/
theorem isConnected_val_image_iff {S : Set ℂ} (s : Set S) :
    IsConnected (Subtype.val '' s) ↔ IsConnected s := by
  unfold IsConnected
  rw [Set.image_nonempty, Topology.IsInducing.subtypeVal.isPreconnected_image]

/-- The subspace form: a basis of relatively open connected neighbourhoods. -/
theorem openLCAt_iff_hasBasis {S : Set ℂ} {c : ℂ} (hc : c ∈ S) :
    OpenLCAt S c ↔ (𝓝 (⟨c, hc⟩ : S)).HasBasis
      (fun s : Set S => IsOpen s ∧ (⟨c, hc⟩ : S) ∈ s ∧ IsConnected s) id := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun t => ⟨fun ht => ?_, fun ⟨s, ⟨hso, hcs, _⟩, hst⟩ => ?_⟩⟩
    · obtain ⟨u, hu, hut⟩ := (mem_nhds_subtype S ⟨c, hc⟩ t).1 ht
      obtain ⟨V, hVo, hcV, hVc, hVu⟩ := h u hu
      refine ⟨Subtype.val ⁻¹' V, ⟨hVo.preimage continuous_subtype_val, hcV, ?_⟩, ?_⟩
      · have himg : Subtype.val '' (Subtype.val ⁻¹' V : Set S) = V ∩ S := by
          ext z
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨hx, x.property⟩
          · rintro ⟨hz, hzS⟩
            exact ⟨⟨z, hzS⟩, hz, rfl⟩
        rw [← isConnected_val_image_iff, himg]
        exact hVc
      · intro x hx
        exact hut (hVu ⟨hx, x.property⟩)
    · exact mem_of_superset (hso.mem_nhds hcs) hst
  · intro h
    refine ⟨hc, fun U hU => ?_⟩
    have hU' : Subtype.val ⁻¹' U ∈ 𝓝 (⟨c, hc⟩ : S) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    obtain ⟨s, ⟨hso, hcs, hsc⟩, hsU⟩ := h.mem_iff.1 hU'
    obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 hso
    have himg : W ∩ S = Subtype.val '' s := by
      rw [← hW]
      ext z
      constructor
      · rintro ⟨hz, hzS⟩
        exact ⟨⟨z, hzS⟩, hz, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x.property⟩
    refine ⟨W, hWo, ?_, ?_, ?_⟩
    · have : (⟨c, hc⟩ : S) ∈ Subtype.val ⁻¹' W := by rwa [hW]
      exact this
    · rw [himg]
      exact (isConnected_val_image_iff s).2 hsc
    · rw [himg]
      rintro _ ⟨x, hx, rfl⟩
      exact hsU hx

/-- Open local connectivity at `c` implies connectedness im kleinen at `c`
(`LocallyConnectedAtSet`). The converse fails at a single point (the broom). -/
theorem OpenLCAt.locallyConnectedAt {S : Set ℂ} {c : ℂ} (h : OpenLCAt S c) :
    LocallyConnectedAtSet S ⟨c, h.1⟩ := by
  intro t ht
  obtain ⟨u, hu, hut⟩ := (mem_nhds_subtype S ⟨c, h.1⟩ t).1 ht
  obtain ⟨V, hVo, hcV, hVc, hVu⟩ := h.2 u hu
  refine ⟨Subtype.val ⁻¹' V, (hVo.preimage continuous_subtype_val).mem_nhds hcV, ?_, ?_⟩
  · have himg : Subtype.val '' (Subtype.val ⁻¹' V : Set S) = V ∩ S := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x.property⟩
      · rintro ⟨hz, hzS⟩
        exact ⟨⟨z, hzS⟩, hz, rfl⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact hVc.isPreconnected
  · intro x hx
    exact hut (hVu ⟨hx, x.property⟩)

/-! ### Nests with kernel `{c}` and open local connectivity (node T.1) -/

section Nest

variable {S : Set ℂ} {c : ℂ}

/-- Shrinking nests have kernel `{c}`. -/
theorem kernel_eq_singleton_of_shrinking {D : ConnectedNest S c}
    (hshr : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε) :
    D.kernel = {c} := by
  refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.2 D.mem_kernel)
  by_contra hne
  have hpos : 0 < dist z c := dist_pos.2 hne
  obtain ⟨N, hN⟩ := hshr _ hpos
  have h := hN N le_rfl (D.kernel_subset_closure N hz)
  exact lt_irrefl _ (mem_ball.1 h)

/-- A nest with kernel `{c}` shrinks to `c`. -/
theorem shrinking_of_kernel_eq_singleton {D : ConnectedNest S c} (h : D.kernel = {c}) {ε : ℝ}
    (hε : 0 < ε) : ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε := by
  obtain ⟨N, -, hN⟩ := (D.closure_basis_of_singleton h).mem_iff.1 (ball_mem_nhds c hε)
  exact ⟨N, fun n hn => (closure_mono (D.antitone_piece hn)).trans hN⟩

/-- The kernel of a nest is `{c}` exactly when its pieces shrink to `c`. -/
theorem kernel_eq_singleton_iff_shrinking (D : ConnectedNest S c) :
    D.kernel = {c} ↔ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε :=
  ⟨fun h _ hε => shrinking_of_kernel_eq_singleton h hε, kernel_eq_singleton_of_shrinking⟩

/-- A nest with kernel `{c}` gives open local connectivity at `c`: the pieces are the relatively
open connected neighbourhoods. -/
theorem openLCAt_of_nest (D : ConnectedNest S c) (hc : c ∈ S) (h : D.kernel = {c}) :
    OpenLCAt S c := by
  refine ⟨hc, fun U hU => ?_⟩
  obtain ⟨n, hn⟩ := D.piece_cofinal_of_singleton h U hU
  exact ⟨D.piece n, D.open_piece n, D.contains n, D.connected n, inter_subset_left.trans hn⟩

/-- The recursive choice of one step of a nest: the data that one piece must carry. -/
private def Good (S : Set ℂ) (c : ℂ) (n : ℕ) (P : Set ℂ) : Prop :=
  IsOpen P ∧ c ∈ P ∧ IsConnected (P ∩ S) ∧ P ⊆ ball c (1 / ((n : ℝ) + 1))

private lemma good_step (h : OpenLCAt S c) (n : ℕ) {P : Set ℂ} (hP : Good S c n P) :
    ∃ Q : Set ℂ, Good S c (n + 1) Q ∧ Q ⊆ P := by
  have hr : 0 < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
  have hU : P ∩ ball c (1 / (((n + 1 : ℕ) : ℝ) + 1)) ∈ 𝓝 c :=
    (hP.1.inter isOpen_ball).mem_nhds ⟨hP.2.1, mem_ball_self hr⟩
  obtain ⟨V, hVo, hcV, hVc, hVU⟩ := h.2 _ hU
  refine ⟨V ∩ (P ∩ ball c (1 / (((n + 1 : ℕ) : ℝ) + 1))), ⟨hVo.inter (hP.1.inter isOpen_ball),
    ⟨hcV, hP.2.1, mem_ball_self hr⟩, ?_, inter_subset_right.trans inter_subset_right⟩,
    inter_subset_right.trans inter_subset_left⟩
  have : (V ∩ (P ∩ ball c (1 / (((n + 1 : ℕ) : ℝ) + 1)))) ∩ S = V ∩ S := by
    ext z
    constructor
    · rintro ⟨⟨hzV, -⟩, hzS⟩
      exact ⟨hzV, hzS⟩
    · rintro ⟨hzV, hzS⟩
      exact ⟨⟨hzV, hVU ⟨hzV, hzS⟩⟩, hzS⟩
  rw [this]
  exact hVc

/-- **Open local connectivity gives a nest with kernel `{c}`.** The pieces are chosen recursively
inside the balls of radius `1/(n+1)`. -/
theorem exists_nest_of_openLCAt (h : OpenLCAt S c) : ∃ D : ConnectedNest S c, D.kernel = {c} := by
  have hbase : ∃ P : Set ℂ, Good S c 0 P := by
    have hU : ball c (1 / (((0 : ℕ) : ℝ) + 1)) ∈ 𝓝 c := ball_mem_nhds c (by norm_num)
    obtain ⟨V, hVo, hcV, hVc, hVU⟩ := h.2 _ hU
    refine ⟨V ∩ ball c (1 / (((0 : ℕ) : ℝ) + 1)), ⟨hVo.inter isOpen_ball,
      ⟨hcV, mem_ball_self (by norm_num)⟩, ?_, inter_subset_right⟩⟩
    have : (V ∩ ball c (1 / (((0 : ℕ) : ℝ) + 1))) ∩ S = V ∩ S := by
      ext z
      constructor
      · rintro ⟨⟨hzV, -⟩, hzS⟩
        exact ⟨hzV, hzS⟩
      · rintro ⟨hzV, hzS⟩
        exact ⟨⟨hzV, hVU ⟨hzV, hzS⟩⟩, hzS⟩
    rw [this]
    exact hVc
  obtain ⟨P0, hP0⟩ := hbase
  let seq : (n : ℕ) → {P : Set ℂ // Good S c n P} := fun n =>
    Nat.rec ⟨P0, hP0⟩ (fun k p => ⟨Classical.choose (good_step h k p.2),
      (Classical.choose_spec (good_step h k p.2)).1⟩) n
  have hseq : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 := fun n =>
    (Classical.choose_spec (good_step h n (seq n).2)).2
  let D : ConnectedNest S c :=
    { piece := fun n => (seq n).1
      open_piece := fun n => (seq n).2.1
      contains := fun n => (seq n).2.2.1
      connected := fun n => (seq n).2.2.2.1
      compact_closure := fun n => by
        refine (isCompact_closedBall c (1 / ((n : ℝ) + 1))).of_isClosed_subset isClosed_closure ?_
        exact closure_minimal ((seq n).2.2.2.2.trans ball_subset_closedBall) isClosed_closedBall
      nested := hseq }
  refine ⟨D, kernel_eq_singleton_of_shrinking fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn z hz => ?_⟩
  have hz' : z ∈ closedBall c (1 / ((n : ℝ) + 1)) :=
    closure_minimal ((seq n).2.2.2.2.trans ball_subset_closedBall) isClosed_closedBall hz
  rw [mem_closedBall] at hz'
  refine mem_ball.2 (lt_of_le_of_lt hz' (lt_of_le_of_lt ?_ hN))
  have : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  exact one_div_le_one_div_of_le (by positivity) this

/-- **Node T.1, the abstract form.** For `c ∈ S` the following are equivalent: there is a nest of
open pieces with connected trace on `S`, compact closures and kernel `{c}`; the set `S` is openly
locally connected at `c`; the point `⟨c, hc⟩` of the subspace `S` has a basis of relatively open
connected neighbourhoods. -/
theorem exists_nest_iff_openLCAt {S : Set ℂ} {c : ℂ} (hc : c ∈ S) :
    (∃ D : ConnectedNest S c, D.kernel = {c}) ↔ OpenLCAt S c :=
  ⟨fun ⟨D, hD⟩ => openLCAt_of_nest D hc hD, exists_nest_of_openLCAt⟩

/-- **Divergent moduli give open local connectivity.** The nest of a divergent sum of moduli
shrinks (`DivergentModuli.shrinking`), so its kernel is `{c}`, and the pieces are relatively open
connected neighbourhoods of `c`. -/
theorem openLCAt_of_divergent (D : ConnectedNest S c) (hc : c ∈ S)
    (h : D.DivergentModuli) : OpenLCAt S c :=
  openLCAt_of_nest D hc (kernel_eq_singleton_of_shrinking fun _ hε => h.shrinking hε)

/-- **Open local connectivity gives a nest with divergent moduli** (a subnest of the nest with
kernel `{c}`): the converse of `openLCAt_of_divergent`, up to the choice of the
nest. -/
theorem exists_divergent_nest_of_openLCAt (h : OpenLCAt S c) :
    ∃ D : ConnectedNest S c, D.DivergentModuli := by
  obtain ⟨D, hD⟩ := exists_nest_of_openLCAt h
  exact D.exists_divergentSubnest fun _ hε => by
    obtain ⟨N, hN⟩ := shrinking_of_kernel_eq_singleton hD hε
    exact ⟨N, hN N le_rfl⟩

end Nest

/-! ### Lemma T is open local connectivity at the parameters with a bound -/

section Transfer

open MLC.Quadratic

/-- **Lemma T is open local connectivity of `M` at the parameters that carry a degeneration
bound** (node T.1). The direction `Transfer → OpenLC` combines the separation estimate with the
unbounded canonical budget (`ConnectedNest.kernel_eq_singleton`); the converse builds the nest from
the open connected basis and a shrinking nest satisfies the separation estimate for every cost
(`ConnectedNest.separationEstimate_of_shrinking`). -/
theorem transfer_iff_openLC (G : Geometry) :
    G.Transfer ↔ ∀ c ∈ MandelbrotSet, ∀ (B : ℝ) (_ : 0 < B), G.HasBound c B →
      OpenLCAt MandelbrotSet c := by
  constructor
  · intro h c hc B hB hbound
    obtain ⟨⟨D, hsep⟩⟩ := h c hc B hB hbound
    have hbudget := (ReturnBudget.ofBound B hB).unbounded_of_linearLossControl
      (ReturnBudget.ofBound_linearLossControl B hB)
    exact openLCAt_of_nest D hc (D.kernel_eq_singleton hsep hbudget)
  · intro h c hc B hB hbound
    obtain ⟨D, hD⟩ := exists_nest_of_openLCAt (h c hc B hB hbound)
    exact ⟨⟨D, D.separationEstimate_of_shrinking
      (fun _ hε => shrinking_of_kernel_eq_singleton hD hε) _⟩⟩

/-- **The moduli form of Lemma T is open local connectivity at the parameters with a bound.** -/
theorem phaseParameter_iff_openLC (G : Geometry) :
    G.PhaseParameter ↔ ∀ c ∈ MandelbrotSet, ∀ (B : ℝ) (_ : 0 < B), G.HasBound c B →
      OpenLCAt MandelbrotSet c := by
  constructor
  · intro h c hc B hB hbound
    obtain ⟨D, hD⟩ := h c hc B hB hbound
    exact openLCAt_of_divergent D hc hD
  · intro h c hc B hB hbound
    exact exists_divergent_nest_of_openLCAt (h c hc B hB hbound)

/-- **Node T.1 in one statement**: `Transfer`, the moduli form `PhaseParameter` and open local
connectivity of `M` at the parameters with a degeneration bound are equivalent. -/
theorem transfer_iff_phaseParameter_iff_openLC (G : Geometry) :
    (G.Transfer ↔ G.PhaseParameter) ∧
      (G.PhaseParameter ↔ ∀ c ∈ MandelbrotSet, ∀ (B : ℝ) (_ : 0 < B), G.HasBound c B →
        OpenLCAt MandelbrotSet c) :=
  ⟨G.transfer_iff_phaseParameter, phaseParameter_iff_openLC G⟩

end Transfer

/-! ### Trivial fibres give open local connectivity (node T.2.1.4) -/

section Fibre

/-- A finite family of sets of a downward directed family has a lower bound in the family. -/
private lemma exists_lower_bound {X : Type*} {𝓦 : Set (Set X)} (hne : 𝓦.Nonempty)
    (hdir : DirectedOn (· ⊇ ·) 𝓦) (F : X → Set X) (t : Finset X) (hF : ∀ z ∈ t, F z ∈ 𝓦) :
    ∃ W ∈ 𝓦, ∀ z ∈ t, W ⊆ F z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨W, hW⟩ := hne
    exact ⟨W, hW, fun z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert a t ha ih =>
    obtain ⟨W, hW, hWt⟩ := ih fun z hz => hF z (Finset.mem_insert_of_mem hz)
    obtain ⟨W', hW', hW'a, hW'W⟩ := hdir (F a) (hF a (Finset.mem_insert_self a t)) W hW
    refine ⟨W', hW', fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hW'a
    · exact hW'W.trans (hWt z hz)

/-- **The cuts of a trivial fibre eventually lie in every neighbourhood** (the compactness step of
Schleicher, `math/9902155`, Proposition 3.5). Let `K` be compact, `𝓦` a nonempty downward directed
family of open sets, and suppose that every point `z ∈ K`, `z ≠ c`, is cut off from `c` by a member:
`z ∉ closure W`. Then every open `O ∋ c` contains `W ∩ K` for some `W ∈ 𝓦`. -/
theorem exists_mem_subset_of_trivialFibre {K : Set ℂ} (hK : IsCompact K) {c : ℂ}
    {𝓦 : Set (Set ℂ)} (hne : 𝓦.Nonempty) (hdir : DirectedOn (· ⊇ ·) 𝓦)
    (hsep : ∀ z ∈ K, z ≠ c → ∃ W ∈ 𝓦, z ∉ closure W) {O : Set ℂ} (hO : IsOpen O) (hcO : c ∈ O) :
    ∃ W ∈ 𝓦, W ∩ K ⊆ O := by
  classical
  have hsep' : ∀ z, ∃ W : Set ℂ, z ∈ K \ O → W ∈ 𝓦 ∧ z ∉ closure W := fun z => by
    by_cases hz : z ∈ K \ O
    · obtain ⟨W, hW, hzW⟩ := hsep z hz.1 (fun h => hz.2 (h ▸ hcO))
      exact ⟨W, fun _ => ⟨hW, hzW⟩⟩
    · exact ⟨∅, fun h => absurd h hz⟩
  choose F hF using hsep'
  obtain ⟨t, htK, hcover⟩ := (hK.diff hO).elim_nhds_subcover (fun z => (closure (F z))ᶜ)
    (fun z hz => isClosed_closure.isOpen_compl.mem_nhds (hF z hz).2)
  obtain ⟨W, hW, hWt⟩ := exists_lower_bound hne hdir F t fun z hz => (hF z (htK z hz)).1
  refine ⟨W, hW, fun z hz => ?_⟩
  by_contra hzO
  obtain ⟨z', hz't, hzz'⟩ := mem_iUnion₂.1 (hcover ⟨hz.2, hzO⟩)
  exact hzz' (subset_closure (hWt z' hz't hz.1))

/-- **A trivial fibre gives open local connectivity** (node T.2.1.4, abstract form). `K` is compact,
`𝓦` is a nonempty downward directed family of open sets, each containing `c` and with connected
trace on `K`, and every point of `K` other than `c` is cut off from `c` by a member. Then `K` is
openly locally connected at `c`; the traces `W ∩ K` form a basis of connected neighbourhoods. -/
theorem openLCAt_of_directed_fibre {K : Set ℂ} (hK : IsCompact K) {c : ℂ} (hcK : c ∈ K)
    {𝓦 : Set (Set ℂ)} (hne : 𝓦.Nonempty) (hdir : DirectedOn (· ⊇ ·) 𝓦)
    (hopen : ∀ W ∈ 𝓦, IsOpen W) (hc : ∀ W ∈ 𝓦, c ∈ W)
    (hconn : ∀ W ∈ 𝓦, IsPreconnected (W ∩ K))
    (hsep : ∀ z ∈ K, z ≠ c → ∃ W ∈ 𝓦, z ∉ closure W) : OpenLCAt K c := by
  refine ⟨hcK, fun U hU => ?_⟩
  obtain ⟨W, hW, hWU⟩ := exists_mem_subset_of_trivialFibre hK hne hdir hsep isOpen_interior
    (mem_interior_iff_mem_nhds.2 hU)
  exact ⟨W, hopen W hW, hc W hW, ⟨⟨c, hc W hW, hcK⟩, hconn W hW⟩,
    hWU.trans interior_subset⟩

/-- **The form for a nested sequence: `Com(c) = {c}`.** A nested sequence of open sets `Wₙ ∋ c`
with connected traces on the compact set `K` and `K ∩ ⋂ₙ cl Wₙ = {c}` gives open local connectivity
of `K` at `c`. -/
theorem openLCAt_of_nested_fibre {K : Set ℂ} (hK : IsCompact K) {c : ℂ} (hcK : c ∈ K)
    {W : ℕ → Set ℂ} (hopen : ∀ n, IsOpen (W n)) (hc : ∀ n, c ∈ W n)
    (hconn : ∀ n, IsPreconnected (W n ∩ K)) (hnest : ∀ n, W (n + 1) ⊆ W n)
    (hfibre : K ∩ ⋂ n, closure (W n) ⊆ {c}) : OpenLCAt K c := by
  refine openLCAt_of_directed_fibre hK hcK (𝓦 := range W) ⟨W 0, mem_range_self 0⟩ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨W (max i j), mem_range_self _, ?_, ?_⟩
    · exact antitone_nat_of_succ_le hnest (le_max_left i j)
    · exact antitone_nat_of_succ_le hnest (le_max_right i j)
  · rintro _ ⟨i, rfl⟩
    exact hopen i
  · rintro _ ⟨i, rfl⟩
    exact hc i
  · rintro _ ⟨i, rfl⟩
    exact hconn i
  · intro z hzK hzc
    by_contra hall
    push_neg at hall
    exact hzc (hfibre ⟨hzK, mem_iInter.2 fun n => hall _ (mem_range_self n)⟩)

end Fibre

end

end MLC.Research.WT1

import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Normed.Module.FilledHull
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Thickening a compact set that a map expands at its boundary

Let `F : ℂ → ℂ` be continuous, let `Q` be a compact connected set with a connected complement, and let `E ⊆ Q` be a compact part of `F⁻¹(Q)` that is open in
`F⁻¹(Q)`. Let `ν > 0` be a continuous weight with `ν(F x) < |F'(x)| ν(x)` at the points `x ∈ E` that are not inner points of `Q`. **Then `Q` has arbitrarily
small simply connected neighbourhoods `V` such that the component of `F⁻¹(V)` at a point of `E` has its closure in `V`** (`exists_thick_domain`).

The proof. Let `V_ε` be the union of the discs of radius `ε ν(q)` around the points `q ∈ Q` (`thick`). If `u` is near `E` and `F(u)` is in the closure of `V_ε`,
there is `q ∈ Q` with `|F(u) - q| ≤ ε ν(q)`. A branch of `F⁻¹` maps `q` to a point `q' ∈ E ⊆ Q` with `|u - q'| < ε ν(q')`, as `F` expands; so `u ∈ V_ε`
(`exists_local_thickening`). `V` is `V_ε` with the bounded components of its complement.

By hand; the idea of thickening a puzzle piece is Milnor's, with discs around the vertices and strips around the rays. The version with a weight was not taken
from a source.
-/

open Set Filter Topology Metric Bornology TauCeti

namespace MLC.Foundations.Thick

noncomputable section

variable {F : ℂ → ℂ} {Q E O : Set ℂ} {ν : ℂ → ℝ} {ε : ℝ} {x a : ℂ}

lemma rank_lt : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num

/-! ## One point -/

/-- **The pull-back of a disc around a point of `Q`** by the branch at `x`, if `F` expands the weight at `x`. -/
theorem exists_local_thickening (hF : HasStrictDerivAt F a x) (ha : a ≠ 0) (hν : Continuous ν) (hexp : ν (F x) < ‖a‖ * ν x) (hpos : ∀ z, 0 < ν z)
    (hQ : ∀ᶠ z in 𝓝 x, F z ∈ Q → z ∈ Q) {M : ℝ} (hM : ∀ q ∈ Q, ν q ≤ M) :
    ∃ ε₀ > 0, ∀ᶠ u in 𝓝 x, ∀ ε, 0 < ε → ε < ε₀ → ∀ q ∈ Q, ‖F u - q‖ ≤ ε * ν q → ∃ q' ∈ Q, ‖u - q'‖ < ε * ν q' := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  obtain ⟨b, hb0, hba, hb⟩ : ∃ b, 0 < b ∧ b < ‖a‖ ∧ ν (F x) < b * ν x := by
    have h1 : ν (F x) / ν x < ‖a‖ := (div_lt_iff₀ (hpos x)).2 hexp
    obtain ⟨b, h2, h3⟩ := exists_between h1
    exact ⟨b, (div_pos (hpos _) (hpos _)).trans h2, h3, (div_lt_iff₀ (hpos x)).1 h2⟩
  -- `F` expands distances near `x` by the factor `b`
  have h1 : ∀ᶠ y : ℂ × ℂ in 𝓝 (x, x), b * ‖y.1 - y.2‖ ≤ ‖F y.1 - F y.2‖ := by
    have h := hF.isLittleO.def (sub_pos.2 hba)
    filter_upwards [h] with y hy
    have h2 : ‖(y.1 - y.2) * a‖ ≤ ‖F y.1 - F y.2‖ + ‖F y.1 - F y.2 - (y.1 - y.2) * a‖ := by
      have := norm_sub_le (F y.1 - F y.2) (F y.1 - F y.2 - (y.1 - y.2) * a)
      rwa [sub_sub_cancel] at this
    rw [norm_mul] at h2
    have h3 : ‖F y.1 - F y.2 - (y.1 - y.2) * a‖ ≤ (‖a‖ - b) * ‖y.1 - y.2‖ := by simpa using hy
    nlinarith
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 (nhds_prod_eq (x := x) (y := x) ▸ h1)
  -- the inverse branch
  set φ := hF.localInverse F a x ha with hφ
  have hφx : φ (F x) = x := (hF.eventually_left_inverse ha).self_of_nhds
  have hφc : Tendsto φ (𝓝 (F x)) (𝓝 x) := by
    have := (hF.to_localInverse ha).hasDerivAt.continuousAt.tendsto
    rwa [← hφ, hφx] at this
  have h2 : ∀ᶠ q in 𝓝 (F x), ν q < b * ν (φ q) := by
    have h3 : Tendsto (fun q => b * ν (φ q)) (𝓝 (F x)) (𝓝 (b * ν x)) := ((hν.tendsto x).comp hφc).const_mul b
    exact (hν.tendsto (F x)).eventually_lt h3 hb
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hF.eventually_right_inverse ha).and ((hφc.eventually hB).and ((hφc.eventually hQ).and h2)))
  have hM0 : 0 < |M| + 1 := by positivity
  refine ⟨r / (2 * (|M| + 1)), by positivity, ?_⟩
  filter_upwards [hA, hF.hasDerivAt.continuousAt.tendsto.eventually (ball_mem_nhds (F x) (half_pos hr))] with u hu hur ε hε hεr q hq huq
  have hqr : dist q (F x) < r := by
    have h3 : ε * ν q < r / 2 := by
      calc ε * ν q ≤ ε * (|M| + 1) := by gcongr; linarith [hM q hq, le_abs_self M]
        _ < r / (2 * (|M| + 1)) * (|M| + 1) := by gcongr
        _ = r / 2 := by field_simp
    calc dist q (F x) ≤ dist q (F u) + dist (F u) (F x) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt (by rw [dist_comm, dist_eq_norm]; linarith) hur
      _ = r := by ring
  obtain ⟨e1, e2, e3, e4⟩ := hball hqr
  have e1 : F (φ q) = q := e1
  refine ⟨φ q, e3 (by rw [e1]; exact hq), ?_⟩
  have h4 : b * ‖u - φ q‖ ≤ ‖F u - F (φ q)‖ := hAB hu e2
  rw [e1] at h4
  have h5 : b * ‖u - φ q‖ < b * (ε * ν (φ q)) := by
    calc b * ‖u - φ q‖ ≤ ε * ν q := h4.trans huq
      _ < ε * (b * ν (φ q)) := by gcongr
      _ = b * (ε * ν (φ q)) := by ring
  exact lt_of_mul_lt_mul_left h5 hb0.le

/-! ## The union of the discs -/

/-- The union of the discs of radius `ε ν(q)` around the points `q ∈ Q`. -/
def thick (Q : Set ℂ) (ν : ℂ → ℝ) (ε : ℝ) : Set ℂ := {z | ∃ q ∈ Q, ‖z - q‖ < ε * ν q}

lemma isOpen_thick : IsOpen (thick Q ν ε) := by
  have : thick Q ν ε = ⋃ q ∈ Q, ball q (ε * ν q) := by
    ext z; simp [thick, dist_eq_norm]
  rw [this]
  exact isOpen_biUnion fun q _ => isOpen_ball

lemma subset_thick (hpos : ∀ z, 0 < ν z) (hε : 0 < ε) : Q ⊆ thick Q ν ε := fun q hq => ⟨q, hq, by simpa using mul_pos hε (hpos q)⟩

lemma isConnected_thick (hQ : IsConnected Q) (hpos : ∀ z, 0 < ν z) (hε : 0 < ε) : IsConnected (thick Q ν ε) := by
  obtain ⟨x₀, hx₀⟩ := hQ.nonempty
  refine ⟨⟨x₀, subset_thick hpos hε hx₀⟩, isPreconnected_of_forall x₀ ?_⟩
  rintro z ⟨q, hq, hz⟩
  refine ⟨Q ∪ ball q (ε * ν q), union_subset (subset_thick hpos hε) fun y hy => ⟨q, hq, by rwa [mem_ball, dist_eq_norm] at hy⟩, Or.inl hx₀,
    Or.inr (by rwa [mem_ball, dist_eq_norm]), ?_⟩
  exact IsPreconnected.union q hq (mem_ball_self (mul_pos hε (hpos q))) hQ.isPreconnected (convex_ball _ _).isPreconnected

lemma thick_subset_thickening {M : ℝ} (hM : ∀ q ∈ Q, ν q ≤ M) (hε : 0 < ε) : thick Q ν ε ⊆ thickening (ε * M) Q := by
  rintro z ⟨q, hq, hz⟩
  exact mem_thickening_iff.2 ⟨q, hq, by rw [dist_eq_norm]; exact hz.trans_le (by gcongr; exact hM q hq)⟩

lemma closure_thick_subset (hQ : IsCompact Q) (hν : Continuous ν) : closure (thick Q ν ε) ⊆ {z | ∃ q ∈ Q, ‖z - q‖ ≤ ε * ν q} := by
  refine closure_minimal (fun z ⟨q, hq, hz⟩ => ⟨q, hq, hz.le⟩) ?_
  rw [← isSeqClosed_iff_isClosed]
  intro z z₀ hz hlim
  choose q hq hqz using hz
  obtain ⟨q₀, hq₀, φ, hφ, hφq⟩ := hQ.tendsto_subseq hq
  exact ⟨q₀, hq₀, le_of_tendsto_of_tendsto' ((hlim.comp hφ.tendsto_atTop).sub hφq).norm (((hν.tendsto q₀).comp hφq).const_mul ε) fun n => hqz (φ n)⟩

/-! ## The filled neighbourhoods -/

/-- **Small neighbourhoods of a compact set with a connected complement stay small when they are filled.** -/
theorem exists_filledHull_subset (hQ : IsCompact Q) (hQc : IsPreconnected Qᶜ) (hO : IsOpen O) (hQO : Q ⊆ O) :
    ∃ δ > 0, filledHull (thickening δ Q) ⊆ O := by
  obtain ⟨R, hR⟩ := hQ.isBounded.subset_closedBall (0 : ℂ)
  -- far points are in the unbounded component
  have hfar : ∀ {δ : ℝ} {z : ℂ}, δ ≤ 1 → R + 1 < ‖z‖ → ¬ IsBounded (connectedComponentIn (thickening δ Q)ᶜ z) := by
    intro δ z hδ hz hb
    have h1 : (closedBall (0 : ℂ) (R + 1))ᶜ ⊆ (thickening δ Q)ᶜ := by
      refine compl_subset_compl.2 fun y hy => ?_
      obtain ⟨q, hq, hyq⟩ := mem_thickening_iff.1 hy
      have := mem_closedBall_zero_iff.1 (hR hq)
      rw [mem_closedBall_zero_iff]
      have h2 := norm_sub_norm_le y q
      rw [dist_eq_norm] at hyq
      linarith
    have h2 : z ∈ (closedBall (0 : ℂ) (R + 1))ᶜ := by rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith
    have h3 := (isPathConnected_compl_closedBall rank_lt (0 : ℂ) (R + 1)).isConnected.isPreconnected.subset_connectedComponentIn h2 h1
    have h4 := (hb.subset h3).union (isBounded_closedBall (x := (0 : ℂ)) (r := R + 1))
    rw [compl_union_self] at h4
    exact NormedSpace.unbounded_univ ℝ ℂ h4
  set A := closedBall (0 : ℂ) (R + 1) \ O with hA
  have hAc : IsCompact A := (isCompact_closedBall _ _).diff hO
  -- a path from each point of `A` to a far point
  have hloc : ∀ a ∈ A, ∃ U ∈ 𝓝 a, ∃ δ > 0, δ ≤ 1 ∧ ∀ y ∈ U, y ∉ filledHull (thickening δ Q) := by
    intro y hy
    have hyQ : y ∈ Qᶜ := fun h => hy.2 (hQO h)
    set p : ℂ := ((|R| + 2 : ℝ) : ℂ) with hp
    have hpn : ‖p‖ = |R| + 2 := by rw [hp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpR : R + 1 < ‖p‖ := by rw [hpn]; linarith [le_abs_self R]
    have hpQ : p ∈ Qᶜ := fun h => by have := mem_closedBall_zero_iff.1 (hR h); linarith
    have hpath : IsPathConnected Qᶜ := hQ.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨⟨y, hyQ⟩, hQc⟩
    obtain ⟨γ, hγ⟩ := hpath.joinedIn y hyQ p hpQ
    have hrc : IsCompact (range γ) := isCompact_range γ.continuous
    obtain ⟨δ, hδ, hdis⟩ := hrc.exists_thickening_subset_open hQ.isClosed.isOpen_compl (by rintro _ ⟨t, rfl⟩; exact hγ t)
    set δ' := min (δ / 2) 1 with hδ'
    have hδ'0 : 0 < δ' := by positivity
    have hδ'1 : δ' ≤ δ / 2 := min_le_left _ _
    refine ⟨ball y δ', ball_mem_nhds y hδ'0, δ', hδ'0, min_le_right _ _, fun w hw => ?_⟩
    have hsub : ball y δ' ∪ range γ ⊆ (thickening δ' Q)ᶜ := by
      intro u hu hu'
      obtain ⟨q, hq, huq⟩ := mem_thickening_iff.1 hu'
      refine hdis (mem_thickening_iff.2 ?_ : q ∈ thickening δ (range γ)) hq
      rcases hu with hu | hu
      · refine ⟨y, ⟨0, γ.source⟩, ?_⟩
        rw [mem_ball] at hu
        calc dist q y ≤ dist q u + dist u y := dist_triangle _ _ _
          _ < δ' + δ' := add_lt_add (by rwa [dist_comm]) hu
          _ ≤ δ := by linarith
      · exact ⟨u, hu, by rw [dist_comm]; linarith⟩
    have hconn : IsPreconnected (ball y δ' ∪ range γ) :=
      IsPreconnected.union y (mem_ball_self hδ'0) ⟨0, γ.source⟩ (convex_ball _ _).isPreconnected (isPreconnected_range γ.continuous)
    have hpw : p ∈ connectedComponentIn (thickening δ' Q)ᶜ w :=
      hconn.subset_connectedComponentIn (Or.inl hw) hsub (Or.inr ⟨1, γ.target⟩)
    rw [mem_filledHull_iff, connectedComponentIn_eq hpw]
    exact hfar (min_le_right _ _) hpR
  choose! U hU δ hδ hδ1 hUδ using hloc
  obtain ⟨t, htA, ht⟩ := hAc.elim_nhds_subcover U hU
  obtain ⟨η, hη, hηt⟩ : ∃ η > 0, η ≤ 1 ∧ ∀ y ∈ t, η ≤ δ y := by
    clear ht
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
    | insert y t hyt ih =>
      obtain ⟨η, h1, h2, h3⟩ := ih fun z hz => htA z (Finset.mem_insert_of_mem hz)
      have := hδ y (htA y (Finset.mem_insert_self _ _))
      refine ⟨min η (δ y), lt_min h1 this, (min_le_left _ _).trans h2, fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 z hz)
  refine ⟨η, hη, fun z hz => ?_⟩
  by_contra hzO
  by_cases hzR : ‖z‖ ≤ R + 1
  · obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.1 (ht ⟨mem_closedBall_zero_iff.2 hzR, hzO⟩)
    exact hUδ y (htA y hyt) z hzy (filledHull_mono (thickening_mono (hηt.2 y hyt) Q) hz)
  · exact hfar hηt.1 (not_le.1 hzR) hz

section Hull

variable {W : Set ℂ} (hW : IsOpen W) (hWb : IsBounded W)
include hW hWb

lemma isOpen_filledHull : IsOpen (filledHull W) := by
  obtain ⟨x, hx⟩ := nonempty_compl_filledHull hWb
  rw [← isClosed_compl_iff, compl_filledHull_eq_connectedComponentIn rank_lt hWb hx]
  exact hW.isClosed_compl.connectedComponentIn

lemma frontier_filledHull_subset : frontier (filledHull W) ⊆ closure W := by
  intro z hz
  by_contra hzW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl z hzW
  have hsub : ball z r ⊆ Wᶜ := fun y hy h => hball hy (subset_closure h)
  have hzV : z ∉ filledHull W := fun h =>
    disjoint_left.1 (disjoint_frontier_iff_isOpen.2 (isOpen_filledHull hW hWb)) hz h
  obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 hz.1 _ isOpen_ball (mem_ball_self hr)
  have h1 := (convex_ball z r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hsub hy
  exact hzV ((mem_filledHull_iff_of_mem_connectedComponentIn h1).1 hyV)

lemma isConnected_filledHull (hWc : IsConnected W) : IsConnected (filledHull W) := by
  have hVo := isOpen_filledHull hW hWb
  have hVb : IsBounded (filledHull W) := isBounded_filledHull.2 hWb
  refine ⟨hWc.nonempty.mono subset_filledHull, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hWc.nonempty
  -- each point is in the component of `x₀`
  set C := connectedComponentIn (filledHull W) x₀ with hC
  have hWC : W ⊆ C := hWc.isPreconnected.subset_connectedComponentIn hx₀ subset_filledHull
  suffices h : filledHull W ⊆ C by
    rw [show filledHull W = C from h.antisymm (connectedComponentIn_subset _ _)]; exact isPreconnected_connectedComponentIn
  intro z hz
  by_contra hzC
  set D := connectedComponentIn (filledHull W) z with hD
  have hDo : IsOpen D := hVo.connectedComponentIn
  have hzD : z ∈ D := mem_connectedComponentIn hz
  have hDC : Disjoint D C := by
    refine disjoint_left.2 fun y h1 h2 => hzC ?_
    rw [hC, connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]; exact hzD
  have hDne : D ≠ univ := fun e => NormedSpace.unbounded_univ ℝ ℂ (e ▸ hVb.subset (connectedComponentIn_subset _ _))
  obtain ⟨y, hy⟩ : (frontier D).Nonempty := by
    by_contra h
    rcases isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)) with h | h
    · rw [h] at hzD; exact hzD
    · exact hDne h
  have hyD : y ∉ D := fun h => (disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hDo)) hy h
  -- a frontier point of a component is not in the filled set
  have hyV : y ∉ filledHull W := fun h => by
    have hyO : IsOpen (connectedComponentIn (filledHull W) y) := hVo.connectedComponentIn
    obtain ⟨w, h1, h2⟩ := mem_closure_iff.1 hy.1 _ hyO (mem_connectedComponentIn h)
    refine hyD ?_
    rw [hD, connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]; exact mem_connectedComponentIn h
  have hins : IsPreconnected (insert y D) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hy.1 subset_closure)
  have hsub : insert y D ⊆ Wᶜ := by
    rintro w (rfl | hw) h
    · exact hyV (subset_filledHull h)
    · exact disjoint_left.1 hDC hw (hWC h)
  have h1 := hins.subset_connectedComponentIn (mem_insert y D) hsub (mem_insert_of_mem y hzD)
  exact hyV ((mem_filledHull_iff_of_mem_connectedComponentIn h1).1 hz)

lemma isSimplyConnected_filledHull (hWc : IsConnected W) : IsSimplyConnected (filledHull W) := by
  refine isSimplyConnected_of_filledHull_subset (isOpen_filledHull hW hWb) (isConnected_filledHull hW hWb hWc) (filledHull_eq_self ?_ ?_).subset
  · exact (isConnected_compl_filledHull rank_lt hWb).isPreconnected
  · intro h
    have := h.union (isBounded_filledHull.2 hWb)
    rw [compl_union_self] at this
    exact NormedSpace.unbounded_univ ℝ ℂ this

end Hull

/-! ## The theorem -/

/-- **A thickening.** See the head of the file. -/
theorem exists_thick_domain (hF : Continuous F) (hQ : IsCompact Q) (hQi : IsConnected Q) (hQc : IsPreconnected Qᶜ) (hE : IsCompact E) (hEQ : E ⊆ Q)
    (hloc : ∀ x ∈ E, ∀ᶠ z in 𝓝 x, F z ∈ Q → z ∈ E) (hν : Continuous ν) (hpos : ∀ z, 0 < ν z)
    (hexp : ∀ x ∈ E, x ∈ interior Q ∨ ∃ a, a ≠ 0 ∧ HasStrictDerivAt F a x ∧ ν (F x) < ‖a‖ * ν x) (hO : IsOpen O) (hQO : Q ⊆ O) {x₀ : ℂ} (hx₀ : x₀ ∈ E)
    (hFx₀ : F x₀ ∈ Q) :
    ∃ V : Set ℂ, IsOpen V ∧ IsSimplyConnected V ∧ IsBounded V ∧ Q ⊆ V ∧ V ⊆ O ∧ closure (connectedComponentIn (F ⁻¹' V) x₀) ⊆ V := by
  obtain ⟨M, hM⟩ := hQ.bddAbove_image hν.continuousOn
  have hM : ∀ q ∈ Q, ν q ≤ M := fun q hq => hM ⟨q, hq, rfl⟩
  have hM0 : 0 < M := (hpos _).trans_le (hM _ hFx₀)
  -- the local statement at the points of `E`
  have h1 : ∀ x ∈ E, ∃ ε₀ > 0, ∀ᶠ u in 𝓝 x, ∀ ε, 0 < ε → ε < ε₀ → ∀ q ∈ Q, ‖F u - q‖ ≤ ε * ν q → ∃ q' ∈ Q, ‖u - q'‖ < ε * ν q' := by
    intro x hx
    rcases hexp x hx with h | ⟨a, ha, hd, h⟩
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [isOpen_interior.mem_nhds h] with u hu ε hε _ _ _ _
      exact ⟨u, interior_subset hu, by simpa using mul_pos hε (hpos u)⟩
    · exact exists_local_thickening hd ha hν h hpos ((hloc x hx).mono fun z hz h => hEQ (hz h)) hM
  choose! e he hev using h1
  have h2 : ∀ x ∈ E, ∃ r > 0, ∀ u ∈ ball x r, (∀ ε, 0 < ε → ε < e x → ∀ q ∈ Q, ‖F u - q‖ ≤ ε * ν q → ∃ q' ∈ Q, ‖u - q'‖ < ε * ν q') ∧ (F u ∈ Q → u ∈ E) :=
    fun x hx => by
      obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 ((hev x hx).and (hloc x hx))
      exact ⟨r, hr, h⟩
  choose! r hr hball using h2
  obtain ⟨t, htE, ht⟩ := hE.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x hx)
  obtain ⟨ε₁, hε₁, hε₁t⟩ : ∃ η > 0, ∀ y ∈ t, η ≤ e y := by
    clear ht
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert y t hyt ih =>
      obtain ⟨η, h1, h3⟩ := ih fun z hz => htE z (Finset.mem_insert_of_mem hz)
      have := he y (htE y (Finset.mem_insert_self _ _))
      refine ⟨min η (e y), lt_min h1 this, fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 z hz)
  -- a neighbourhood of `E` with its closure in the union of the balls
  set N := ⋃ x ∈ t, ball x (r x) with hN
  have hNo : IsOpen N := isOpen_biUnion fun x _ => isOpen_ball
  obtain ⟨N', hN'o, hEN', hN'N, hN'c⟩ := exists_open_between_and_isCompact_closure hE hNo ht
  have hfr : IsCompact (frontier N') := hN'c.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- the frontier is mapped off `Q`
  set O' := O ∩ (F '' frontier N')ᶜ with hO'
  have hO'o : IsOpen O' := hO.inter (hfr.image hF).isClosed.isOpen_compl
  have hQO' : Q ⊆ O' := fun q hq => ⟨hQO hq, by
    rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 (hN'N hu.1)
    have := (hball x (htE x hx) u hux).2 hq
    exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hN'o) hu (hEN' this)⟩
  obtain ⟨δ, hδ, hhull⟩ := exists_filledHull_subset hQ hQc hO'o hQO'
  set ε := min (ε₁ / 2) (δ / M) with hεdef
  have hε : 0 < ε := by positivity
  have hεε : ε < ε₁ := (min_le_left _ _).trans_lt (half_lt_self hε₁)
  set W := thick Q ν ε with hW
  have hWo : IsOpen W := isOpen_thick
  have hWδ : W ⊆ thickening δ Q := (thick_subset_thickening hM hε).trans (thickening_mono (by
    calc ε * M ≤ δ / M * M := by gcongr; exact min_le_right _ _
      _ = δ := by field_simp) Q)
  have hWb : IsBounded W := hQ.isBounded.thickening.subset hWδ
  have hWc : IsConnected W := isConnected_thick hQi hpos hε
  have hVO : filledHull W ⊆ O' := (filledHull_mono hWδ).trans hhull
  have hQV : Q ⊆ filledHull W := (subset_thick hpos hε).trans subset_filledHull
  refine ⟨filledHull W, isOpen_filledHull hWo hWb, isSimplyConnected_filledHull hWo hWb hWc, isBounded_filledHull.2 hWb, hQV, hVO.trans inter_subset_left, ?_⟩
  set V := filledHull W with hV
  set U := connectedComponentIn (F ⁻¹' V) x₀ with hU
  have hx₀U : x₀ ∈ U := mem_connectedComponentIn (hQV hFx₀)
  -- `U` stays in the neighbourhood `N'` of `E`
  have hUN : U ⊆ N' := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hN'o isClosed_closure.isOpen_compl
      (disjoint_left.2 fun z h h' => h' (subset_closure h)) (fun z hz => ?_) ⟨x₀, hx₀U, hEN' hx₀⟩
    by_contra h
    rw [mem_union, not_or, mem_compl_iff, not_not] at h
    have h3 : z ∈ frontier N' := by rw [hN'o.frontier_eq]; exact ⟨h.2, h.1⟩
    exact (hVO (connectedComponentIn_subset (F ⁻¹' V) x₀ hz : F z ∈ V)).2 ⟨z, h3, rfl⟩
  have hUb : IsBounded U := hN'c.isBounded.subset (hUN.trans subset_closure)
  have hUo : IsOpen U := ((isOpen_filledHull hWo hWb).preimage hF).connectedComponentIn
  -- the frontier of `U` is in `W`
  have hfrU : frontier U ⊆ W := by
    intro u hu
    have h3 : F u ∈ frontier V := by
      rw [(isOpen_filledHull hWo hWb).frontier_eq]
      refine ⟨closure_mono (image_subset_iff.2 (connectedComponentIn_subset _ _)) (image_closure_subset_closure_image hF ⟨u, hu.1, rfl⟩), fun h => ?_⟩
      have hyO : IsOpen (connectedComponentIn (F ⁻¹' V) u) := ((isOpen_filledHull hWo hWb).preimage hF).connectedComponentIn
      obtain ⟨w, h4, h5⟩ := mem_closure_iff.1 hu.1 _ hyO (mem_connectedComponentIn h)
      refine disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hUo) hu ?_
      rw [hU, connectedComponentIn_eq h5, ← connectedComponentIn_eq h4]; exact mem_connectedComponentIn h
    obtain ⟨q, hq, hqu⟩ := closure_thick_subset hQ hν (frontier_filledHull_subset hWo hWb h3)
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 (hN'N (closure_mono hUN hu.1))
    exact (hball x (htE x hx) u hux).1 ε hε (hεε.trans_le (hε₁t x hx)) q hq hqu
  intro z hz
  by_cases hzU : z ∈ U
  · by_contra hzV
    -- the component of the complement of `W` at `z` is unbounded, so it meets the frontier of `U`
    have hzW : z ∈ Wᶜ := fun h => hzV (subset_filledHull h)
    have hub : ¬ IsBounded (connectedComponentIn Wᶜ z) := hzV
    obtain ⟨y, hyC, hyU⟩ := not_subset.1 fun h : connectedComponentIn Wᶜ z ⊆ U => hub (hUb.subset h)
    obtain ⟨w, hwC, hwU⟩ : (connectedComponentIn Wᶜ z ∩ frontier U).Nonempty :=
      isPreconnected_connectedComponentIn.inter_frontier_nonempty ⟨z, mem_connectedComponentIn hzW, hzU⟩ ⟨y, hyC, hyU⟩
    exact connectedComponentIn_subset _ _ hwC (hfrU hwU)
  · exact subset_filledHull (hfrU (by rw [hUo.frontier_eq]; exact ⟨hz, hzU⟩))

end

end MLC.Foundations.Thick

import Mathlib

/-!
# Peano-type criteria for local connectivity

This module collects the point-set criteria that translate local connectivity of a compact set
into statements about finite covers and about nests of connected neighbourhoods. They are the
topological half of every route to MLC discussed in the problem trees: Yoccoz's reduction asks for
nests of connected pieces that shrink, Schleicher's fibres ask for a directed family of connected
open sets with trivial intersection, and the Hahn–Mazurkiewicz–Sierpiński theory says that
local connectivity is exactly what a continuous image of the interval has.

* **Sierpiński's property S** (`HasPropertyS`): for every `ε > 0` the space is a finite union of
  connected sets of diameter at most `ε`. `locallyConnectedSpace_of_hasPropertyS` shows that
  property S gives local connectivity for every metric space, and
  `hasPropertyS_of_locallyConnectedSpace` that the converse holds for compact spaces
  (`locallyConnectedSpace_iff_hasPropertyS`).
* **Uniform local connectivity** (`IsULC`): points at distance `< δ` lie in a common connected set
  of diameter at most `ε`. A compact space is locally connected exactly when it is uniformly
  locally connected (`locallyConnectedSpace_iff_isULC`); this is the qualitative content of a
  modulus of continuity of a Carathéodory loop, and the quantity that any quantitative form of MLC
  (Hölder control, `Mlc/Research/PeanoObject.lean`) would sharpen.
* **Nests of connected neighbourhoods** (`connectedImKleinen_iff_exists_nest`): a point has
  arbitrarily small connected neighbourhoods exactly when it has a decreasing sequence of connected
  neighbourhoods that shrinks to it. The nests of the parapuzzle pieces of Yoccoz's argument are of
  this form.
* **The fibre criterion** (`exists_mem_subset_of_directed_trivial_fibre`,
  `connectedImKleinen_of_directed_trivial_fibre`): in a compact Hausdorff space, a downward
  directed family of open sets that contain `c` and whose closures meet in `{c}` is a neighbourhood
  basis of `c`; if its members are connected, the space is connected im kleinen at `c`. This is the
  abstract form of Schleicher's proof that a trivial fibre gives local connectivity: the content
  for the Mandelbrot set is that the wakes cut out by rational ray pairs form such a family
  (the Branch Theorem), which is not formalized.

What is not proved: the Hahn–Mazurkiewicz theorem (see `Mlc/Research/PeanoObject.lean`), and
every statement about the Mandelbrot set. Everything here is about arbitrary metric or
compact Hausdorff spaces.
-/

namespace MLC.Research.WAL

open Set Filter Topology Metric

noncomputable section

/-! ### Small sets and property S -/

section PropertyS

variable {X : Type*} [MetricSpace X]

/-- A set is `ε`-small when any two of its points are at distance at most `ε`. -/
def SmallSet (ε : ℝ) (A : Set X) : Prop := ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ ε

theorem smallSet_closure {ε : ℝ} {A : Set X} (h : SmallSet ε A) : SmallSet ε (closure A) := by
  have hcl : IsClosed {p : X × X | dist p.1 p.2 ≤ ε} :=
    isClosed_le (continuous_fst.dist continuous_snd) continuous_const
  have hsub : A ×ˢ A ⊆ {p : X × X | dist p.1 p.2 ≤ ε} := fun p hp => h p.1 hp.1 p.2 hp.2
  intro x hx y hy
  have : (x, y) ∈ closure (A ×ˢ A) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  exact (closure_minimal hsub hcl) this

theorem SmallSet.mono {ε ε' : ℝ} {A : Set X} (h : SmallSet ε A) (hε : ε ≤ ε') : SmallSet ε' A :=
  fun x hx y hy => (h x hx y hy).trans hε

/-- **Sierpiński's property S.** For every `ε > 0` the space is a finite union of connected sets
of diameter at most `ε`. -/
def HasPropertyS (X : Type*) [MetricSpace X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset (Set X),
    (∀ A ∈ s, IsConnected A ∧ SmallSet ε A) ∧ (⋃ A ∈ s, A) = univ

/-- **Property S gives local connectivity.** The union of the closures, among the finitely many
small connected sets, that contain a given point is a small connected neighbourhood of it: the
remaining closures form a closed set that misses the point. No compactness is needed. -/
theorem locallyConnectedSpace_of_hasPropertyS (h : HasPropertyS X) : LocallyConnectedSpace X := by
  classical
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s, hs, hcover⟩ := h (ε / 2) (half_pos hε)
  let near : Finset (Set X) := s.filter fun B => x ∈ closure B
  let far : Finset (Set X) := s.filter fun B => x ∉ closure B
  let N : Set X := ⋃ B ∈ near, closure B
  let F : Set X := ⋃ B ∈ far, closure B
  have hFclosed : IsClosed F := isClosed_biUnion_finset fun B _ => isClosed_closure
  have hxF : x ∉ F := by
    intro hx
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hB).2 hxB
  have hNnhds : N ∈ 𝓝 x := by
    refine Filter.mem_of_superset (hFclosed.isOpen_compl.mem_nhds hxF) ?_
    intro y hy
    have hy' : y ∈ ⋃ A ∈ s, A := by rw [hcover]; exact mem_univ y
    obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp hy'
    by_cases hxB : x ∈ closure B
    · exact mem_iUnion₂.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hxB⟩, subset_closure hyB⟩
    · exact absurd (mem_iUnion₂.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hxB⟩, subset_closure hyB⟩) hy
  have hNconn : IsPreconnected N := by
    have : N = ⋃₀ ((fun B => closure B) '' (near : Set (Set X))) := by
      ext y
      simp only [N, mem_iUnion, mem_sUnion, mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨B, hB, hy⟩
        exact ⟨closure B, ⟨B, hB, rfl⟩, hy⟩
      · rintro ⟨_, ⟨B, hB, rfl⟩, hy⟩
        exact ⟨B, hB, hy⟩
    rw [this]
    refine isPreconnected_sUnion x _ ?_ ?_
    · rintro _ ⟨B, hB, rfl⟩
      exact (Finset.mem_filter.mp hB).2
    · rintro _ ⟨B, hB, rfl⟩
      exact (hs B (Finset.mem_filter.mp hB).1).1.isPreconnected.closure
  refine ⟨N, hNnhds, hNconn, fun y hy => ?_⟩
  obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp hy
  have hsm := smallSet_closure (hs B (Finset.mem_filter.mp hB).1).2
  exact hεU (mem_ball.mpr (lt_of_le_of_lt (hsm y hyB x (Finset.mem_filter.mp hB).2)
    (half_lt_self hε)))

/-- **Local connectivity gives property S for compact spaces**: cover the space by finitely many
connected open sets of small diameter. -/
theorem hasPropertyS_of_locallyConnectedSpace [CompactSpace X] [LocallyConnectedSpace X] :
    HasPropertyS X := by
  classical
  intro ε hε
  have hex : ∀ x : X, ∃ V : Set X, V ⊆ ball x (ε / 2) ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V := fun x =>
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace X› x _
      (ball_mem_nhds x (half_pos hε))
  choose V hVsub hVopen hxV hVconn using hex
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V fun x => (hVopen x).mem_nhds (hxV x)
  refine ⟨t.image V, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hA
    refine ⟨hVconn x, fun y hy z hz => ?_⟩
    have h1 := mem_ball.mp (hVsub x hy)
    have h2 := mem_ball.mp (hVsub x hz)
    calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := by rw [dist_comm x z]; linarith
      _ = ε := by ring
  · rw [Set.top_eq_univ] at ht
    refine eq_univ_of_forall fun y => ?_
    have hy : y ∈ ⋃ x ∈ t, V x := by rw [ht]; exact mem_univ y
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨V x, Finset.mem_image_of_mem V hx, hyx⟩

/-- **Sierpiński's criterion.** A compact metric space is locally connected exactly when it has
property S. -/
theorem locallyConnectedSpace_iff_hasPropertyS [CompactSpace X] :
    LocallyConnectedSpace X ↔ HasPropertyS X :=
  ⟨fun _ => hasPropertyS_of_locallyConnectedSpace, locallyConnectedSpace_of_hasPropertyS⟩

end PropertyS

/-! ### Uniform local connectivity -/

section ULC

variable {X : Type*} [MetricSpace X]

/-- **Uniform local connectivity.** For every `ε > 0` there is `δ > 0` such that any two points at
distance `< δ` lie in a common connected set of diameter at most `ε`. -/
def IsULC (X : Type*) [MetricSpace X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, dist x y < δ →
    ∃ A : Set X, IsConnected A ∧ x ∈ A ∧ y ∈ A ∧ SmallSet ε A

/-- Uniform local connectivity gives local connectivity: the union of the connecting sets from a
point to the points of a small ball is a connected neighbourhood. -/
theorem locallyConnectedSpace_of_isULC (h : IsULC X) : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ, hδ, hδA⟩ := h (ε / 2) (half_pos hε)
  choose! A hAconn hxA hyA hAsmall using hδA
  let V : Set X := ⋃ y ∈ ball x δ, A x y
  have hVnhds : V ∈ 𝓝 x :=
    Filter.mem_of_superset (ball_mem_nhds x hδ) fun y hy =>
      mem_iUnion₂.mpr ⟨y, hy, hyA x y (by simpa [dist_comm] using mem_ball.mp hy)⟩
  have hVconn : IsPreconnected V := by
    have : V = ⋃₀ ((fun y => A x y) '' ball x δ) := by
      ext z
      simp only [V, mem_iUnion, mem_sUnion, mem_image]
      constructor
      · rintro ⟨y, hy, hz⟩
        exact ⟨A x y, ⟨y, hy, rfl⟩, hz⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, hz⟩
        exact ⟨y, hy, hz⟩
    rw [this]
    refine isPreconnected_sUnion x _ ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hxA x y (by simpa [dist_comm] using mem_ball.mp hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact (hAconn x y (by simpa [dist_comm] using mem_ball.mp hy)).isPreconnected
  refine ⟨V, hVnhds, hVconn, fun z hz => ?_⟩
  obtain ⟨y, hy, hzA⟩ := mem_iUnion₂.mp hz
  have hyd : dist x y < δ := by simpa [dist_comm] using mem_ball.mp hy
  exact hεU (mem_ball.mpr (lt_of_le_of_lt (hAsmall x y hyd z hzA x (hxA x y hyd))
    (half_lt_self hε)))

/-- A compact locally connected space is uniformly locally connected (Lebesgue number of a cover
by small connected open sets). -/
theorem isULC_of_locallyConnectedSpace [CompactSpace X] [LocallyConnectedSpace X] : IsULC X := by
  intro ε hε
  have hex : ∀ x : X, ∃ V : Set X, V ⊆ ball x (ε / 2) ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V := fun x =>
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace X› x _
      (ball_mem_nhds x (half_pos hε))
  choose V hVsub hVopen hxV hVconn using hex
  obtain ⟨δ, hδ, hδV⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set X)) (c := V)
    isCompact_univ hVopen fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  obtain ⟨i, hi⟩ := hδV x (mem_univ x)
  have hyi : y ∈ V i := hi (mem_ball'.mpr hxy)
  have hxi : x ∈ V i := hi (mem_ball_self hδ)
  refine ⟨V i, hVconn i, hxi, hyi, fun a ha b hb => ?_⟩
  have h1 := mem_ball.mp (hVsub i ha)
  have h2 := mem_ball.mp (hVsub i hb)
  calc dist a b ≤ dist a i + dist i b := dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := by rw [dist_comm i b]; linarith
    _ = ε := by ring

/-- **A compact metric space is locally connected exactly when it is uniformly locally
connected.** -/
theorem locallyConnectedSpace_iff_isULC [CompactSpace X] :
    LocallyConnectedSpace X ↔ IsULC X :=
  ⟨fun _ => isULC_of_locallyConnectedSpace, locallyConnectedSpace_of_isULC⟩

end ULC

/-! ### Nests of connected neighbourhoods -/

section Nests

variable {X : Type*} [MetricSpace X]

/-- **Connected im kleinen at `x`, as a nest.** A point has arbitrarily small connected
neighbourhoods exactly when it has a decreasing sequence of connected neighbourhoods that shrinks
to it. -/
theorem connectedImKleinen_iff_exists_nest {x : X} :
    (∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsPreconnected V ∧ V ⊆ U) ↔
      ∃ V : ℕ → Set X, (∀ n, V n ∈ 𝓝 x ∧ IsPreconnected (V n)) ∧ Antitone V ∧
        ∀ ε : ℝ, 0 < ε → ∃ n, V n ⊆ ball x ε := by
  constructor
  · intro h
    have hbasis : (𝓝 x).HasBasis (fun s : Set X => s ∈ 𝓝 x ∧ IsPreconnected s) id :=
      ⟨fun U => ⟨fun hU => by
        obtain ⟨V, hV, hconn, hVU⟩ := h U hU
        exact ⟨V, ⟨hV, hconn⟩, hVU⟩, fun ⟨V, ⟨hV, _⟩, hVU⟩ => Filter.mem_of_superset hV hVU⟩⟩
    obtain ⟨V, hV, hanti⟩ := hbasis.exists_antitone_subbasis
    refine ⟨fun n => id (V n), fun n => hV n, hanti.antitone, fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := hanti.mem_iff.mp (ball_mem_nhds x hε)
    exact ⟨n, hn⟩
  · rintro ⟨V, hV, -, hshrink⟩ U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := hshrink ε hε
    exact ⟨V n, (hV n).1, (hV n).2, hn.trans hεU⟩

end Nests

/-! ### The fibre criterion -/

section Fibre

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- **The fibre criterion, neighbourhood form.** Let `𝒲` be a nonempty family of open sets of a
compact space, downward directed under inclusion, such that for every point `c' ≠ c` some member has
closure missing `c'`. Then every neighbourhood of `c` contains a member of `𝒲`; if each member
contains `c`, the family is a neighbourhood basis of `c`. Only the closures of the members enter, so
openness of the members is not used here (it is used in the connected form below to make the members
neighbourhoods). -/
theorem exists_mem_subset_of_directed_trivial_fibre {c : K} {𝒲 : Set (Set K)}
    (hne : 𝒲.Nonempty) (hdir : DirectedOn (· ⊇ ·) 𝒲)
    (hsep : ∀ c' : K, c' ≠ c → ∃ W ∈ 𝒲, c' ∉ closure W) {U : Set K} (hU : U ∈ 𝓝 c) :
    ∃ W ∈ 𝒲, W ⊆ U := by
  classical
  have _ : Nonempty 𝒲 := hne.to_subtype
  have hUo : IsOpen (interior U) := isOpen_interior
  have hcU : c ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  have hcompact : IsCompact (interior U)ᶜ := hUo.isClosed_compl.isCompact
  have hcover : (interior U)ᶜ ⊆ ⋃ W : 𝒲, (closure (W : Set K))ᶜ := by
    intro y hy
    have hyc : y ≠ c := fun h => hy (h ▸ hcU)
    obtain ⟨W, hW, hyW⟩ := hsep y hyc
    exact mem_iUnion.mpr ⟨⟨W, hW⟩, hyW⟩
  have hdirected : Directed (· ⊆ ·) fun W : 𝒲 => (closure (W : Set K))ᶜ := by
    intro W₁ W₂
    obtain ⟨W₃, hW₃, h31, h32⟩ := hdir W₁.1 W₁.2 W₂.1 W₂.2
    exact ⟨⟨W₃, hW₃⟩, compl_subset_compl.mpr (closure_mono h31),
      compl_subset_compl.mpr (closure_mono h32)⟩
  obtain ⟨W, hW⟩ := hcompact.elim_directed_cover (fun W : 𝒲 => (closure (W : Set K))ᶜ)
    (fun W => isClosed_closure.isOpen_compl) hcover hdirected
  refine ⟨W.1, W.2, fun z hz => ?_⟩
  by_contra hzU
  have hz' : z ∈ (interior U)ᶜ := fun hzi => hzU (interior_subset hzi)
  exact hW hz' (subset_closure hz)

/-- **The fibre criterion, connected form** (the abstract content of Schleicher's Proposition 3.5):
if in addition every member of the family is connected and contains `c`, the space is connected im
kleinen at `c`, and the connected neighbourhoods are the members of the family. -/
theorem connectedImKleinen_of_directed_trivial_fibre {c : K} {𝒲 : Set (Set K)}
    (hne : 𝒲.Nonempty) (hopen : ∀ W ∈ 𝒲, IsOpen W) (hmem : ∀ W ∈ 𝒲, c ∈ W)
    (hconn : ∀ W ∈ 𝒲, IsPreconnected W) (hdir : DirectedOn (· ⊇ ·) 𝒲)
    (hsep : ∀ c' : K, c' ≠ c → ∃ W ∈ 𝒲, c' ∉ closure W) :
    ∀ U ∈ 𝓝 c, ∃ V ∈ 𝓝 c, IsPreconnected V ∧ V ⊆ U := by
  intro U hU
  obtain ⟨W, hW, hWU⟩ := exists_mem_subset_of_directed_trivial_fibre hne hdir hsep hU
  exact ⟨W, (hopen W hW).mem_nhds (hmem W hW), hconn W hW, hWU⟩

end Fibre

end

end MLC.Research.WAL

import Mlc.Research.ConnectedHull
import Mlc.Research.ParameterGeometry

/-!
# Nests of copies, their limit points, and the area argument

A hyperbolic component `H` of `M` is the center of a little copy `M_H` of `M` (tuning), and the copies
are nested along a word of tunings. Yoccoz's reduction (equation (2.1) of Dudko's survey,
arXiv:2512.24171) says that MLC holds exactly when every strictly nested sequence of copies has a
kernel that is a point. This file isolates the topology and the counting behind that statement. Every
hypothesis about `M` is an argument: a family of copies, or a monoid of tunings acting on a space, is
supplied by the caller, and what `M` must supply is the content of Problems 4.3 and 4.4 and of
Conjecture 1.2 of the survey.

**Nests of compact sets** (`Nest`). The kernel `⋂ K n` of a nest of compact connected sets is compact,
nonempty and connected; if the complements of the `K n` are connected (the sets are *full*) the
complement of the kernel is connected, so the kernel is a full continuum (`isConnected_compl_iInter`),
which in the plane means that its Čech cohomology vanishes. The cluster points of a sequence
`z n ∈ K n` lie in the kernel. The diameters of the `K n` tend to `0` exactly when the kernel has at
most one point (`tendsto_diam_zero_iff`), and then every sequence `z n ∈ K n` converges to that
point (`exists_unique_limit`): the centers of the copies converge exactly when the nest shrinks to a
point. Shrinking is invariant under homeomorphisms of compact sets
(`tendsto_diam_zero_iff_of_homeomorph`), so the homeomorphisms between `M`, the parabolic Mandelbrot
set and the connectedness locus of the modular matings transfer shrinking nests with no estimate.

**Finitely many large copies.** If for every `ε > 0` only finitely many copies have diameter at least
`ε`, then along every enumeration without repetition the diameters tend to `0`
(`tendsto_diam_of_injective`), every chain of copies is eventually constant or shrinks
(`copyChain_const_or_shrinks`), and the shrinking is uniform in every notion of depth
(`uniform_shrink_of_finite_large`). With finitely many windows of each period, the finiteness is the
statement that the diameter of the copy of a window tends to `0` with its period
(`finite_large_iff_exists_period`). The finiteness is open for `M`, and it implies MLC.

**The area argument of the survey** (§1.2). If the cores of distinct windows (the hyperbolic
components) are disjoint measurable subsets of a bounded set and the area of the core is at least `κ`
times the square of the diameter of the copy, only finitely many copies are large
(`finite_large_of_fat_cores`), so every nest of copies has a kernel that is one point and its centers
converge to it (`exists_unique_limit_of_fat_cores`). The hypothesis on the area is Conjecture 1.2:
the diameter of a hyperbolic component is comparable to that of its copy. A converse for families of
fat copies: for a laminar family in which every member has finitely many larger members, finiteness
of the large copies is equivalent to the shrinking of every chain
(`finite_large_iff_chains_shrink`), by Ramsey's theorem for pairs and packing. For a nest of fat sets
shrinking is equivalent to a kernel of measure zero (`tendsto_diam_zero_iff_volume_kernel_zero`), and
a connected nest of fat pieces with a kernel of measure zero gives local connectivity
(`ConnectedNest.locallyConnectedAt_of_fat_null_kernel`).

**The monoid of tunings.** A monoid `W` acting on a space `X` has copies `copyOf w`, nested along
products. If the nest of a window `w` shrinks, then `w` has a unique fixed point `Z`, and
`w ^ n • x → Z` for every `x` (`exists_unique_fixedPoint_of_shrinking`): the centers `z_w^j` of the
iterated tunings converge to the self-similar point `Z_w`. The hypothesis cannot be dropped: an
injective continuous map of the square with nested images and a fixed point can have orbits that do
not converge (`not_tendsto_orbit_skewSquare`). A unit of the monoid acts surjectively, so if every
window other than `1` has a proper copy, the monoid has no non-trivial unit
(`units_eq_one_of_proper_copies`): the tunings form a semigroup, not a group of scalings. A symmetry
that intertwines the tunings (complex conjugation) carries fixed points to fixed points
(`smul_fixed_of_equivariant`).

**The traversal.** If the positions of the windows along the boundary are dense, no window is the
first one met after a starting position (`not_exists_first_of_dense`): the rational angles of the
roots are dense in the circle, so the draft "the first mini-copy met" has no meaning for the order of
angles. Ordered first by period and then by position, the windows are enumerated by the natural
numbers, because there are finitely many windows of each period (`encounterIndex_injective`).
-/

namespace MLC.Research

open Set Filter Topology Metric MeasureTheory

noncomputable section

namespace Nest

variable {X : Type*} {K : ℕ → Set X}

section Topology

variable [TopologicalSpace X]

theorem isCompact_iInter [T2Space X] (hK : ∀ n, IsCompact (K n)) : IsCompact (⋂ n, K n) :=
  (hK 0).of_isClosed_subset (isClosed_iInter fun n => (hK n).isClosed) (iInter_subset _ 0)

theorem nonempty_iInter [T2Space X] (hK : ∀ n, IsCompact (K n)) (hne : ∀ n, (K n).Nonempty)
    (hanti : Antitone K) : (⋂ n, K n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n => hanti (Nat.le_succ n)) hne (hK 0) fun n => (hK n).isClosed

theorem isConnected_iInter [T2Space X] (hK : ∀ n, IsCompact (K n))
    (hconn : ∀ n, IsConnected (K n)) (hanti : Antitone K) :
    IsCompact (⋂ n, K n) ∧ IsConnected (⋂ n, K n) := by
  have hd : DirectedOn (· ⊇ ·) (range K) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨K (max m n), ⟨_, rfl⟩, hanti (le_max_left _ _), hanti (le_max_right _ _)⟩
  have h := directed_intersection_continuum (S := range K) (range_nonempty K) hd
    (by rintro _ ⟨n, rfl⟩; exact hK n) (by rintro _ ⟨n, rfl⟩; exact hconn n)
  simpa [sInter_range] using h

/-- The complement of the kernel of a nest of sets with preconnected complements is preconnected:
it is the increasing union of the complements. -/
theorem isPreconnected_compl_iInter (hK : ∀ n, IsPreconnected (K n)ᶜ) (hanti : Antitone K) :
    IsPreconnected (⋂ n, K n)ᶜ := by
  rw [compl_iInter]
  have hd : DirectedOn (· ⊆ ·) (range fun n => (K n)ᶜ) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨(K (max m n))ᶜ, ⟨_, rfl⟩, compl_subset_compl.2 (hanti (le_max_left _ _)),
      compl_subset_compl.2 (hanti (le_max_right _ _))⟩
  have h := IsPreconnected.sUnion_directed hd (by rintro _ ⟨n, rfl⟩; exact hK n)
  simpa [sUnion_range] using h

theorem isConnected_compl_iInter (hK : ∀ n, IsPreconnected (K n)ᶜ) (hne : (K 0)ᶜ.Nonempty)
    (hanti : Antitone K) : IsConnected (⋂ n, K n)ᶜ := by
  refine ⟨?_, isPreconnected_compl_iInter hK hanti⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, fun h => hx (mem_iInter.1 h 0)⟩

/-- The cluster points of a sequence `z n ∈ K n` lie in the kernel. -/
theorem mem_iInter_of_mapClusterPt (hcl : ∀ n, IsClosed (K n)) (hanti : Antitone K)
    {z : ℕ → X} (hz : ∀ n, z n ∈ K n) {x : X} (hx : MapClusterPt x atTop z) :
    x ∈ ⋂ n, K n := by
  refine mem_iInter.2 fun n => ?_
  by_contra hxn
  have hopen : (K n)ᶜ ∈ 𝓝 x := (hcl n).isOpen_compl.mem_nhds hxn
  have h1 : ∃ᶠ m in atTop, z m ∈ (K n)ᶜ := mapClusterPt_iff_frequently.1 hx _ hopen
  have h2 : ∀ᶠ m in atTop, z m ∈ K n :=
    (eventually_ge_atTop n).mono fun m hm => hanti hm (hz m)
  obtain ⟨m, hm1, hm2⟩ := (h1.and_eventually h2).exists
  exact hm1 hm2

end Topology

section Metric

variable [MetricSpace X]

/-- The diameters of a nest of nonempty compact sets tend to `0` exactly when its kernel has at
most one point. -/
theorem tendsto_diam_zero_iff (hK : ∀ n, IsCompact (K n)) (hanti : Antitone K) :
    Tendsto (fun n => diam (K n)) atTop (𝓝 0) ↔ (⋂ n, K n).Subsingleton := by
  constructor
  · intro h x hx y hy
    have hle : ∀ n, dist x y ≤ diam (K n) := fun n =>
      dist_le_diam_of_mem (hK n).isBounded (mem_iInter.1 hx n) (mem_iInter.1 hy n)
    exact dist_le_zero.1 (ge_of_tendsto' h hle)
  · intro hsub
    rw [Metric.tendsto_atTop]
    intro ε hε
    let F : ℕ → Set (X × X) := fun n =>
      (K n ×ˢ K n) ∩ {p | ε / 2 ≤ dist p.1 p.2}
    have hFc : ∀ n, IsCompact (F n) := fun n =>
      ((hK n).prod (hK n)).inter_right
        (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    have hFa : ∀ n, F (n + 1) ⊆ F n := fun n p hp =>
      ⟨⟨hanti (Nat.le_succ n) hp.1.1, hanti (Nat.le_succ n) hp.1.2⟩, hp.2⟩
    have hempty : ∃ N, F N = ∅ := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hFa
        hcon (hFc 0) fun n => (hFc n).isClosed
      have h1 : p.1 ∈ ⋂ n, K n := mem_iInter.2 fun n => (mem_iInter.1 hp n).1.1
      have h2 : p.2 ∈ ⋂ n, K n := mem_iInter.2 fun n => (mem_iInter.1 hp n).1.2
      have h3 : ε / 2 ≤ dist p.1 p.2 := (mem_iInter.1 hp 0).2
      rw [hsub h1 h2, dist_self] at h3
      linarith
    obtain ⟨N, hN⟩ := hempty
    have hdiam : diam (K N) ≤ ε / 2 := by
      refine diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
      by_contra hlt
      push_neg at hlt
      have : (x, y) ∈ F N := ⟨⟨hx, hy⟩, hlt.le⟩
      rw [hN] at this
      exact this
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
    have := diam_mono (hanti hn) (hK N).isBounded
    linarith

/-- **A nest with shrinking diameters converges.** Every sequence `z n ∈ K n` converges to the
unique point of the kernel. -/
theorem exists_unique_limit (hK : ∀ n, IsCompact (K n)) (hne : ∀ n, (K n).Nonempty)
    (hanti : Antitone K) (hdiam : Tendsto (fun n => diam (K n)) atTop (𝓝 0))
    {z : ℕ → X} (hz : ∀ n, z n ∈ K n) :
    ∃ x, (⋂ n, K n) = {x} ∧ Tendsto z atTop (𝓝 x) := by
  have hsub := (tendsto_diam_zero_iff hK hanti).1 hdiam
  obtain ⟨x, hx⟩ := nonempty_iInter hK hne hanti
  have hsing : (⋂ n, K n) = {x} := hsub.eq_singleton_of_mem hx
  refine ⟨x, hsing, ?_⟩
  refine (hK 0).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => ?_) fun y _ hy => ?_
  · exact hanti (Nat.zero_le n) (hz n)
  · have := mem_iInter_of_mapClusterPt (fun n => (hK n).isClosed) hanti hz hy
    rw [hsing] at this
    exact this

end Metric

section Homeomorph

variable {Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- **Shrinking is invariant under homeomorphisms of compact sets.** A homeomorphism of metric
spaces carries a nest of compact sets with diameters tending to `0` to a nest with the same
property. The homeomorphisms between the Mandelbrot set, the parabolic Mandelbrot set and the
connectedness locus of the modular matings thus carry shrinking nests to shrinking nests, with no
estimate on the modulus. -/
theorem tendsto_diam_zero_iff_of_homeomorph (h : X ≃ₜ Y) (hK : ∀ n, IsCompact (K n))
    (hanti : Antitone K) :
    Tendsto (fun n => diam (K n)) atTop (𝓝 0) ↔ Tendsto (fun n => diam (h '' K n)) atTop (𝓝 0) := by
  rw [tendsto_diam_zero_iff hK hanti,
    tendsto_diam_zero_iff (fun n => (hK n).image h.continuous)
      (fun m n hmn => image_mono (hanti hmn)),
    ← image_iInter h.bijective]
  exact (h.injective.subsingleton_image_iff).symm

end Homeomorph

end Nest

/-! ### Families of copies -/

section Copies

variable {X : Type*}

/-- A chain of copies: a nested sequence of members of the family `𝒞`. -/
structure CopyChain (𝒞 : Set (Set X)) (a : ℕ → Set X) : Prop where
  mem : ∀ n, a n ∈ 𝒞
  nested : ∀ n, a (n + 1) ⊆ a n

theorem CopyChain.antitone {𝒞 : Set (Set X)} {a : ℕ → Set X} (h : CopyChain 𝒞 a) :
    Antitone a :=
  antitone_nat_of_succ_le h.nested

section MetricCopies

variable [MetricSpace X] {𝒞 : Set (Set X)}

/-- **Finitely many large copies force every chain to stabilize or to shrink.** If for every
`ε > 0` only finitely many members of the family have diameter at least `ε`, a chain of copies is
eventually constant or its diameters tend to `0`. -/
theorem copyChain_const_or_shrinks (hbdd : ∀ s ∈ 𝒞, Bornology.IsBounded s)
    (hfin : ∀ ε > 0, {s ∈ 𝒞 | ε ≤ diam s}.Finite) {a : ℕ → Set X} (ha : CopyChain 𝒞 a) :
    (∃ N, ∀ n, N ≤ n → a n = a N) ∨ Tendsto (fun n => diam (a n)) atTop (𝓝 0) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnc, hnt⟩ := hcon
  rw [Metric.tendsto_atTop] at hnt
  push_neg at hnt
  obtain ⟨ε, hε, hfreq⟩ := hnt
  have hdiam_anti : ∀ {m n}, m ≤ n → diam (a n) ≤ diam (a m) := fun {m n} hmn =>
    diam_mono (ha.antitone hmn) (hbdd _ (ha.mem m))
  have hall : ∀ m, ε ≤ diam (a m) := by
    intro m
    obtain ⟨n, hn, hεn⟩ := hfreq m
    rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg] at hεn
    exact hεn.trans (hdiam_anti hn)
  have hrange : (range a).Finite :=
    (hfin ε hε).subset (by rintro _ ⟨n, rfl⟩; exact ⟨ha.mem n, hall n⟩)
  obtain ⟨_, ⟨m, rfl⟩, hmin⟩ := hrange.exists_minimal (range_nonempty a)
  obtain ⟨n, hn, hne⟩ := hnc m
  have hsub : a n ⊆ a m := ha.antitone hn
  exact hne (subset_antisymm hsub (hmin ⟨n, rfl⟩ hsub))

/-- **Finitely many large copies give uniform shrinking in any depth.** For every function `depth`
on the family, the copies of large depth are small: `sup` over the finitely many large copies of
their depths is a bound. -/
theorem uniform_shrink_of_finite_large (depth : Set X → ℕ)
    (hfin : ∀ ε > 0, {s ∈ 𝒞 | ε ≤ diam s}.Finite) :
    ∀ ε > 0, ∃ N, ∀ s ∈ 𝒞, N ≤ depth s → diam s < ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := ((hfin ε hε).image depth).bddAbove
  refine ⟨B + 1, fun s hs hN => ?_⟩
  by_contra hge
  push_neg at hge
  have : depth s ≤ B := hB ⟨s, ⟨hs, hge⟩, rfl⟩
  omega

end MetricCopies

section Indexed

variable {W : Type*} [MetricSpace X]

/-- **Along every enumeration without repetition the copies shrink**, when only finitely many copies
are large. -/
theorem tendsto_diam_of_injective {copy : W → Set X}
    (hfin : ∀ ε > 0, {w | ε ≤ diam (copy w)}.Finite) {a : ℕ → W} (ha : Function.Injective a) :
    Tendsto (fun n => diam (copy (a n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := ((hfin ε hε).preimage ha.injOn).bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  by_contra hge
  push_neg at hge
  have : n ≤ N := hN hge
  omega

/-- **Finitely many large copies means that the diameters tend to `0` with the period.** There are
finitely many windows of each period, and the copy of a window of large period is small. -/
theorem finite_large_iff_exists_period (copy : W → Set X) (period : W → ℕ)
    (hfin : ∀ p, {w | period w = p}.Finite) :
    (∀ ε > 0, {w | ε ≤ diam (copy w)}.Finite) ↔
      ∀ ε > 0, ∃ N, ∀ w, N ≤ period w → diam (copy w) < ε := by
  constructor
  · intro h ε hε
    obtain ⟨B, hB⟩ := ((h ε hε).image period).bddAbove
    refine ⟨B + 1, fun w hw => ?_⟩
    by_contra hge
    push_neg at hge
    have : period w ≤ B := hB ⟨w, hge, rfl⟩
    omega
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ((Set.finite_Iio N).biUnion fun p _ => hfin p).subset fun w hw => ?_
    have : period w < N := by
      by_contra hge
      push_neg at hge
      exact absurd (hN w hge) (not_lt.2 hw)
    exact mem_iUnion₂.2 ⟨period w, this, rfl⟩

end Indexed

section Plane

variable {W : Type*}

/-- **Packing.** A family of pairwise disjoint measurable subsets of a bounded set of the plane, each
of measure at least `c > 0`, is finite. -/
theorem finite_of_disjoint_volume_ge {ι : Type*} {s : ι → Set ℂ}
    (hmeas : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s)) {B : Set ℂ}
    (hB : Bornology.IsBounded B) (hsub : ∀ i, s i ⊆ B) {c : ENNReal} (hc : c ≠ 0)
    (hvol : ∀ i, c ≤ volume (s i)) : Finite ι := by
  by_contra hinf
  haveI : Infinite ι := not_finite_iff_infinite.1 hinf
  let f := Infinite.natEmbedding ι
  have hd : Pairwise (Function.onFun Disjoint fun n => s (f n)) := fun m n hmn =>
    hdisj fun h => hmn (f.injective h)
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : ℂ)
  have hsub' : (⋃ n, s (f n)) ⊆ closedBall (0 : ℂ) r := fun z hz => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    exact hr (hsub _ hn)
  have hfin : volume (⋃ n, s (f n)) < ⊤ :=
    (measure_mono hsub').trans_lt measure_closedBall_lt_top
  rw [measure_iUnion hd fun n => hmeas _] at hfin
  have htop : ∑' _ : ℕ, c = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hc
  exact absurd (htop ▸ ENNReal.tsum_le_tsum fun n => hvol (f n)) (not_le.2 hfin)

/-- **Bounded geometry of the hyperbolic components gives finitely many large copies**
(Dudko's Conjecture 1.2 with the area argument of his §1.2). Let every window have a copy and a
core (the hyperbolic component at its center). If the cores of distinct windows are disjoint
measurable subsets of a bounded set and the area of the core is at least `κ` times the square of the
diameter of the copy, then for every `ε > 0` only finitely many copies have diameter at least `ε`. -/
theorem finite_large_of_fat_cores {copy core : W → Set ℂ} (hmeas : ∀ w, MeasurableSet (core w))
    (hdisj : Pairwise (Function.onFun Disjoint core)) {B : Set ℂ} (hB : Bornology.IsBounded B)
    (hsub : ∀ w, core w ⊆ B) {κ : ℝ} (hκ : 0 < κ)
    (hfat : ∀ w, ENNReal.ofReal (κ * diam (copy w) ^ 2) ≤ volume (core w)) :
    ∀ ε > 0, {w | ε ≤ diam (copy w)}.Finite := by
  intro ε hε
  have hpos : ENNReal.ofReal (κ * ε ^ 2) ≠ 0 := by
    simpa using mul_pos hκ (pow_pos hε 2)
  have := finite_of_disjoint_volume_ge
    (s := fun w : {w // ε ≤ diam (copy w)} => core w) (fun w => hmeas _)
    (fun v w hvw => hdisj fun h => hvw (Subtype.ext h)) hB (fun w => hsub _) hpos
    (fun w => (ENNReal.ofReal_le_ofReal (by have := w.2; gcongr)).trans (hfat _))
  exact Set.finite_coe_iff.1 this

/-- **Every nest of copies shrinks, and its centers converge.** Under the hypotheses of
`finite_large_of_fat_cores`, the copies of a strictly nested sequence of windows (distinct windows,
nested compact nonempty copies) have a kernel that is a single point, and every sequence of points of
the copies converges to it. This is the statement (2.1) of the survey, the reduction of MLC due to
Yoccoz, for the windows of the family. -/
theorem exists_unique_limit_of_fat_cores {copy core : W → Set ℂ}
    (hmeas : ∀ w, MeasurableSet (core w)) (hdisj : Pairwise (Function.onFun Disjoint core))
    {B : Set ℂ} (hB : Bornology.IsBounded B) (hsub : ∀ w, core w ⊆ B) {κ : ℝ} (hκ : 0 < κ)
    (hfat : ∀ w, ENNReal.ofReal (κ * diam (copy w) ^ 2) ≤ volume (core w)) {a : ℕ → W}
    (ha : Function.Injective a) (hnest : ∀ n, copy (a (n + 1)) ⊆ copy (a n))
    (hcpt : ∀ n, IsCompact (copy (a n))) (hne : ∀ n, (copy (a n)).Nonempty) {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ copy (a n)) :
    ∃ Z, (⋂ n, copy (a n)) = {Z} ∧ Tendsto z atTop (𝓝 Z) :=
  Nest.exists_unique_limit hcpt hne (antitone_nat_of_succ_le hnest)
    (tendsto_diam_of_injective (finite_large_of_fat_cores hmeas hdisj hB hsub hκ hfat) ha) hz

variable {𝒞 : Set (Set ℂ)}

/-- **Shrinking of every chain gives finitely many large copies**, for a family of compact sets of
the plane that is laminar (two members are nested or disjoint), uniformly fat (the area of a member
is at least `κ` times the square of its diameter), bounded, and in which every member has only
finitely many larger members.

An infinite family of copies of diameter at least `ε` contains, by Ramsey's theorem for pairs, an
infinite decreasing chain (which does not shrink), an infinite increasing chain (excluded by the
finiteness of the larger members), or infinitely many pairwise incomparable members, which are
disjoint by laminarity; disjoint members of area at least `κ ε²` do not fit in a bounded region. -/
theorem finite_large_of_chains_shrink (hcpt : ∀ s ∈ 𝒞, IsCompact s)
    (hbdd : Bornology.IsBounded (⋃₀ 𝒞))
    (hlam : ∀ s ∈ 𝒞, ∀ t ∈ 𝒞, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t) {κ : ℝ} (hκ : 0 < κ)
    (hfat : ∀ s ∈ 𝒞, ENNReal.ofReal (κ * diam s ^ 2) ≤ volume s)
    (hanc : ∀ s ∈ 𝒞, {t ∈ 𝒞 | s ⊂ t}.Finite)
    (hchain : ∀ a, CopyChain 𝒞 a →
      (∃ N, ∀ n, N ≤ n → a n = a N) ∨ Tendsto (fun n => diam (a n)) atTop (𝓝 0)) :
    ∀ ε > 0, {s ∈ 𝒞 | ε ≤ diam s}.Finite := by
  intro ε hε
  by_contra hinf
  have hinf' : {s ∈ 𝒞 | ε ≤ diam s}.Infinite := hinf
  let f := hinf'.natEmbedding
  set g : ℕ → Set ℂ := fun n => (f n).1 with hg
  have hg_inj : Function.Injective g := fun m n h => f.injective (Subtype.ext h)
  have hg_mem : ∀ n, g n ∈ 𝒞 := fun n => (f n).2.1
  have hg_large : ∀ n, ε ≤ diam (g n) := fun n => (f n).2.2
  haveI : IsTrans (Set ℂ) (· ⊇ ·) := ⟨fun a b c hab hbc => hbc.trans hab⟩
  obtain ⟨φ, hφ⟩ := exists_increasing_or_nonincreasing_subseq (· ⊇ ·) g
  rcases hφ with hφ | hφ
  · -- an infinite decreasing chain of large copies
    have hch : CopyChain 𝒞 (fun n => g (φ n)) :=
      ⟨fun n => hg_mem _, fun n => hφ n (n + 1) (Nat.lt_succ_self n)⟩
    rcases hchain _ hch with ⟨N, hN⟩ | hlim
    · have h1 : g (φ (N + 1)) = g (φ (N + 2)) :=
        (hN (N + 1) (Nat.le_succ N)).trans (hN (N + 2) (by omega)).symm
      have := φ.injective (hg_inj h1)
      omega
    · have := ge_of_tendsto' hlim fun n => hg_large (φ n)
      linarith
  · -- no pair is nested downwards; look for an increasing chain or an antichain
    haveI : IsTrans (Set ℂ) (· ⊆ ·) := ⟨fun a b c hab hbc => hab.trans hbc⟩
    obtain ⟨ψ, hψ⟩ := exists_increasing_or_nonincreasing_subseq (· ⊆ ·) (fun n => g (φ n))
    have hnot_ge : ∀ m n, m < n → ¬ g (φ (ψ n)) ⊆ g (φ (ψ m)) := fun m n hmn =>
      hφ (ψ m) (ψ n) (ψ.strictMono hmn)
    have hinj : Function.Injective fun n => g (φ (ψ n)) := fun m n h =>
      ψ.injective (φ.injective (hg_inj h))
    rcases hψ with hψ | hψ
    · -- an infinite strictly increasing chain
      have hss : ∀ n, g (φ (ψ 0)) ⊂ g (φ (ψ (n + 1))) := fun n =>
        ssubset_of_subset_not_subset (hψ 0 (n + 1) (Nat.succ_pos n))
          (hnot_ge 0 (n + 1) (Nat.succ_pos n))
      have hinfr : (range fun n => g (φ (ψ (n + 1)))).Infinite :=
        infinite_range_of_injective fun m n h => Nat.succ_injective (hinj h)
      exact hinfr ((hanc _ (hg_mem _)).subset (by
        rintro _ ⟨n, rfl⟩
        exact ⟨hg_mem _, hss n⟩))
    · -- pairwise incomparable, hence pairwise disjoint, copies of diameter at least ε
      set k : ℕ → Set ℂ := fun n => g (φ (ψ n)) with hk
      have hdisj : Pairwise (Function.onFun Disjoint k) := by
        have hlt : ∀ m n, m < n → Disjoint (k m) (k n) := by
          intro m n hmn
          rcases hlam _ (hg_mem _) _ (hg_mem _) with h | h | h
          · exact absurd h (hψ m n hmn)
          · exact absurd h (hnot_ge m n hmn)
          · exact h
        intro m n hmn
        rcases lt_or_gt_of_ne hmn with h | h
        · exact hlt m n h
        · exact (hlt n m h).symm
      have hmeas : ∀ n, MeasurableSet (k n) := fun n => (hcpt _ (hg_mem _)).isClosed.measurableSet
      have hvol : ∀ n, ENNReal.ofReal (κ * ε ^ 2) ≤ volume (k n) := fun n =>
        (ENNReal.ofReal_le_ofReal (by
          have := hg_large (φ (ψ n))
          gcongr)).trans (hfat _ (hg_mem _))
      have hpos : ENNReal.ofReal (κ * ε ^ 2) ≠ 0 := by
        simpa using mul_pos hκ (pow_pos hε 2)
      obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : ℂ)
      have hsub : (⋃ n, k n) ⊆ closedBall (0 : ℂ) r := fun z hz => by
        obtain ⟨n, hn⟩ := mem_iUnion.1 hz
        exact hr ⟨k n, hg_mem _, hn⟩
      have hfin : volume (⋃ n, k n) < ⊤ :=
        (measure_mono hsub).trans_lt measure_closedBall_lt_top
      rw [measure_iUnion hdisj hmeas] at hfin
      have htop : ∑' _ : ℕ, ENNReal.ofReal (κ * ε ^ 2) = ⊤ :=
        ENNReal.tsum_const_eq_top_of_ne_zero hpos
      exact absurd (htop ▸ ENNReal.tsum_le_tsum hvol) (not_le.2 hfin)

/-- **Finiteness of the large copies is equivalent to the shrinking of every chain**, for a laminar,
uniformly fat, bounded family of compact sets of the plane in which every member has finitely many
larger members. -/
theorem finite_large_iff_chains_shrink (hcpt : ∀ s ∈ 𝒞, IsCompact s)
    (hbdd : Bornology.IsBounded (⋃₀ 𝒞))
    (hlam : ∀ s ∈ 𝒞, ∀ t ∈ 𝒞, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t) {κ : ℝ} (hκ : 0 < κ)
    (hfat : ∀ s ∈ 𝒞, ENNReal.ofReal (κ * diam s ^ 2) ≤ volume s)
    (hanc : ∀ s ∈ 𝒞, {t ∈ 𝒞 | s ⊂ t}.Finite) :
    (∀ ε > 0, {s ∈ 𝒞 | ε ≤ diam s}.Finite) ↔
      ∀ a, CopyChain 𝒞 a →
        (∃ N, ∀ n, N ≤ n → a n = a N) ∨ Tendsto (fun n => diam (a n)) atTop (𝓝 0) :=
  ⟨fun hfin _ ha => copyChain_const_or_shrinks (fun s hs => (hcpt s hs).isBounded) hfin ha,
    finite_large_of_chains_shrink hcpt hbdd hlam hκ hfat hanc⟩

/-- **The area criterion for shrinking.** A nest of compact sets of the plane whose area is at least
`κ` times the square of the diameter shrinks as soon as its kernel has measure zero. -/
theorem tendsto_diam_zero_of_volume_kernel_zero {K : ℕ → Set ℂ} (hK : ∀ n, IsCompact (K n))
    (hanti : Antitone K) {κ : ℝ} (hκ : 0 < κ)
    (hfat : ∀ n, ENNReal.ofReal (κ * diam (K n) ^ 2) ≤ volume (K n))
    (hnull : volume (⋂ n, K n) = 0) : Tendsto (fun n => diam (K n)) atTop (𝓝 0) := by
  have hmeas : ∀ n, NullMeasurableSet (K n) volume := fun n =>
    (hK n).isClosed.measurableSet.nullMeasurableSet
  have hlim : Tendsto (fun n => volume (K n)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop hmeas hanti ⟨0, (hK 0).measure_lt_top.ne⟩
    rwa [hnull] at this
  have hreal : Tendsto (fun n => (volume (K n)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simpa [Function.comp_def] using this
  have hle : ∀ n, κ * diam (K n) ^ 2 ≤ (volume (K n)).toReal := fun n =>
    (ENNReal.ofReal_le_iff_le_toReal (hK n).measure_lt_top.ne).1 (hfat n)
  have h2 : Tendsto (fun n => κ * diam (K n) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => by positivity) hle hreal
  have h3 : Tendsto (fun n => diam (K n) ^ 2) atTop (𝓝 0) := by
    have := h2.const_mul κ⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hκ.ne'] using this
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
  simpa [Function.comp_def, Real.sqrt_sq diam_nonneg] using h4

/-- **For a fat nest, shrinking is equivalent to a kernel of measure zero.** -/
theorem tendsto_diam_zero_iff_volume_kernel_zero {K : ℕ → Set ℂ} (hK : ∀ n, IsCompact (K n))
    (hanti : Antitone K) {κ : ℝ} (hκ : 0 < κ)
    (hfat : ∀ n, ENNReal.ofReal (κ * diam (K n) ^ 2) ≤ volume (K n)) :
    Tendsto (fun n => diam (K n)) atTop (𝓝 0) ↔ volume (⋂ n, K n) = 0 :=
  ⟨fun h => ((Nest.tendsto_diam_zero_iff hK hanti).1 h).measure_zero volume,
    tendsto_diam_zero_of_volume_kernel_zero hK hanti hκ hfat⟩

end Plane

end Copies

/-! ### The monoid of tunings -/

section Tuning

variable {W X : Type*} [Monoid W] [MulAction W X]

/-- The copy of a window `w`: the image of the whole space under the tuning of `w`. -/
def copyOf (w : W) : Set X := range fun x : X => w • x

theorem copyOf_one : copyOf (1 : W) = (univ : Set X) := by
  ext x
  exact ⟨fun _ => trivial, fun _ => ⟨x, one_smul W x⟩⟩

/-- Tuning inside a copy gives a smaller copy. -/
theorem copyOf_mul_subset (v w : W) : copyOf (X := X) (v * w) ⊆ copyOf v := by
  rintro _ ⟨x, rfl⟩
  exact ⟨w • x, (mul_smul v w x).symm⟩

/-- The windows of the word `a`: the partial products `a 0 * a 1 * ⋯ * a (n - 1)`. -/
def prefixProd (a : ℕ → W) : ℕ → W
  | 0 => 1
  | n + 1 => prefixProd a n * a n

theorem prefixProd_const (w : W) (n : ℕ) : prefixProd (fun _ => w) n = w ^ n := by
  induction n with
  | zero => rw [prefixProd, pow_zero]
  | succ n ih => rw [prefixProd, ih, pow_succ]

theorem copyOf_prefixProd_antitone (a : ℕ → W) :
    Antitone fun n => copyOf (X := X) (prefixProd a n) :=
  antitone_nat_of_succ_le fun n => copyOf_mul_subset (prefixProd a n) (a n)

theorem copyOf_pow_antitone (w : W) : Antitone fun n : ℕ => copyOf (X := X) (w ^ n) := by
  have := copyOf_prefixProd_antitone (X := X) (fun _ : ℕ => w)
  simpa only [prefixProd_const] using this

/-- The `n`-th centre of the word: the image of the base point under the `n`-th window. -/
def centre (a : ℕ → W) (x₀ : X) (n : ℕ) : X := prefixProd a n • x₀

theorem centre_mem_copyOf (a : ℕ → W) (x₀ : X) (n : ℕ) :
    centre a x₀ n ∈ copyOf (prefixProd a n) := ⟨x₀, rfl⟩

section Compact

variable [MetricSpace X] [CompactSpace X] [ContinuousConstSMul W X]

theorem isCompact_copyOf (w : W) : IsCompact (copyOf (X := X) w) :=
  isCompact_range (continuous_const_smul w)

/-- **The centres of a word converge when its copies shrink.** If the diameters of the copies of the
partial products tend to `0`, the centres `a₀ ⋯ a_{n-1} • x₀` converge to the only point of the
kernel of the nest, for every base point. -/
theorem tendsto_centre_of_shrinking (a : ℕ → W) (x₀ : X)
    (h : Tendsto (fun n => diam (copyOf (X := X) (prefixProd a n))) atTop (𝓝 0)) :
    ∃ Z, (⋂ n, copyOf (X := X) (prefixProd a n)) = {Z} ∧
      Tendsto (centre a x₀) atTop (𝓝 Z) :=
  Nest.exists_unique_limit (fun _ => isCompact_copyOf _)
    (fun n => ⟨_, centre_mem_copyOf a x₀ n⟩) (copyOf_prefixProd_antitone a) h
    (centre_mem_copyOf a x₀)

/-- The kernel of the nest of a window is invariant under the window. -/
theorem smul_image_kernel_pow [T2Space X] (w : W) :
    (fun x : X => w • x) '' (⋂ n, copyOf (X := X) (w ^ n)) = ⋂ n, copyOf (X := X) (w ^ n) := by
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine mem_iInter.2 fun n => ?_
    obtain ⟨y, hy⟩ := mem_iInter.1 hx n
    have hy' : w ^ n • y = x := hy
    have : w • x ∈ copyOf (X := X) (w ^ (n + 1)) :=
      ⟨y, by show w ^ (n + 1) • y = w • x; rw [pow_succ', mul_smul, hy']⟩
    exact copyOf_pow_antitone w (Nat.le_succ n) this
  · intro y hy
    let S : ℕ → Set X := fun n => copyOf (X := X) (w ^ n) ∩ {x | w • x = y}
    have hSc : ∀ n, IsCompact (S n) := fun n =>
      (isCompact_copyOf _).inter_right
        (isClosed_eq (continuous_const_smul w) continuous_const)
    have hSa : ∀ n, S (n + 1) ⊆ S n := fun n x hx =>
      ⟨copyOf_pow_antitone w (Nat.le_succ n) hx.1, hx.2⟩
    have hSne : ∀ n, (S n).Nonempty := fun n => by
      obtain ⟨x, hx⟩ := mem_iInter.1 hy (n + 1)
      have hx' : w ^ (n + 1) • x = y := hx
      exact ⟨w ^ n • x, ⟨x, rfl⟩, by
        show w • (w ^ n • x) = y
        rw [← mul_smul, ← pow_succ']; exact hx'⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hSa
      hSne (hSc 0) fun n => (hSc n).isClosed
    exact ⟨x, mem_iInter.2 fun n => (mem_iInter.1 hx n).1, (mem_iInter.1 hx 0).2⟩

/-- **The self-similar point of a window.** If the nest of the window `w` shrinks, then `w` has a
unique fixed point `Z`, and `w ^ n • x` converges to `Z` for every point `x`. -/
theorem exists_unique_fixedPoint_of_shrinking [T2Space X] [Nonempty X] (w : W)
    (h : Tendsto (fun n => diam (copyOf (X := X) (w ^ n))) atTop (𝓝 0)) :
    ∃ Z : X, w • Z = Z ∧ (∀ Y, w • Y = Y → Y = Z) ∧
      ∀ x : X, Tendsto (fun n => w ^ n • x) atTop (𝓝 Z) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hlim : ∀ x : X, ∃ Z, (⋂ n, copyOf (X := X) (w ^ n)) = {Z} ∧
      Tendsto (fun n => w ^ n • x) atTop (𝓝 Z) := fun x =>
    Nest.exists_unique_limit (fun n => isCompact_copyOf _) (fun n => ⟨_, ⟨x, rfl⟩⟩)
      (copyOf_pow_antitone w) h (fun n => ⟨x, rfl⟩)
  obtain ⟨Z, hZ, -⟩ := hlim x₀
  refine ⟨Z, ?_, ?_, fun x => ?_⟩
  · have := smul_image_kernel_pow (X := X) w
    rw [hZ, image_singleton] at this
    exact singleton_eq_singleton_iff.1 this
  · intro Y hY
    have hpow : ∀ n : ℕ, w ^ n • Y = Y := fun n => by
      induction n with
      | zero => rw [pow_zero]; exact one_smul W Y
      | succ n ih => rw [pow_succ', mul_smul, ih, hY]
    have : Y ∈ ⋂ n, copyOf (X := X) (w ^ n) :=
      mem_iInter.2 fun n => ⟨Y, hpow n⟩
    rw [hZ] at this
    exact this
  · obtain ⟨Z', hZ', hx⟩ := hlim x
    rw [hZ] at hZ'
    rwa [singleton_eq_singleton_iff.1 hZ']

end Compact

/-- A unit of the monoid acts surjectively: a copy of a unit is the whole space. -/
theorem surjective_smul_of_isUnit {w : W} (hw : IsUnit w) :
    Function.Surjective fun x : X => w • x := by
  obtain ⟨u, rfl⟩ := hw
  intro y
  exact ⟨(↑u⁻¹ : W) • y, by
    show (u : W) • ((↑u⁻¹ : W) • y) = y
    rw [← mul_smul, Units.mul_inv, one_smul]⟩

/-- **The tuning monoid has no group of scalings.** If every window other than `1` has a proper
copy, the only unit of the monoid is `1`: there is no non-trivial invertible tuning. -/
theorem units_eq_one_of_proper_copies
    (h : ∀ w : W, w ≠ 1 → ¬ Function.Surjective fun x : X => w • x) (u : Wˣ) : u = 1 := by
  by_contra hu
  exact h u (fun h1 => hu (Units.ext h1)) (surjective_smul_of_isUnit u.isUnit)

/-- A symmetry `σ` of the space that carries the tuning of `w` to the tuning of `bar w` (complex
conjugation, for the parameter plane) carries the fixed points of `w` to those of `bar w`. -/
theorem smul_fixed_of_equivariant {σ : X → X} {bar : W → W}
    (hσ : ∀ w x, σ (w • x) = bar w • σ x) {w : W} {Z : X} (h : w • Z = Z) :
    bar w • σ Z = σ Z := by
  rw [← hσ, h]

end Tuning

/-! ### Why the shrinking is needed -/

section Counterexample

/-- The map `(x, y) ↦ (1 - x, 1 - y / 2)` of the unit square: an injective continuous self-map that
extends to an orientation-preserving homeomorphism of the plane (its Jacobian is `1/2`) and has
nested images. -/
def skewSquare : unitInterval × unitInterval → unitInterval × unitInterval := fun p =>
  (unitInterval.symm p.1, ⟨1 - (p.2 : ℝ) / 2, by
    obtain ⟨h0, h1⟩ := p.2.2
    constructor <;> linarith⟩)

theorem continuous_skewSquare : Continuous skewSquare :=
  Continuous.prodMk (unitInterval.continuous_symm.comp continuous_fst)
    (Continuous.subtype_mk
      (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2)) _)

theorem injective_skewSquare : Function.Injective skewSquare := by
  intro p q h
  have h1 : unitInterval.symm p.1 = unitInterval.symm q.1 := congrArg Prod.fst h
  have h2 : (1 : ℝ) - (p.2 : ℝ) / 2 = 1 - (q.2 : ℝ) / 2 := congrArg (fun r => (r.2 : ℝ)) h
  refine Prod.ext (by simpa using congrArg unitInterval.symm h1) (Subtype.ext ?_)
  linarith

theorem fst_iterate_skewSquare (n : ℕ) (p : unitInterval × unitInterval) :
    ((skewSquare^[n]) p).1 = (unitInterval.symm^[n]) p.1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact ih _

theorem symm_iterate_two_mul (k : ℕ) (x : unitInterval) : (unitInterval.symm^[2 * k]) x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    simp

/-- **Nested images, injectivity and orientation do not give convergence.** The orbit of the corner
`(0, 0)` under `skewSquare` has the first coordinates `0, 1, 0, 1, …` and does not converge, although
the images of the square are nested compact connected sets and the map has a fixed point. Their
kernel is the segment `[0, 1] × {2/3}`, not a point. So the shrinking of the diameters cannot be
dropped from `exists_unique_fixedPoint_of_shrinking`. -/
theorem not_tendsto_orbit_skewSquare :
    ¬ ∃ Z, Tendsto (fun n => (skewSquare^[n]) ((0 : unitInterval), (0 : unitInterval))) atTop (𝓝 Z) := by
  rintro ⟨Z, hZ⟩
  have hfst : Tendsto (fun n => ((skewSquare^[n]) ((0 : unitInterval), (0 : unitInterval))).1)
      atTop (𝓝 Z.1) := (continuous_fst.tendsto Z).comp hZ
  have hev : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
  have hod : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id
  have h0 : Tendsto (fun k : ℕ => ((skewSquare^[2 * k]) ((0 : unitInterval), (0 : unitInterval))).1)
      atTop (𝓝 Z.1) := hfst.comp hev
  have h1 : Tendsto (fun k : ℕ =>
      ((skewSquare^[2 * k + 1]) ((0 : unitInterval), (0 : unitInterval))).1) atTop (𝓝 Z.1) :=
    hfst.comp hod
  have e0 : ∀ k : ℕ, ((skewSquare^[2 * k]) ((0 : unitInterval), (0 : unitInterval))).1 = 0 :=
    fun k => by rw [fst_iterate_skewSquare, symm_iterate_two_mul]
  have e1 : ∀ k : ℕ, ((skewSquare^[2 * k + 1]) ((0 : unitInterval), (0 : unitInterval))).1 = 1 :=
    fun k => by
      rw [fst_iterate_skewSquare, Function.iterate_succ_apply', symm_iterate_two_mul]
      simp
  simp only [e0] at h0
  simp only [e1] at h1
  have a0 : Z.1 = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  have a1 : Z.1 = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  exact zero_ne_one (a0.symm.trans a1)

end Counterexample

/-! ### The traversal -/

section Traversal

/-- **There is no first copy.** If the positions of the windows along the traversal are dense, no
window is the first one that the traversal meets after a starting position `a`. -/
theorem not_exists_first_of_dense {W : Type*} (pos : W → ℝ) (hdense : Dense (range pos)) (a : ℝ) :
    ¬ ∃ w, a < pos w ∧ ∀ v, a < pos v → pos w ≤ pos v := by
  rintro ⟨w, hw, hmin⟩
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hdense.exists_between hw
  exact absurd (hmin v hv.1) (not_le.2 hv.2)

variable {W : Type*} (period : W → ℕ) (pos : W → ℝ)

/-- The key of a window in the order of encounter: first the period, then the position. -/
def encounterKey (w : W) : ℕ ×ₗ ℝ := toLex (period w, pos w)

/-- The index of a window in the order of encounter: the number of windows met before it. -/
def encounterIndex (w : W) : ℕ := {v | encounterKey period pos v < encounterKey period pos w}.ncard

variable {period pos}

theorem finite_encounter_lt (hfin : ∀ p, {w | period w = p}.Finite) (w : W) :
    {v | encounterKey period pos v < encounterKey period pos w}.Finite := by
  refine ((Set.finite_Iic (period w)).biUnion fun p _ => hfin p).subset ?_
  intro v hv
  have hv' : toLex (period v, pos v) < toLex (period w, pos w) := hv
  rw [Prod.Lex.toLex_lt_toLex] at hv'
  rcases hv' with h | ⟨h, -⟩
  · exact mem_iUnion₂.2 ⟨period v, h.le, rfl⟩
  · exact mem_iUnion₂.2 ⟨period v, h.le, rfl⟩

theorem encounterIndex_lt (hfin : ∀ p, {w | period w = p}.Finite) {v w : W}
    (h : encounterKey period pos v < encounterKey period pos w) :
    encounterIndex period pos v < encounterIndex period pos w := by
  refine Set.ncard_lt_ncard ?_ (finite_encounter_lt hfin w)
  refine ⟨fun u hu => lt_trans hu h, fun hsub => ?_⟩
  exact lt_irrefl (encounterKey period pos v) (hsub h)

/-- **The encounter order enumerates the windows by natural numbers.** If there are finitely many
windows of each period and the positions are distinct, the index of a window in the order
(period, position) is an injective map to `ℕ` that follows the order. -/
theorem encounterIndex_injective (hfin : ∀ p, {w | period w = p}.Finite)
    (hpos : Function.Injective pos) : Function.Injective (encounterIndex period pos) := by
  intro v w h
  rcases lt_trichotomy (encounterKey period pos v) (encounterKey period pos w) with hlt | heq | hgt
  · exact absurd h (encounterIndex_lt hfin hlt).ne
  · have := congrArg (fun k => (ofLex k).2) heq
    exact hpos this
  · exact absurd h (encounterIndex_lt hfin hgt).ne'

end Traversal

/-! ### From copies to the nests of the programme -/

namespace ConnectedNest

variable {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c)

theorem closure_piece_antitone : Antitone fun n => closure (D.piece n) :=
  antitone_nat_of_succ_le D.closure_nested

/-- A connected nest shrinks to its center exactly when the diameters of the closures of its pieces
tend to `0`. -/
theorem tendsto_diam_closure_piece_iff :
    Tendsto (fun n => diam (closure (D.piece n))) atTop (𝓝 0) ↔ D.kernel = {c} := by
  rw [Nest.tendsto_diam_zero_iff D.compact_closure D.closure_piece_antitone]
  exact ⟨fun h => h.eq_singleton_of_mem D.mem_kernel, fun h => by
    show D.kernel.Subsingleton
    rw [h]
    exact subsingleton_singleton⟩

/-- **The area route to local connectivity.** If the closures of the pieces of a connected nest are
uniformly fat and its kernel has measure zero, `S` is locally connected at the center. -/
theorem locallyConnectedAt_of_fat_null_kernel (hc : c ∈ S) {κ : ℝ} (hκ : 0 < κ)
    (hfat : ∀ n, ENNReal.ofReal (κ * diam (closure (D.piece n)) ^ 2) ≤
      volume (closure (D.piece n)))
    (hnull : volume D.kernel = 0) : LocallyConnectedAtSet S ⟨c, hc⟩ :=
  D.locallyConnectedAt_of_singleton hc
    ((D.tendsto_diam_closure_piece_iff).1
      (tendsto_diam_zero_of_volume_kernel_zero D.compact_closure D.closure_piece_antitone hκ
        hfat hnull))

end ConnectedNest

end

end MLC.Research

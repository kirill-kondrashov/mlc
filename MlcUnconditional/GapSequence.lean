import MlcUnconditional.RayTransfer
import Mlc.Research.IndifferentCycle
import Mlc.Research.CornerPieces
import Mlc.Research.RealFinitelyRenormalizable

/-!
# A sequence of large copies with gaps in the periods, and its limit set

`GapSeq D δ`: copies `C i` by rays of the periods `q i → ∞` at `c i ∈ M`, with `diam ≥ δ`, no puzzle period of `c i` in `(D, q i)`, and countable intersections of any two copies. If the theorem of `GapCopies.lean` fails, there is one (`exists_gapSeq`).
`GapSeq.limit`: the set where the copies accumulate along an ultrafilter. It is closed and connected, with diameter `≥ δ`, and it does not contain

* a point of the interior of `M` (`not_mem_interior`);
* a parameter with an irrationally indifferent cycle (`false_of_irrational`);
* a regular ray-separable parameter (`not_mem_of_raySeparable`).

**`GapSeq.exists_regular`**: so it contains a regular parameter that is not ray-separable.

This is step 4 of `docs/plans/gap_copies.md`. Nothing of the external project is imported.
-/

open Set Filter Topology Metric Complex
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

/-! ## Limit sets -/

/-- The set where the sets `K i` accumulate along an ultrafilter. -/
def ultraLimit (𝒰 : Ultrafilter ℕ) (K : ℕ → Set ℂ) : Set ℂ := {x | ∀ V ∈ 𝓝 x, ∀ᶠ i in (𝒰 : Filter ℕ), (K i ∩ V).Nonempty}

section ultra
variable {𝒰 : Ultrafilter ℕ} {K : ℕ → Set ℂ} {B : Set ℂ}

lemma isClosed_ultraLimit : IsClosed (ultraLimit 𝒰 K) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx V hV
  obtain ⟨V', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨y, hy, hyA⟩ := mem_closure_iff.1 hx V' h2 h3
  exact (hyA V' (h2.mem_nhds hy)).mono fun i hi => hi.mono (inter_subset_inter_right _ h1)

lemma ultraLimit_subset (hB : IsClosed B) (h : ∀ i, K i ⊆ B) : ultraLimit 𝒰 K ⊆ B := fun x hx => by
  by_contra hxB
  obtain ⟨i, y, hy, hyB⟩ := (hx _ (hB.isOpen_compl.mem_nhds hxB)).exists
  exact hyB (h i hy)

lemma eventually_subset_ultraLimit (hB : IsCompact B) (h : ∀ i, K i ⊆ B) {G : Set ℂ} (hG : IsOpen G) (hA : ultraLimit 𝒰 K ⊆ G) : ∀ᶠ i in (𝒰 : Filter ℕ), K i ⊆ G := by
  have key : ∀ᶠ i in (𝒰 : Filter ℕ), Disjoint (K i) (B \ G) := by
    refine (hB.diff hG).induction_on (p := fun s => ∀ᶠ i in (𝒰 : Filter ℕ), Disjoint (K i) s) (Eventually.of_forall fun _ => disjoint_empty _)
      (fun s t hst ht => ht.mono fun i hi => hi.mono_right hst) (fun s t hs ht => (hs.and ht).mono fun i hi => disjoint_union_right.2 hi) fun x hx => ?_
    have h1 : x ∉ ultraLimit 𝒰 K := fun h' => hx.2 (hA h')
    simp only [ultraLimit, mem_ofPred_eq, not_forall] at h1
    obtain ⟨V, hV, h2⟩ := h1
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, (Ultrafilter.eventually_not.2 h2).mono fun i hi => disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hi)⟩
  exact key.mono fun i hi x hx => by_contra fun hxG => disjoint_left.1 hi hx ⟨h i hx, hxG⟩

lemma ultraLimit_nonempty (hB : IsCompact B) (h : ∀ i, K i ⊆ B) (hne : ∀ i, (K i).Nonempty) : (ultraLimit 𝒰 K).Nonempty := by
  by_contra h0
  obtain ⟨i, hi⟩ := (eventually_subset_ultraLimit (𝒰 := 𝒰) hB h isOpen_empty (not_nonempty_iff_eq_empty.1 h0).subset).exists
  exact (hne i).ne_empty (subset_empty_iff.1 hi)

lemma isPreconnected_ultraLimit (hB : IsCompact B) (h : ∀ i, K i ⊆ B) (hc : ∀ i, IsPreconnected (K i)) : IsPreconnected (ultraLimit 𝒰 K) := by
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_ultraLimit).2 fun u v hu hv huv hd => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hxu⟩ := not_subset.1 hcon.1
  obtain ⟨y, hy, hyv⟩ := not_subset.1 hcon.2
  obtain ⟨G₁, G₂, o1, o2, s1, s2, hG⟩ := normal_separation hu hv hd
  obtain ⟨i, ⟨h1, h2⟩, h3⟩ := (((hy G₁ (o1.mem_nhds (s1 ((huv hy).resolve_right hyv)))).and (hx G₂ (o2.mem_nhds (s2 ((huv hx).resolve_left hxu))))).and
    (eventually_subset_ultraLimit hB h (o1.union o2) (huv.trans (union_subset_union s1 s2)))).exists
  obtain ⟨z, -, hz⟩ := hc i G₁ G₂ o1 o2 h3 h1 h2
  exact disjoint_left.1 hG hz.1 hz.2

lemma le_diam_ultraLimit (hB : IsCompact B) (h : ∀ i, K i ⊆ B) {δ : ℝ} (hδ : ∀ i, δ ≤ diam (K i)) : δ ≤ diam (ultraLimit 𝒰 K) := by
  by_contra hcon
  have hη : 0 < (δ - diam (ultraLimit 𝒰 K)) / 4 := by linarith
  obtain ⟨i, h2⟩ := (eventually_subset_ultraLimit (𝒰 := 𝒰) hB h isOpen_thickening (self_subset_thickening hη _)).exists
  have h0 : Bornology.IsBounded (ultraLimit 𝒰 K) := hB.isBounded.subset (ultraLimit_subset hB.isClosed h)
  have h3 := (diam_mono h2 h0.thickening).trans (diam_thickening_le _ hη.le)
  linarith [hδ i]

end ultra

/-- A set of the plane on which a continuous real function takes all values of an interval is not countable. -/
lemma not_countable_of_values {S : Set ℂ} {f : ℂ → ℝ} {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, ∃ x ∈ S, f x = t) : ¬ S.Countable := fun hS => by
  obtain ⟨t, h1, h2⟩ := ((hS.image f).dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  obtain ⟨x, hx, e⟩ := h t h2
  exact h1 ⟨x, hx, e⟩

lemma not_countable_of_isOpen {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) : ¬ V.Countable := fun h => by
  obtain ⟨x, h1, h2⟩ := (h.dense_compl ℝ).exists_mem_open hV hne
  exact h1 h2

/-- A connected set with two points is not countable. -/
lemma not_countable_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : ¬ S.Countable := by
  refine not_countable_of_values (f := fun z => dist z x) (dist_pos.2 hxy.symm) fun t ht => ?_
  obtain ⟨z, hz, e⟩ := hS.intermediate_value hx hy (f := fun z => dist z x) (by fun_prop) (show t ∈ Icc (dist x x) (dist y x) from ⟨by rw [dist_self]; exact ht.1.le, ht.2.le⟩)
  exact ⟨z, hz, e⟩

/-! ## The sequence -/

/-- **A sequence of large copies with gaps in the periods.** -/
structure GapSeq (D : ℕ) (δ : ℝ) where
  c : ℕ → ℂ
  q : ℕ → ℕ
  C : ∀ i, RayCopy (c i) (q i)
  mem : ∀ i, c i ∈ MandelbrotSet
  lt : ∀ i, D < q i
  mono : StrictMono q
  gap : ∀ i q', PuzzlePeriod (c i) q' → q' ≤ D ∨ q i ≤ q'
  big : ∀ i, δ ≤ diam (C i).carrier
  inter : ∀ i j, i < j → ((C i).carrier ∩ (C j).carrier).Countable

/-- **If large copies with gaps exist for arbitrarily large periods, there is such a sequence.** -/
theorem exists_gapSeq {D : ℕ} {δ : ℝ} (h : ∀ Q, ∃ c ∈ MandelbrotSet, ∃ q ≥ Q, ∃ C : RayCopy c q, (∀ q', PuzzlePeriod c q' → q' ≤ D ∨ q ≤ q') ∧ δ ≤ diam C.carrier) : Nonempty (GapSeq D δ) := by
  let Big := {b : Σ (c : ℂ) (q : ℕ), RayCopy c q // b.1 ∈ MandelbrotSet ∧ D < b.2.1 ∧ (∀ q', PuzzlePeriod b.1 q' → q' ≤ D ∨ b.2.1 ≤ q') ∧ δ ≤ diam b.2.2.carrier}
  have h1 : ∀ Q, ∃ b : Big, Q ≤ b.1.2.1 := fun Q => by
    obtain ⟨c, hc, q, hq, C, h1, h2⟩ := h (max Q (D + 1))
    exact ⟨⟨⟨c, q, C⟩, hc, (le_max_right Q (D + 1)).trans hq, h1, h2⟩, (le_max_left Q (D + 1)).trans hq⟩
  choose pick hpick using h1
  have h2 : ∀ b : Big, ∃ P, ∀ (c₂ : ℂ) (q₂ : ℕ) (C₂ : RayCopy c₂ q₂), c₂ ∈ MandelbrotSet → P < q₂ → ¬ PuzzlePeriod c₂ b.1.2.1 → (b.1.2.2.carrier ∩ C₂.carrier).Countable := fun b =>
    b.1.2.2.countable_inter (by have := b.2.2.1; omega)
  choose P hP using h2
  let s : ℕ → Big × ℕ := fun n => Nat.rec (pick 0, 0) (fun _ x => (pick (max x.2 (max (P x.1) x.1.1.2.1) + 1), max x.2 (max (P x.1) x.1.1.2.1) + 1)) n
  have hs : ∀ n, s (n + 1) = (pick (max (s n).2 (max (P (s n).1) (s n).1.1.2.1) + 1), max (s n).2 (max (P (s n).1) (s n).1.1.2.1) + 1) := fun _ => rfl
  have hle : ∀ n, (s n).2 ≤ (s n).1.1.2.1 := fun n => by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => rw [hs]; exact hpick _
  have hmono : Monotone fun n => (s n).2 := monotone_nat_of_le_succ fun n => by show (s n).2 ≤ (s (n + 1)).2; rw [hs]; exact (le_max_left _ _).trans (Nat.le_succ _)
  have hlt : ∀ i j, i < j → max (P (s i).1) (s i).1.1.2.1 < (s j).1.1.2.1 := fun i j hij => by
    have h3 : (s (i + 1)).2 ≤ (s j).2 := hmono hij
    have h4 : max (P (s i).1) (s i).1.1.2.1 < (s (i + 1)).2 := by rw [hs]; exact Nat.lt_succ_of_le (le_max_right _ _)
    exact (h4.trans_le h3).trans_le (hle j)
  refine ⟨⟨fun i => (s i).1.1.1, fun i => (s i).1.1.2.1, fun i => (s i).1.1.2.2, fun i => (s i).1.2.1, fun i => (s i).1.2.2.1, fun i j hij => (le_max_right _ _).trans_lt (hlt i j hij),
    fun i => (s i).1.2.2.2.1, fun i => (s i).1.2.2.2.2, fun i j hij => hP _ _ _ _ (s j).1.2.1 ((le_max_left _ _).trans_lt (hlt i j hij)) fun hp => ?_⟩⟩
  have h5 := (le_max_right _ _).trans_lt (hlt i j hij)
  have h6 := (s i).1.2.2.1
  rcases (s j).1.2.2.2.1 _ hp with h7 | h7 <;> omega

/-- A component of the interior of `M` that meets a copy is in the copy. -/
lemma RayCopy.component_subset {c : ℂ} {q : ℕ} (C : RayCopy c q) {V : Set ℂ} (hV : IsPreconnected V) (hVM : V ⊆ interior MandelbrotSet) (h : (C.carrier ∩ V).Nonempty) : V ⊆ C.carrier := by
  by_contra hcon
  obtain ⟨y, hy, hyK⟩ := not_subset.1 hcon
  obtain ⟨x, hxK, hxV⟩ := h
  obtain ⟨z, hzV, hz⟩ : (V ∩ frontier C.carrier).Nonempty := hV.inter_frontier_nonempty ⟨x, hxV, hxK⟩ ⟨y, hy, hyK⟩
  exact (C.frontier_subset hz).2 (hVM hzV)

namespace GapSeq

variable {D : ℕ} {δ : ℝ} (S : GapSeq D δ)

/-- The copies. -/
abbrev K (i : ℕ) : Set ℂ := (S.C i).carrier

lemma one_le (i : ℕ) : 1 ≤ S.q i := by have := S.lt i; omega

lemma K_subset (i : ℕ) : S.K i ⊆ MandelbrotSet := (S.C i).subset_mandelbrot

/-- **The limit set.** -/
def limit : Set ℂ := ultraLimit (hyperfilter ℕ) S.K

lemma isClosed_limit : IsClosed S.limit := isClosed_ultraLimit

lemma limit_subset : S.limit ⊆ MandelbrotSet := ultraLimit_subset isClosed_mandelbrot S.K_subset

lemma isPreconnected_limit : IsPreconnected S.limit := isPreconnected_ultraLimit isCompact_mandelbrot S.K_subset fun i => (S.C i).isPreconnected

lemma le_diam_limit : δ ≤ diam S.limit := le_diam_ultraLimit isCompact_mandelbrot S.K_subset S.big

lemma eventually_ge (n : ℕ) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), n ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop n)

lemma eventually_lt_q (n : ℕ) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), n < S.q i := (eventually_ge (n + 1)).mono fun i hi => hi.trans (S.mono.id_le i)

/-- **Pigeonhole.** If almost all copies have a point in a finite set for each value of an uncountable set of values, two copies have an uncountable intersection. -/
lemma false_of_common {T : Set ℝ} (hT : ¬ T.Countable) {g : ℂ → ℝ} {Φ : ℝ → Set ℂ} (hΦ : ∀ t ∈ T, (Φ t).Finite) {p : ℕ → Prop} (hp : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), p i)
    (h : ∀ i, p i → ∀ t ∈ T, ∃ x ∈ S.K i ∩ Φ t, g x = t) : False := by
  have hinf : {i | p i}.Infinite := fun hf => by
    have h1 : {i | p i}ᶜ ∈ hyperfilter ℕ := hf.compl_mem_hyperfilter
    obtain ⟨i, h2, h3⟩ := (hp.and h1).exists
    exact h3 h2
  -- for every value two copies have a common point with this value
  have h1 : ∀ t ∈ T, ∃ i j, i < j ∧ ∃ x ∈ S.K i ∩ S.K j, g x = t := fun t ht => by
    choose! x hx hxt using fun i (hi : p i) => h i hi t ht
    obtain ⟨i, hi, j, hj, hij, e⟩ := hinf.exists_ne_map_eq_of_mapsTo (f := x) (fun i hi => (hx i hi).2) (hΦ t ht)
    rcases lt_or_gt_of_ne hij with h2 | h2
    · exact ⟨i, j, h2, x i, ⟨(hx i hi).1, e ▸ (hx j hj).1⟩, hxt i hi⟩
    · exact ⟨j, i, h2, x j, ⟨(hx j hj).1, e ▸ (hx i hi).1⟩, hxt j hj⟩
  refine hT ((countable_iUnion fun i : ℕ => countable_iUnion fun j : ℕ => countable_iUnion fun hij : i < j => (S.inter i j hij).image g).mono fun t ht => ?_)
  obtain ⟨i, j, hij, x, hx, e⟩ := h1 t ht
  exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, x, hx, e⟩⟩⟩

/-- An interior point of `M` is not in almost all copies. -/
lemma false_of_interior {x : ℂ} (hx : x ∈ interior MandelbrotSet) (h : ∃ᶠ i in (hyperfilter ℕ : Filter ℕ), (S.K i ∩ connectedComponentIn (interior MandelbrotSet) x).Nonempty) : False := by
  set V := connectedComponentIn (interior MandelbrotSet) x with hV
  have hVo : IsOpen V := isOpen_interior.connectedComponentIn
  obtain ⟨i, hi⟩ := h.exists
  obtain ⟨j, hj, hij⟩ := (h.and_eventually (eventually_ge (i + 1))).exists
  have h1 := (S.C i).component_subset isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hi
  have h2 := (S.C j).component_subset isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hj
  exact not_countable_of_isOpen hVo ⟨x, mem_connectedComponentIn hx⟩ ((S.inter i j hij).mono (subset_inter h1 h2))

/-- **No interior point.** -/
theorem not_mem_interior {a : ℂ} (ha : a ∈ S.limit) : a ∉ interior MandelbrotSet := fun h =>
  S.false_of_interior h (ha _ (isOpen_interior.connectedComponentIn.mem_nhds (mem_connectedComponentIn h))).frequently

/-- **No regular ray-separable parameter.** -/
theorem not_mem_of_raySeparable (hδ : 0 < δ) {a : ℂ} (ha : a ∈ S.limit) (hrep : ∀ q, 1 ≤ q → ∀ p, (fc a)^[q] p = p → 1 < ‖deriv ((fc a)^[q]) p‖) (h0 : Reg a 0) : ¬ RaySeparable a := by
  rintro ⟨k, σ, θ, A, p, ρ, hk, hp, hρ, hθ, hper, hl, htwo, hfin⟩
  have haM := S.limit_subset ha
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hA : ∀ i, (fc a)^[p] (A i) = A i := fun i => by rw [iterate_land_of_lands haM hθ hl, hper]
  have hrepA : ∀ i, 1 < ‖deriv ((fc a)^[p]) (A i)‖ := fun i => hrep p hp _ (hA i)
  have h₀ := exists_raySystem haM hθ hl hp hrepA
  have hG0 : green_function a 0 = 0 := (green_function_eq_zero_iff_mem_K a 0).2 (zero_mem_K haM)
  have hy : ∀ N, (0 : ℂ) ∈ (h₀.base hρ).domain N := fun N => by
    refine (h₀.base hρ).mem_domain_of_mem_K (zero_mem_K haM) fun hN => ?_
    have hN : (fc a)^[N] 0 ∈ sysGraph σ θ a := hN
    rw [h₀.graph_eq] at hN
    obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hN
    · exact h0.2 N p hp (by rw [e, hA]) (by rw [e]; exact hrepA i)
    · have h1 := PuzzleBase.green_iterate (c := a) N 0
      rw [e, h₀.green i hs, hG0, mul_zero] at h1
      exact (Real.log_pos hs).ne' h1
  have haA : ∀ i, A i ≠ a := fun i e => by
    have h1 : (fc a)^[1] 0 ∉ sysGraph σ θ a := (hy 1).2
    refine h1 ?_
    rw [h₀.graph_eq]
    exact ⟨i, Or.inl ((fc_zero_eq a).trans e.symm)⟩
  obtain ⟨W, Y, hWo, haW, hYf, hcl, hYM, -, hWr, hsys, hconv⟩ := exists_convex_domain haM hθ hp hper hl hrepA haA htwo
  have F := raySystemInner hWo hsys (h₀.saturated_of_periodic hp hper)
  have hcn := F.mem_famDom_of_zero hρ haW hy
  -- the parameter pieces shrink to `a`
  have hI : ⋂ n, closure (famParaPiece (sysGraph σ θ) ρ W n a) = {a} := by
    obtain ⟨m, hm, hgood⟩ := F.exists_depth_inner (l := 0) haW h₀ haM hθ hp hper hl hρ hy hfin
    obtain ⟨N, hN⟩ := F.exists_divergent_sum hρ haW hy hfin hgood
    refine F.iInter_closure_eq hcl hYf (fun h => (hYM a h).2 haW) hρ haM haW hcn hm N (D := fun k => 2 ^ critCount (F.base haW hρ) N k a) (fun k => Nat.one_le_two_pow)
      (fun k w => F.encard_famParaPiece_le_critCount hWr hρ haM haW hcn N k w) ?_
    classical
    refine top_unique (hN ▸ tsum_le_tsum fun k => ?_)
    by_cases h1 : closure ((F.base haW hρ).piece m ((fc a)^[N + k + 1] 0)) ∩ (F.base haW hρ).Γ = ∅
    · have h3 : ¬ FamTouch (sysGraph σ θ) ρ m a (critF (N + k) a) := by
        rintro ⟨g, hg1, hg2, -⟩
        have e : (fc a)^[N + k + 1] 0 = critF (N + k) a := by unfold critF; rw [Function.iterate_succ_apply, fc_zero_eq]
        rw [e] at h1
        exact (eq_empty_iff_forall_notMem.1 h1 g) ⟨hg1, hg2⟩
      simp only [h1, h3, ite_true, not_false_eq_true]
      push_cast; exact le_rfl
    · simp only [h1, ite_false]; exact zero_le
  obtain ⟨N, hN⟩ : ∃ n, closure (famParaPiece (sysGraph σ θ) ρ W n a) ⊆ ball a (δ / 4) := by
    refine exists_subset_nhds_of_isCompact (V := fun n => closure (famParaPiece (sysGraph σ θ) ρ W n a))
      (Antitone.directed_ge fun m n hmn => closure_mono (F.famParaPiece_anti hρ hmn)) (F.isCompact_closure_famParaPiece hρ) (isOpen_ball.mem_nhdsSet.2 ?_)
    rw [hI]; exact singleton_subset_iff.2 (mem_ball_self (by linarith))
  have hPo : IsOpen (famParaPiece (sysGraph σ θ) ρ W N a) := F.isOpen_famParaPiece N
  -- a copy that comes near `a` is in one of them
  obtain ⟨i, ⟨x, hxK, hxP⟩, hi⟩ := ((ha _ (hPo.mem_nhds (mem_connectedComponentIn ⟨haW, hcn N⟩))).and (S.eventually_lt_q p)).exists
  obtain ⟨n₀, hn₀⟩ := (S.C i).subset_famParaPiece (S.mem i) (S.one_le i) hp hi hθ hper hρ N
  obtain ⟨y, hyP, hyC⟩ := mem_closure_iff.1 (mem_iInter.1 hxK n₀) _ hPo hxP
  have h1 := hn₀ n₀ le_rfl W F.toGraphFamily (fun z hz => by obtain ⟨E', A', h1, -⟩ := hsys z hz; exact ⟨E', A', h1⟩) hconv ⟨y, hyC, (connectedComponentIn_subset _ _ hyP).1⟩ y hyC
  have h2 : famParaPiece (sysGraph σ θ) ρ W N y = famParaPiece (sysGraph σ θ) ρ W N a := (connectedComponentIn_eq hyP).symm
  rw [h2] at h1
  have h3 : S.K i ⊆ ball a (δ / 4) := (iInter_subset _ n₀).trans ((closure_mono h1).trans hN)
  have h4 := (diam_mono h3 isBounded_ball).trans (diam_ball (by linarith))
  linarith [S.big i]

/-! ### Irrationally indifferent cycles -/

/-- The points of the unit circle at a given distance from one of them. -/
lemma finite_circle {v : ℂ} (hv : ‖v‖ = 1) (t : ℝ) : {w : ℂ | ‖w‖ = 1 ∧ dist w v = t}.Finite := by
  set x := 1 - t ^ 2 / 2 with hx
  refine (Set.toFinite {v * (x + √(1 - x ^ 2) * I), v * (x - √(1 - x ^ 2) * I)}).subset fun w ⟨h1, h2⟩ => ?_
  set u := w * (starRingEnd ℂ) v with hu
  have hvv : (starRingEnd ℂ) v * v = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; simp
  have hw : w = v * u := by rw [hu]; linear_combination -w * hvv
  have hun : ‖u‖ = 1 := by rw [hu, norm_mul, RCLike.norm_conj, h1, hv, one_mul]
  have h3 : u.re ^ 2 + u.im ^ 2 = 1 := by have := Complex.sq_norm u; rw [hun, Complex.normSq_apply] at this; nlinarith
  have h4 : u.re = x := by
    have e : dist w v = ‖u - 1‖ := by
      rw [dist_eq_norm]
      calc ‖w - v‖ = ‖(w - v) * (starRingEnd ℂ) v‖ := by rw [norm_mul, RCLike.norm_conj, hv, mul_one]
        _ = ‖u - 1‖ := by congr 1; rw [hu]; linear_combination -hvv
    have h5 := Complex.sq_norm (u - 1)
    rw [← e, h2, Complex.normSq_apply] at h5
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h5
    rw [hx]; nlinarith
  have h5 : u.im ^ 2 = 1 - x ^ 2 := by rw [← h4]; linarith
  have h6 : √(1 - x ^ 2) = |u.im| := by rw [← h5, Real.sqrt_sq_eq_abs]
  have hue : u = u.re + u.im * I := (Complex.re_add_im u).symm
  rcases abs_choice u.im with h7 | h7
  · left; rw [hw, h6, h7, ← h4, ← hue]
  · right; rw [mem_singleton_iff, hw, h6, h7, ← h4]; push_cast; rw [neg_mul, sub_neg_eq_add, ← hue]

lemma countable_roots : {w : ℂ | ∃ k : ℕ, 1 ≤ k ∧ w ^ k = 1}.Countable := by
  refine (countable_iUnion fun k : ℕ => (Polynomial.nthRootsFinset (k + 1) (1 : ℂ)).countable_toSet).mono fun w ⟨k, hk, h⟩ => mem_iUnion.2 ⟨k - 1, ?_⟩
  rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by omega), Nat.sub_add_cancel hk]; exact h

/-- The distance of the retraction `cycleMap` from a point `v`, as a function in the plane. -/
lemma exists_retraction {ζ : ℂ → ℂ} {n : ℕ} {B : Set ℂ} {v : ℂ} (hζ : ∀ c ∈ B, ContinuousAt ζ c) (hnear : ∀ c ∈ B, ∀ᶠ c' in 𝓝 c, (fc c')^[n] (ζ c') = ζ c' ∧ Function.minimalPeriod (fc c') (ζ c') = n) :
    ∃ τ : ℂ → ℝ, ContinuousOn τ (MandelbrotSet ∩ B) ∧ (∀ x ∈ MandelbrotSet, x ∈ B → 1 < ‖deriv ((fc x)^[n]) (ζ x)‖ → ∃ w ∈ {w : ℂ | ∃ k : ℕ, 1 ≤ k ∧ w ^ k = 1}, τ x = dist w v) ∧
      ∀ x ∈ MandelbrotSet, x ∈ B → ‖deriv ((fc x)^[n]) (ζ x)‖ ≤ 1 → τ x = dist (deriv ((fc x)^[n]) (ζ x)) v := by
  classical
  let τ : ℂ → ℝ := fun x => if h : x ∈ MandelbrotSet then dist (cycleMap ζ n ⟨x, h⟩) v else 0
  have hτ : ∀ x (h : x ∈ MandelbrotSet), τ x = dist (cycleMap ζ n ⟨x, h⟩) v := fun x h => dite_eq_left h
  refine ⟨τ, ?_, fun x hxM hx h => ?_, fun x hxM hx h => ?_⟩
  · intro x hx
    have h3 : ContinuousAt (cycleMap ζ n) (⟨x, hx.1⟩ : MandelbrotSet) := continuousAt_cycleMap (hζ x hx.2) (hnear x hx.2)
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    obtain ⟨d, hd, h4⟩ := Metric.continuousAt_iff.1 h3 ε hε
    refine ⟨d, hd, fun {y} hy hyx => ?_⟩
    rw [hτ y hy.1, hτ x hx.1]
    exact (dist_dist_dist_le_left _ _ v).trans_lt (h4 (x := ⟨y, hy.1⟩) hyx)
  · have h2 := (hnear x hx).self_of_nhds
    exact ⟨_, (cycleRoot_cycleMap (c := ⟨x, hxM⟩) h h2.1 h2.2).pow_eq_one hxM h2.1 h, hτ x hxM⟩
  · rw [hτ x hxM, cycleMap_of_le (c := ⟨x, hxM⟩) h]

/-- **No irrationally indifferent cycle**, for the exact period. -/
theorem false_of_minimalPeriod (hδ : 0 < δ) {a z : ℂ} {n : ℕ} (ha : a ∈ S.limit) (hn : 1 ≤ n) (hz : (fc a)^[n] z = z) (hmin : Function.minimalPeriod (fc a) z = n)
    (h1 : ‖deriv ((fc a)^[n]) z‖ = 1) (hroot : ∀ k : ℕ, 1 ≤ k → deriv ((fc a)^[n]) z ^ k ≠ 1) : False := by
  have haM := S.limit_subset ha
  obtain ⟨ζ, rfl, hζa, hζf⟩ := exists_cycle_continuation hz (by simpa using hroot 1 le_rfl)
  set lam : ℂ → ℂ := fun c => deriv ((fc c)^[n]) (ζ c) with hlam
  have h1 : ‖lam a‖ = 1 := h1
  have hper := eventually_minimalPeriod hn hζa.continuousAt hmin hζf
  have hfin : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → {c : ℂ | ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = w}.Finite := fun w hw0 hw =>
    finite_multiplier hn hw0 (hw.trans_lt (one_lt_pow₀ (by norm_num) (by omega))).ne
  have hiso : ∀ᶠ c in 𝓝 a, (fc c)^[n] (ζ c) = ζ c → lam c = lam a → c = a := by
    have hf := (hfin (lam a) (norm_pos_iff.1 (by rw [h1]; exact one_pos)) h1.le).subset (sdiff_subset (t := {a}))
    filter_upwards [hf.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with c h2 h3 h4
    by_contra h5; exact h2 ⟨⟨ζ c, h3, h4⟩, h5⟩
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 (hζa.eventually_analyticAt.and (hper.and hiso))
  have hopen : ∀ s ⊆ ball a r, IsOpen s → IsOpen (lam '' s) := fun s hs hso =>
    isOpen_image_multiplier hn hr (fun c hc => (H c hc).1) (fun c hc => (H c hc).2.1.1) h1 hs hso
  have hlamc : ContinuousOn lam (ball a r) := fun c hc => (analyticAt_multiplier n (H c hc).1).continuousAt.continuousWithinAt
  have hnear : ∀ c ∈ ball a r, ∀ᶠ c' in 𝓝 c, (fc c')^[n] (ζ c') = ζ c' ∧ Function.minimalPeriod (fc c') (ζ c') = n := fun c hc => by
    filter_upwards [isOpen_ball.mem_nhds hc] with c' hc' using (H c' hc').2.1
  -- a circle on which `lam` is away from `lam a`
  set R := r / 2 with hR
  have hR0 : 0 < R := by positivity
  have hRr : closedBall a R ⊆ ball a r := closedBall_subset_ball (by linarith)
  obtain ⟨ε, hε, hεR⟩ : ∃ ε > 0, ∀ x ∈ sphere a R, ε ≤ dist (lam x) (lam a) := by
    obtain ⟨x₀, hx₀, hmin₀⟩ := (isCompact_sphere a R).exists_isMinOn (NormedSpace.sphere_nonempty.2 hR0.le) (f := fun x => dist (lam x) (lam a))
      (Continuous.comp_continuousOn (g := fun y => dist y (lam a)) (by fun_prop) (hlamc.mono (sphere_subset_closedBall.trans hRr)))
    refine ⟨_, dist_pos.2 fun e => ?_, fun x hx => hmin₀ hx⟩
    have h2 := H x₀ (hRr (sphere_subset_closedBall hx₀))
    rw [h2.2.2 h2.2.1.1 e, mem_sphere, dist_self] at hx₀
    exact hR0.ne hx₀
  -- a parameter with `|lam| < 1` near `a` is in one component of the interior with one of finitely many points
  set Ω : Set ℂ := ball (lam a) ε ∩ ball 0 1 with hΩ
  have hΩo : IsOpen Ω := isOpen_ball.inter isOpen_ball
  have hΩc : IsPreconnected Ω := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  set η := min (ε / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  set w₀ : ℂ := ((1 - η : ℝ) : ℂ) * lam a with hw₀
  have hw₀n : ‖w₀‖ = 1 - η := by rw [hw₀, norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hw₀Ω : w₀ ∈ Ω := by
    refine ⟨?_, by rw [mem_ball_zero_iff, hw₀n]; linarith⟩
    have e : w₀ - lam a = -((η : ℝ) : ℂ) * lam a := by rw [hw₀]; push_cast; ring
    rw [mem_ball, dist_eq_norm, e, norm_mul, norm_neg, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg hη0.le]
    linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  have hin : ∀ x ∈ ball a R, lam x ∈ Ω → ∃ y ∈ connectedComponentIn (interior MandelbrotSet) x, y ∈ interior MandelbrotSet ∧ (fc y)^[n] (ζ y) = ζ y ∧ lam y = w₀ := fun x hx hxΩ => by
    set O : Set ℂ := ball a R ∩ lam ⁻¹' Ω with hO
    have hbr : ball a R ⊆ ball a r := ball_subset_closedBall.trans hRr
    have hOo : IsOpen O := (hlamc.mono hbr).isOpen_inter_preimage isOpen_ball hΩo
    set U := connectedComponentIn O x with hU
    have hxU : x ∈ U := mem_connectedComponentIn ⟨hx, hxΩ⟩
    have hUO : U ⊆ O := connectedComponentIn_subset _ _
    have hUo : IsOpen U := hOo.connectedComponentIn
    have hsurj : Ω ⊆ lam '' U := by
      refine hΩc.subset_of_closure_inter_subset (hopen U ((hUO.trans inter_subset_left).trans hbr) hUo) ⟨lam x, hxΩ, x, hxU, rfl⟩ ?_
      rintro w ⟨hw, hwΩ⟩
      have hUc : closure U ⊆ closedBall a R := closure_minimal ((hUO.trans inter_subset_left).trans ball_subset_closedBall) isClosed_closedBall
      have hcomp : IsCompact (closure U) := (isCompact_closedBall a R).of_isClosed_subset isClosed_closure hUc
      have h2 : closure (lam '' U) ⊆ lam '' closure U := closure_minimal (image_mono subset_closure) (hcomp.image_of_continuousOn (hlamc.mono (hUc.trans hRr))).isClosed
      obtain ⟨y, hy, rfl⟩ := h2 hw
      have hyR : y ∈ ball a R := lt_of_le_of_ne (hUc hy) fun e => absurd (mem_ball.1 hwΩ.1) (not_lt.2 (hεR y e))
      refine ⟨y, by_contra fun hyU => ?_, rfl⟩
      exact frontier_component_disjoint hOo (x := y) (y := x) (by rw [hUo.frontier_eq]; exact ⟨hy, hyU⟩) ⟨hyR, hwΩ⟩
    have hUi : U ⊆ interior MandelbrotSet := fun y hy => by
      have h2 := hUO hy
      exact mem_interior_of_attracting hn (H y (hbr h2.1)).2.1.1 (mem_ball_zero_iff.1 h2.2.2)
    obtain ⟨y, hy, e⟩ := hsurj hw₀Ω
    exact ⟨y, isPreconnected_connectedComponentIn.subset_connectedComponentIn hxU hUi hy, hUi hy, (H y (hbr (hUO hy).1)).2.1.1, e⟩
  -- a disc in which `lam` is near `lam a`
  obtain ⟨s₀, hs₀, hs₀R, hs₀Ω⟩ : ∃ s₀ > 0, s₀ ≤ R ∧ ∀ x ∈ ball a s₀, lam x ∈ ball (lam a) ε := by
    obtain ⟨s, hs, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((analyticAt_multiplier n hζa).continuousAt.eventually (ball_mem_nhds (lam a) hε))
    exact ⟨min s R, lt_min hs hR0, min_le_right _ _, fun x hx => h2 x (ball_subset_ball (min_le_left _ _) hx)⟩
  -- so almost all copies have `|lam| ≥ 1` near `a`
  have hge : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ x ∈ S.K i, x ∈ ball a s₀ → 1 ≤ ‖lam x‖ := by
    by_contra hcon
    have hfr : ∃ᶠ i in (hyperfilter ℕ : Filter ℕ), ∃ x ∈ S.K i, x ∈ ball a s₀ ∧ ‖lam x‖ < 1 := by
      refine (not_eventually.1 hcon).mono fun i hi => ?_
      push Not at hi; exact hi
    have hΦ := hfin w₀ (norm_pos_iff.1 (by rw [hw₀n]; linarith)) (by rw [hw₀n]; linarith)
    have hfr' : ∃ᶠ i in (hyperfilter ℕ : Filter ℕ), ∃ y ∈ {c : ℂ | ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = w₀}, y ∈ interior MandelbrotSet ∧ y ∈ S.K i := hfr.mono fun i ⟨x, hxK, hxb, hx1⟩ => by
      obtain ⟨y, hy, hyi, hyf, hye⟩ := hin x (ball_subset_ball hs₀R hxb) ⟨hs₀Ω x hxb, mem_ball_zero_iff.2 hx1⟩
      have hxi : x ∈ interior MandelbrotSet := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
      exact ⟨y, ⟨ζ y, hyf, hye⟩, hyi, (S.C i).component_subset isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) ⟨x, hxK, mem_connectedComponentIn hxi⟩ hy⟩
    obtain ⟨y, -, hy⟩ : ∃ y ∈ {c : ℂ | ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = w₀}, ∃ᶠ i in (hyperfilter ℕ : Filter ℕ), y ∈ interior MandelbrotSet ∧ y ∈ S.K i := by
      by_contra hno
      push Not at hno
      exact hfr' (((hΦ.eventually_all).2 fun y hy => hno y hy).mono fun i hi ⟨y, hy, h2⟩ => hi y hy h2.1 h2.2)
    obtain ⟨i, hyi, -⟩ := hy.exists
    exact S.false_of_interior hyi (hy.mono fun i hi => ⟨y, hi.2, mem_connectedComponentIn hyi⟩)
  -- the distance of the retraction from `lam a`
  obtain ⟨τ, hτc, hτ1, hτ2⟩ := exists_retraction (v := lam a) (ζ := ζ) (n := n) (B := ball a r) (fun c hc => (H c hc).1.continuousAt) hnear
  have hτ0 : ∀ x ∈ MandelbrotSet, x ∈ ball a r → τ x = 0 → x = a := fun x hxM hx e => by
    have h2 := (H x hx).2
    rcases lt_or_ge 1 ‖lam x‖ with h | h
    · obtain ⟨w, ⟨m, hm, h3⟩, h4⟩ := hτ1 x hxM hx h
      rw [e, eq_comm, dist_eq_zero] at h4
      rw [h4] at h3; exact absurd h3 (hroot m hm)
    · rw [hτ2 x hxM hx h, dist_eq_zero] at e
      exact h2.2 h2.1.1 e
  set s := min (s₀ / 2) (δ / 4) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hss : closedBall a s ⊆ ball a s₀ := closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  have hsr : closedBall a s ⊆ ball a r := hss.trans (ball_subset_ball (hs₀R.trans (by linarith)))
  obtain ⟨e, he, hes⟩ : ∃ e > 0, ∀ x ∈ MandelbrotSet ∩ sphere a s, e ≤ τ x := by
    rcases (MandelbrotSet ∩ sphere a s).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx => by rw [h0] at hx; exact hx.elim⟩
    obtain ⟨x₀, hx₀, hmin₀⟩ := (isCompact_mandelbrot.inter_right isClosed_sphere).exists_isMinOn h0 (f := τ) (hτc.mono (inter_subset_inter_right _ (sphere_subset_closedBall.trans hsr)))
    have hnn : 0 ≤ τ x₀ := by
      have hb := hsr (sphere_subset_closedBall hx₀.2)
      rcases lt_or_ge 1 ‖lam x₀‖ with h | h
      · obtain ⟨w, -, h4⟩ := hτ1 x₀ hx₀.1 hb h
        rw [h4]; exact dist_nonneg
      · rw [hτ2 x₀ hx₀.1 hb h]; exact dist_nonneg
    refine ⟨τ x₀, lt_of_le_of_ne hnn fun h => ?_, fun x hx => hmin₀ hx⟩
    have h2 := hx₀.2
    rw [hτ0 x₀ hx₀.1 (hsr (sphere_subset_closedBall hx₀.2)) h.symm, mem_sphere, dist_self] at h2
    exact hs0.ne h2
  -- almost all copies have a point with a small value
  have hsmall : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∃ x ∈ S.K i, x ∈ ball a s ∧ τ x < e / 2 := by
    have h2 : Tendsto τ (𝓝[MandelbrotSet ∩ ball a r] a) (𝓝 (τ a)) := hτc a ⟨haM, mem_ball_self hr⟩
    have h3 : τ a = 0 := by rw [hτ2 a haM (mem_ball_self hr) h1.le]; exact dist_self _
    rw [h3] at h2
    obtain ⟨V, hV, h4⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h2.eventually (gt_mem_nhds (half_pos he)))
    filter_upwards [ha _ (inter_mem hV (ball_mem_nhds a hs0))] with i ⟨x, hxK, hxV, hxs⟩
    exact ⟨x, hxK, hxs, h4 ⟨hxV, S.K_subset i hxK, hsr (ball_subset_closedBall hxs)⟩⟩
  -- the values that are not values of roots of unity
  set T : Set ℝ := Ioo (e / 2) e \ (fun w => dist w (lam a)) '' {w : ℂ | ∃ k : ℕ, 1 ≤ k ∧ w ^ k = 1} with hT
  have hTc : ¬ T.Countable := fun h => by
    obtain ⟨t, h2, h3⟩ := ((h.union (countable_roots.image fun w => dist w (lam a))).dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (half_lt_self he))
    exact h2 (by by_cases h4 : t ∈ (fun w => dist w (lam a)) '' {w : ℂ | ∃ k : ℕ, 1 ≤ k ∧ w ^ k = 1}
                 · exact .inr h4
                 · exact .inl ⟨h3, h4⟩)
  refine S.false_of_common hTc (g := τ) (Φ := fun t => ⋃ w ∈ {w : ℂ | ‖w‖ = 1 ∧ dist w (lam a) = t}, {c : ℂ | ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = w})
    (fun t _ => (finite_circle h1 t).biUnion fun w hw => hfin w (norm_pos_iff.1 (by rw [hw.1]; exact one_pos)) hw.1.le) (hge.and hsmall) ?_
  rintro i ⟨hi, x₁, hx₁K, hx₁s, hx₁τ⟩ t ⟨ht, htr⟩
  have hcl : closure (ball a s) = closedBall a s := closure_ball a hs0.ne'
  set L := connectedComponentIn (S.K i ∩ closure (ball a s)) x₁ with hL
  have hx₁L : x₁ ∈ S.K i ∩ closure (ball a s) := ⟨hx₁K, subset_closure hx₁s⟩
  have hLs : L ⊆ S.K i ∩ closure (ball a s) := connectedComponentIn_subset _ _
  -- the part of the copy near `x₁` reaches the circle
  obtain ⟨x₂, hx₂L, hx₂s⟩ : ∃ x₂ ∈ L, x₂ ∈ sphere a s := by
    by_contra hno
    push Not at hno
    have h2 := subset_of_component_disjoint_frontier (S.C i).isCompact (S.C i).isPreconnected isOpen_ball hx₁L (disjoint_left.2 fun y hy hyf => hno y hy (by rwa [frontier_ball a hs0.ne'] at hyf))
    have h3 := (diam_mono h2 isBounded_ball).trans (diam_ball hs0.le)
    have := S.big i; have := min_le_right (s₀ / 2) (δ / 4); linarith
  have hLM : L ⊆ MandelbrotSet ∩ ball a r := fun y hy => ⟨S.K_subset i (hLs hy).1, hsr (hcl ▸ (hLs hy).2)⟩
  obtain ⟨x, hxL, hxt⟩ := isPreconnected_connectedComponentIn.intermediate_value (mem_connectedComponentIn hx₁L) hx₂L (hτc.mono hLM)
    (show t ∈ Icc (τ x₁) (τ x₂) from ⟨by linarith [ht.1], by linarith [ht.2, hes x₂ ⟨(hLM hx₂L).1, hx₂s⟩]⟩)
  have hxM := (hLM hxL).1
  have h2 := (H x (hLM hxL).2).2
  have h3 := hi x (hLs hxL).1 (hss (hcl ▸ (hLs hxL).2))
  have h4 : ‖lam x‖ = 1 := by
    refine le_antisymm (not_lt.1 fun h => htr ?_) h3
    obtain ⟨w, hw, h5⟩ := hτ1 x hxM (hLM hxL).2 h
    exact ⟨w, hw, by rw [← hxt, h5]⟩
  refine ⟨x, ⟨(hLs hxL).1, mem_biUnion (show lam x ∈ {w : ℂ | ‖w‖ = 1 ∧ dist w (lam a) = t} from ⟨h4, ?_⟩) ⟨ζ x, h2.1.1, rfl⟩⟩, hxt⟩
  rw [← hxt, hτ2 x hxM (hLM hxL).2 h4.le]

/-- **No irrationally indifferent cycle.** -/
theorem false_of_irrational (hδ : 0 < δ) {a z : ℂ} {n : ℕ} (ha : a ∈ S.limit) (hn : 1 ≤ n) (hz : (fc a)^[n] z = z)
    (h1 : ‖deriv ((fc a)^[n]) z‖ = 1) (hroot : ∀ k : ℕ, 1 ≤ k → deriv ((fc a)^[n]) z ^ k ≠ 1) : False := by
  have hp : Function.IsPeriodicPt (fc a) n z := hz
  obtain ⟨k, hk⟩ := hp.minimalPeriod_dvd
  set d := Function.minimalPeriod (fc a) z with hd
  have hdz : (fc a)^[d] z = z := Function.iterate_minimalPeriod
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
  have e : deriv ((fc a)^[n]) z = deriv ((fc a)^[d]) z ^ k := by
    rw [hk, Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc a d _).hasDerivAt hdz k).deriv]
  refine S.false_of_minimalPeriod hδ ha (hp.minimalPeriod_pos (by omega)) hdz rfl ?_ fun i hi h => hroot i hi ?_
  · rw [e, norm_pow] at h1; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  · rw [e, ← pow_mul, mul_comm, pow_mul, h, one_pow]

/-- **The limit set contains a regular parameter that is not ray-separable.** -/
theorem exists_regular (hδ : 0 < δ) : ∃ a ∈ S.limit, a ∈ closure (MandelbrotSet : Set ℂ)ᶜ ∧ (∀ q, 1 ≤ q → ∀ p, (fc a)^[q] p = p → 1 < ‖deriv ((fc a)^[q]) p‖) ∧ Reg a 0 ∧ ¬ RaySeparable a := by
  -- the parabolic parameters and those with a finite critical orbit
  set E₁ : Set ℂ := ⋃ n : ℕ, ⋃ w ∈ {w : ℂ | ∃ k : ℕ, 1 ≤ k ∧ w ^ k = 1}, {c : ℂ | 1 ≤ n ∧ ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = w} with hE₁
  set E₂ : Set ℂ := ⋃ i : ℕ, ⋃ q : ℕ, tailP i (q + 1) with hE₂
  have h1 : E₁.Countable := countable_iUnion fun n => countable_roots.biUnion fun w ⟨k, hk, hw⟩ => by
    by_cases hn : 1 ≤ n
    · have hw1 : ‖w‖ = 1 := by
        have h2 : ‖w‖ ^ k = 1 := by rw [← norm_pow, hw, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h2
      exact (finite_multiplier hn (norm_pos_iff.1 (by rw [hw1]; exact one_pos)) (by rw [hw1]; exact (one_lt_pow₀ (by norm_num) (by omega)).ne)).countable.mono fun c (hc : 1 ≤ n ∧ ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = w) => hc.2
    · exact (countable_empty).mono fun c (hc : 1 ≤ n ∧ ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = w) => hn hc.1
  have h2 : E₂.Countable := countable_iUnion fun i => countable_iUnion fun q => (finite_tailP i (by omega)).countable
  have h3 : ¬ S.limit.Countable := by
    have h4 : ¬ S.limit.Subsingleton := fun h => by have := S.le_diam_limit; rw [diam_subsingleton h] at this; linarith
    obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.1 h4
    exact not_countable_of_isPreconnected S.isPreconnected_limit hx hy hxy
  obtain ⟨a, ha, haE⟩ : ∃ a ∈ S.limit, a ∉ E₁ ∪ E₂ := by
    by_contra hcon
    push Not at hcon
    exact h3 ((h1.union h2).mono hcon)
  rw [mem_union, not_or] at haE
  have haM := S.limit_subset ha
  have hint := S.not_mem_interior ha
  have hrep : ∀ q, 1 ≤ q → ∀ p, (fc a)^[q] p = p → 1 < ‖deriv ((fc a)^[q]) p‖ := fun q hq p hp => by
    by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h4 | h4
    · exact hint (mem_interior_of_attracting hq hp h4)
    · refine S.false_of_irrational hδ ha hq hp h4 fun k hk hk1 => haE.1 ?_
      exact mem_iUnion.2 ⟨q, mem_biUnion (show deriv ((fc a)^[q]) p ∈ {w : ℂ | ∃ k : ℕ, 1 ≤ k ∧ w ^ k = 1} from ⟨k, hk, hk1⟩) ⟨hq, p, hp, rfl⟩⟩
  have h0 : Reg a 0 := by
    refine ⟨zero_mem_K haM, fun i q hq h4 _ => haE.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨q - 1, i, le_rfl, ?_⟩⟩)⟩
    rw [Nat.sub_add_cancel hq]
    have h5 := iterate_cycle h4 1
    have h6 : (fc a)^[1] ((fc a)^[i] 0) = (fc a)^[i] a := by
      rw [← Function.iterate_add_apply, add_comm 1 i, Function.iterate_add_apply, Function.iterate_one, fc_zero_eq]
    rw [h6, ← Function.iterate_add_apply, add_comm] at h5
    exact h5
  exact ⟨a, ha, by rw [closure_compl]; exact hint, hrep, h0, S.not_mem_of_raySeparable hδ ha hrep h0⟩

end GapSeq

end

end MLC.Quadratic

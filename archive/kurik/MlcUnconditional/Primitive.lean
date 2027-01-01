import MlcUnconditional.Fast
import MlcUnconditional.Rings
import MLC.SepA

/-!
# Prime copies of any type, primitive ones included: when they are small

Without Jaswal's size estimates.

* **`diam_le_den`**: every prime copy lies in one limb of the main cardioid, and if the internal angle of this limb has the denominator `q`, the copy has diameter at most `9 / q`. For a satellite
  type `q` is its period (`Fast.lean`); for a primitive type `q` is smaller than the period.
* **`shrinks_of_den`**: a nest shrinks if infinitely many of its levels, primitive or satellite, are in limbs of large denominator with respect to the levels before.
* `sierpinski`: a plane continuum is not the union of countably many, but at least two, nonempty disjoint closed sets (Sierpiński). Not in Mathlib.
* `root_mem_of_meets`: a connected subset of `M` that meets two prime copies contains the root of one of them.
* **`accumulation`**: if infinitely many prime copies, of a family `S`, have diameter `≥ δ > 0`, they accumulate on a nest that does not shrink: there is a nest `l` with a limit set of diameter
  `≥ δ` such that every neighbourhood of the intersection of its copies contains infinitely many copies of the family.
* `Tame`, **`shrinks_of_tame`**: so after every word the copies of a family shrink with the period, if the family does not accumulate on such a nest. This holds for primitive families too.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Necklace

open Quadratic Dictionary MLC.Research.WG1

/-! ## The limb of a prime copy -/

/-- `|mult c| ≤ 1` is the closed main cardioid. -/
lemma mem_closure_card {c : ℂ} (h : ‖Quadratic.mult c‖ ≤ 1) : c ∈ closure Card := by
  rw [PrimCopy.card_eq]
  have h1 : Quadratic.mult c ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 h
  have h2 := image_closure_subset_closure_image Chart.cardioid_diff.continuous (mem_image_of_mem Chart.cardioid h1)
  rwa [show Chart.cardioid (Quadratic.mult c) = c from paramOfMultiplier_mult c] at h2

/-- On a primitive copy the fixed point `α` repels, at the root too. -/
lemma one_lt_mult_of_primitive {i : T.P} (hi : ¬ T.satellite i) (x : M) : 1 < ‖Quadratic.mult (T.τ i x : M)‖ := by
  by_cases hx : (x : ℂ) = 1 / 4
  · by_contra h
    have h1 := mem_closure_card (not_lt.1 h)
    rw [show x = ⟨1 / 4, quarter_mem_M⟩ from Subtype.ext hx] at h1
    exact hi ((NoSize.letter (Free.Tn.sys Free.Tn.dht).cardSat i).1 h1)
  · exact one_lt_mult hx

/-- The retraction onto the main cardioid is constant on a primitive copy. -/
lemma cardioidMap_primitive {i : T.P} (hi : ¬ T.satellite i) (x y : M) : cardioidMap (toQ (T.τ i x)) = cardioidMap (toQ (T.τ i y)) := by
  let g : M → ℂ := fun x => cardioidMap (toQ (T.τ i x))
  have hg : Continuous g := continuous_cardioidMap.comp ((continuous_subtype_val.comp (T.cont i)).subtype_mk _)
  have hcount : (range g).Countable := by
    have h3 : range g ⊆ ⋃ Q : ℕ, {z : ℂ | z ^ (Q + 1) = 1} := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨Q, hQ, e⟩ := cardioidMap_pow (c := toQ (T.τ i x)) (one_lt_mult_of_primitive hi x)
      exact mem_iUnion.2 ⟨Q - 1, by rw [mem_ofPred_eq, Nat.sub_add_cancel hQ]; exact e⟩
    refine (countable_iUnion fun Q => ?_).mono h3
    refine ((Polynomial.nthRoots (Q + 1) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_).countable
    simpa [Polynomial.mem_nthRoots] using hz
  have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 Btt.conn_M.isPreconnected
  exact hcount.isTotallyDisconnected _ subset_rfl (isPreconnected_range hg) ⟨x, rfl⟩ ⟨y, rfl⟩

/-- **The denominator of the limb** of the main cardioid that contains the prime copy `i`. -/
noncomputable def den (i : T.P) : ℕ := orderOf (cardioidMap (toQ (T.τ i ⟨0, zero_mem_M⟩)))

lemma den_satellite {i : T.P} (hi : T.satellite i) : den i = T.period i := by
  obtain ⟨l, hl, hr⟩ := satellite_root hi
  rw [den, cardioidMap_eq hl hr, hl.eq_orderOf]

lemma two_le_den (i : T.P) : 2 ≤ den i := by
  by_cases hi : T.satellite i
  · rw [den_satellite hi]; exact T.two_le_period i
  · have h := one_lt_mult_of_primitive hi ⟨0, zero_mem_M⟩
    obtain ⟨Q, hQ, e⟩ := cardioidMap_pow (c := toQ (T.τ i ⟨0, zero_mem_M⟩)) h
    have h1 : 0 < den i := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨Q, hQ, e⟩)
    have h2 : den i ≠ 1 := fun h' => by
      have e1 : cardioidMap (toQ (T.τ i ⟨0, zero_mem_M⟩)) = 1 := orderOf_eq_one_iff.1 h'
      exact cardioidMap_ne_one (c := toQ (T.τ i ⟨0, zero_mem_M⟩)) h e1
    omega

/-- **A prime copy in a limb of denominator `q` has diameter at most `9 / q`.** -/
theorem diam_le_den (i : T.P) : diam (T.copy [i]) ≤ 9 / den i := by
  by_cases hi : T.satellite i
  · rw [den_satellite hi]; exact diam_satellite_le hi
  · refine diam_le_of_const (l := cardioidMap (toQ (T.τ i ⟨0, zero_mem_M⟩))) (two_le_den i) (IsPrimitiveRoot.orderOf _) (fun x => cardioidMap_primitive hi _ _)
      fun x => Or.inr (one_lt_mult_of_primitive hi x)

/-- After a word, the prime copies in limbs of large denominator are small. -/
theorem exists_den (v : List T.P) {ε : ℝ} (hε : 0 < ε) : ∃ Q : ℕ, ∀ i, Q ≤ den i → diam (T.copy (v ++ [i])) < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_small v hε
  obtain ⟨Q, hQ⟩ := exists_nat_gt (9 / δ)
  refine ⟨Q, fun i hQi => h i ((diam_le_den i).trans_lt ?_)⟩
  have hq : (0 : ℝ) < den i := by have := two_le_den i; exact_mod_cast (by omega : 0 < den i)
  rw [div_lt_iff₀ hq]
  have h1 : 9 < δ * Q := by rwa [div_lt_iff₀' hδ] at hQ
  have h2 : (Q : ℝ) ≤ den i := by exact_mod_cast hQi
  nlinarith

/-- **Nests with levels in limbs of large denominator shrink**, primitive or satellite: for every `k` one level with denominator at least `Q (the levels before) k` is enough. -/
theorem shrinks_of_den : ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m, Q (T.pre l m) k ≤ den (l m)) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  choose Q hQ using fun (v : List T.P) (k : ℕ) => exists_den v (ε := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨Q, fun l h => shrinks_of_forall fun k => ?_⟩
  obtain ⟨m, h2⟩ := h k
  refine ⟨m + 1, ?_⟩
  rw [T.pre_add]
  exact hQ _ k _ h2

/-! ## The theorem of Sierpiński -/

/-- One step: a continuum that meets two of the sets contains a continuum that meets two of them and does not meet `F i`. -/
lemma sierpinski_step {F : ℕ → Set ℂ} (hF : ∀ n, IsClosed (F n)) (hd : Pairwise (Function.onFun Disjoint F)) {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected K) (hsub : K ⊆ ⋃ n, F n)
    (h2 : ∃ j k, j ≠ k ∧ (K ∩ F j).Nonempty ∧ (K ∩ F k).Nonempty) (i : ℕ) :
    ∃ K' ⊆ K, IsCompact K' ∧ IsPreconnected K' ∧ Disjoint K' (F i) ∧ ∃ j k, j ≠ k ∧ (K' ∩ F j).Nonempty ∧ (K' ∩ F k).Nonempty := by
  rcases (K ∩ F i).eq_empty_or_nonempty with h0 | ⟨b, hb, hbi⟩
  · exact ⟨K, subset_rfl, hK, hc, disjoint_iff_inter_eq_empty.2 h0, h2⟩
  obtain ⟨j, hji, x, hx, hxj⟩ : ∃ j, j ≠ i ∧ (K ∩ F j).Nonempty := by
    obtain ⟨j, k, hjk, hj, hk⟩ := h2
    by_cases h : j = i
    · exact ⟨k, fun h' => hjk (h.trans h'.symm), hk⟩
    · exact ⟨j, h, hj⟩
  obtain ⟨ρ, hρ, hdist⟩ : ∃ ρ > 0, ∀ z ∈ K ∩ F i, ρ ≤ infDist z (K ∩ F j) := by
    obtain ⟨z₀, h0, hz₀⟩ := (hK.inter_right (hF i)).exists_isMinOn ⟨b, hb, hbi⟩ (continuous_infDist_pt (K ∩ F j)).continuousOn
    exact ⟨_, ((hK.isClosed.inter (hF j)).notMem_iff_infDist_pos ⟨x, hx, hxj⟩).1 fun h => disjoint_left.1 (hd hji) h.2 h0.2, fun z hz => hz₀ hz⟩
  obtain ⟨K', h1, h3, h4, h5, h6, c, h7, h8⟩ := Crossing.bump hK hc (u := fun z => infDist z (K ∩ F j)) (continuous_infDist_pt _).continuousOn hx hb (ρ := ρ / 2)
    (by simp only [infDist_zero_of_mem (show x ∈ K ∩ F j from ⟨hx, hxj⟩)]; positivity) (by have := hdist b ⟨hb, hbi⟩; show ρ / 2 ≤ infDist b (K ∩ F j); linarith)
  refine ⟨K', h1, h3, h4, disjoint_left.2 fun z hz hzi => ?_, ?_⟩
  · have := hdist z ⟨h1 hz, hzi⟩; have := h6 z hz; linarith
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub (h1 h7))
    refine ⟨j, k, fun e => ?_, ⟨x, h5, hxj⟩, ⟨c, h7, hk⟩⟩
    rw [← e] at hk
    simp only [infDist_zero_of_mem (show c ∈ K ∩ F j from ⟨h1 h7, hk⟩)] at h8
    linarith

/-- **Sierpiński**: a plane continuum covered by countably many disjoint closed sets is in one of them. -/
theorem sierpinski {ι : Type*} [Countable ι] {F : ι → Set ℂ} (hF : ∀ i, IsClosed (F i)) (hd : Pairwise (Function.onFun Disjoint F)) {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected K)
    (hne : K.Nonempty) (hsub : K ⊆ ⋃ i, F i) : ∃ i, K ⊆ F i := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let G : ℕ → Set ℂ := fun n => {z | ∃ i, e i = n ∧ z ∈ F i}
  have hG : ∀ i, G (e i) = F i := fun i => by ext z; exact ⟨fun ⟨j, h1, h2⟩ => he h1 ▸ h2, fun h => ⟨i, rfl, h⟩⟩
  have hGc : ∀ n, IsClosed (G n) := fun n => by
    by_cases h : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := h; rw [hG]; exact hF i
    · rw [show G n = ∅ from eq_empty_of_forall_notMem fun z ⟨i, h1, _⟩ => h ⟨i, h1⟩]; exact isClosed_empty
  have hGd : Pairwise (Function.onFun Disjoint G) := fun m n hmn => disjoint_left.2 fun z ⟨i, h1, h2⟩ ⟨j, h3, h4⟩ =>
    disjoint_left.1 (hd fun h : i = j => hmn (by rw [← h1, ← h3, h])) h2 h4
  have hGs : K ⊆ ⋃ n, G n := fun z hz => by obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hz); exact mem_iUnion.2 ⟨e i, i, rfl, hi⟩
  by_contra hcon
  push Not at hcon
  -- two of the sets are met
  have h2 : ∃ j k, j ≠ k ∧ (K ∩ G j).Nonempty ∧ (K ∩ G k).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
    obtain ⟨y, hy, hyi⟩ := not_subset.1 (hcon i)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
    exact ⟨e i, e j, fun h => hyi (he h ▸ hj), ⟨x, hx, i, rfl, hi⟩, ⟨y, hy, j, rfl, hj⟩⟩
  let P : Set ℂ → Prop := fun L => L ⊆ K ∧ IsCompact L ∧ IsPreconnected L ∧ ∃ j k, j ≠ k ∧ (L ∩ G j).Nonempty ∧ (L ∩ G k).Nonempty
  have step : ∀ (L : {L // P L}) (n : ℕ), ∃ L' : {L // P L}, L'.1 ⊆ L.1 ∧ Disjoint L'.1 (G n) := fun ⟨L, h1, h3, h4, h5⟩ n => by
    obtain ⟨L', a1, a2, a3, a4, a5⟩ := sierpinski_step hGc hGd h3 h4 (h1.trans hGs) h5 n
    exact ⟨⟨L', a1.trans h1, a2, a3, a5⟩, a1, a4⟩
  choose s hs1 hs2 using step
  let L : ℕ → {L // P L} := fun n => Nat.rec ⟨K, subset_rfl, hK, hc, h2⟩ (fun n L => s L n) n
  have hLne : ∀ n, (L n).1.Nonempty := fun n => by
    obtain ⟨j, k, -, ⟨w, hw⟩, -⟩ := (L n).2.2.2.2
    exact ⟨w, hw.1⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => (L n).1) (fun n => hs1 (L n) n)
    hLne (L 0).2.2.1 fun n => (L n).2.2.1.isClosed
  rw [mem_iInter] at hz
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hGs (hz 0))
  exact disjoint_left.1 (hs2 (L n) n) (hz (n + 1)) hn

/-! ## The root of one of two copies separates them -/

lemma coe_copy (i : T.P) : Subtype.val '' T.copy [i] = Tun.Co (T.period i) i.1.2.1 i.1.2.2.1 (T.root [i]) := ((Free.Tn.sys Free.Tn.dht).tu i).img

lemma root_mem_copy (i : T.P) : T.root [i] ∈ Subtype.val '' T.copy [i] := ⟨_, ⟨⟨1 / 4, quarter_mem_M⟩, rfl⟩, rfl⟩

lemma isPreconnected_copy (w : List T.P) : IsPreconnected (T.copy w) := by
  have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 Btt.conn_M.isPreconnected
  have hc : ∀ w : List T.P, Continuous (T.comp w) := by
    intro w
    induction w with
    | nil => exact continuous_id
    | cons i w ih => exact (T.cont i).comp ih
  exact isPreconnected_range (hc w)

/-- A connected subset of `M` without the root that meets the copy is in the wake. -/
lemma subset_wake {i : T.P} {U : Set ℂ} (hU : IsPreconnected U) (hUM : U ⊆ M) (hr : T.root [i] ∉ U) {x : ℂ} (hx : x ∈ U) (hw : x ∈ ParamFacts.WP Btt.Phi i.1.2.1 i.1.2.2.1 (T.root [i])) :
    U ⊆ ParamFacts.WP Btt.Phi i.1.2.1 i.1.2.2.1 (T.root [i]) := by
  have hcut : U ⊆ (Crossing.cut Btt.Phi i.1.2.1 i.1.2.2.1 (T.root [i]))ᶜ := fun c hc h => by
    rcases h with (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) | h
    · exact Crossing.rayG_notMem MilS.itf.ext _ hg (hUM hc)
    · exact Crossing.rayG_notMem MilS.itf.ext _ hg (hUM hc)
    · exact hr (mem_singleton_iff.1 h ▸ hc)
  have h := hU.subset_connectedComponentIn hx hcut
  rwa [← connectedComponentIn_eq hw] at h

/-- If the root of `j` is in the wake of `i`, the angles of `j` are between those of `i`. -/
lemma angle_lt {i j : T.P} (h : T.root [j] ∈ ParamFacts.WP Btt.Phi i.1.2.1 i.1.2.2.1 (T.root [i])) : i.1.2.1 < j.1.2.1 := by
  have P := (Free.Tn.sys Free.Tn.dht).po i
  have P' := (Free.Tn.sys Free.Tn.dht).po j
  obtain ⟨g, h3, h4⟩ := ((P'.lands.eventually ((Tn.wp_open P).mem_nhds h)).and self_mem_nhdsWithin).exists
  exact (Tn.ang_mem P P'.pos (P'.lt.trans P'.lt_one) h4 h3).1

/-- **Separation**: a connected subset of `M` that meets two prime copies contains the root of one of them. -/
theorem root_mem_of_meets {i j : T.P} (hij : i ≠ j) {U : Set ℂ} (hU : IsPreconnected U) (hUM : U ⊆ M) (hi : (U ∩ Subtype.val '' T.copy [i]).Nonempty)
    (hj : (U ∩ Subtype.val '' T.copy [j]).Nonempty) : T.root [i] ∈ U ∨ T.root [j] ∈ U := by
  by_contra hcon
  push Not at hcon
  -- `U` is in both wakes, so each copy is in the wake of the other one
  have key : ∀ {i j : T.P}, i ≠ j → (U ∩ Subtype.val '' T.copy [i]).Nonempty → (U ∩ Subtype.val '' T.copy [j]).Nonempty → T.root [i] ∉ U → i.1.2.1 < j.1.2.1 := by
    intro i j hij ⟨x, hx, hxi⟩ ⟨y, hy, hyj⟩ hr
    have hw := Free.Tn.copy_wake ((Free.Tn.sys Free.Tn.dht).po i) (coe_copy i ▸ hxi) (fun e => hr (e ▸ hx))
    have h1 := subset_wake hU hUM hr hx hw hy
    have hsub : Subtype.val '' T.copy [j] ⊆ M := by rintro _ ⟨z, -, rfl⟩; exact z.2
    have hn : T.root [i] ∉ Subtype.val '' T.copy [j] := by
      rintro ⟨z, ⟨w, hw⟩, hz⟩
      exact Set.disjoint_left.1 (T.disj i j hij) ⟨⟨1 / 4, quarter_mem_M⟩, Subtype.ext hz.symm⟩ ⟨w, hw⟩
    exact angle_lt (subset_wake ((isPreconnected_copy _).image _ continuous_subtype_val.continuousOn) hsub hn hyj h1 (root_mem_copy j))
  exact lt_asymm (key hij hi hj hcon.1) (key hij.symm hj hi hcon.2)

/-! ## Large prime copies accumulate on a nest that does not shrink -/

instance : Countable T.P := by
  rw [← countable_univ_iff, show (univ : Set T.P) = ⋃ n, {i | T.period i = n} from (eq_univ_of_forall fun i => mem_iUnion.2 ⟨_, rfl⟩).symm]
  exact countable_iUnion fun n => (finite_period n).countable

/-- The set where the copies accumulate along an ultrafilter. -/
def limitSet (𝒰 : Ultrafilter T.P) : Set M := {x | ∀ V ∈ 𝓝 x, ∀ᶠ i in (𝒰 : Filter T.P), (T.copy [i] ∩ V).Nonempty}

section limitSet
variable {𝒰 : Ultrafilter T.P}

lemma isClosed_limitSet : IsClosed (limitSet 𝒰) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx V hV
  obtain ⟨V', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨y, hy, hyA⟩ := mem_closure_iff.1 hx V' h2 h3
  exact (hyA V' (h2.mem_nhds hy)).mono fun i hi => hi.mono (inter_subset_inter_right _ h1)

/-- The copies are eventually in every neighbourhood of the limit set. -/
lemma eventually_subset {G : Set M} (hG : IsOpen G) (h : limitSet 𝒰 ⊆ G) : ∀ᶠ i in (𝒰 : Filter T.P), T.copy [i] ⊆ G := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have key : ∀ᶠ i in (𝒰 : Filter T.P), Disjoint (T.copy [i]) Gᶜ := by
    refine hG.isClosed_compl.isCompact.induction_on (p := fun s => ∀ᶠ i in (𝒰 : Filter T.P), Disjoint (T.copy [i]) s) (Eventually.of_forall fun _ => disjoint_empty _)
      (fun s t hst ht => ht.mono fun i hi => hi.mono_right hst) (fun s t hs ht => (hs.and ht).mono fun i hi => disjoint_union_right.2 hi) fun x hx => ?_
    have h1 : x ∉ limitSet 𝒰 := fun h' => hx (h h')
    simp only [limitSet, mem_ofPred_eq, not_forall] at h1
    obtain ⟨V, hV, h2⟩ := h1
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, (Ultrafilter.eventually_not.2 h2).mono fun i hi => disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hi)⟩
  exact key.mono fun i hi => disjoint_compl_right_iff_subset.1 hi

lemma limitSet_nonempty : (limitSet 𝒰).Nonempty := by
  by_contra h
  obtain ⟨i, hi⟩ := (eventually_subset (𝒰 := 𝒰) isOpen_empty (not_nonempty_iff_eq_empty.1 h).subset).exists
  exact (copy_nonempty [i]).ne_empty (subset_empty_iff.1 hi)

lemma isPreconnected_limitSet : IsPreconnected (limitSet 𝒰) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_limitSet).2 fun u v hu hv huv hd => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, hxu⟩ := not_subset.1 hcon.1
  obtain ⟨y, hy, hyv⟩ := not_subset.1 hcon.2
  obtain ⟨G₁, G₂, o1, o2, s1, s2, hG⟩ := normal_separation hu hv hd
  obtain ⟨i, ⟨h1, h2⟩, h3⟩ := (((hy G₁ (o1.mem_nhds (s1 ((huv hy).resolve_right hyv)))).and (hx G₂ (o2.mem_nhds (s2 ((huv hx).resolve_left hxu))))).and
    (eventually_subset (o1.union o2) (huv.trans (union_subset_union s1 s2)))).exists
  obtain ⟨z, -, hz⟩ := isPreconnected_copy [i] G₁ G₂ o1 o2 h3 h1 h2
  exact disjoint_left.1 hG hz.1 hz.2

lemma le_diam_limitSet {δ : ℝ} (h : ∀ᶠ i in (𝒰 : Filter T.P), δ ≤ diam (T.copy [i])) : δ ≤ diam (limitSet 𝒰) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  by_contra hcon
  have hη : 0 < (δ - diam (limitSet 𝒰)) / 4 := by linarith
  obtain ⟨i, h1, h2⟩ := (h.and (eventually_subset isOpen_thickening (self_subset_thickening hη (limitSet 𝒰)))).exists
  have h3 := (diam_mono h2 (isBounded_of_compactSpace)).trans (diam_thickening_le _ hη.le)
  linarith

/-- **At most one point of the limit set is a point of local connectivity**, if the copies are distinct. -/
lemma eq_of_locallyConnectedAt (h𝒰 : ∀ s ∈ 𝒰, s.Infinite) {a b : M} (ha : a ∈ limitSet 𝒰) (hb : b ∈ limitSet 𝒰) (ha' : Research.LocallyConnectedAtSet M a) (hb' : Research.LocallyConnectedAtSet M b) :
    a = b := by
  classical
  by_contra hab
  obtain ⟨U₁, U₂, o1, o2, m1, m2, hd⟩ := t2_separation hab
  obtain ⟨V₁, n1, c1, s1⟩ := ha' U₁ (o1.mem_nhds m1)
  obtain ⟨V₂, n2, c2, s2⟩ := hb' U₂ (o2.mem_nhds m2)
  have hd' : ∀ z, z ∈ Subtype.val '' V₁ → z ∉ Subtype.val '' V₂ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact disjoint_left.1 hd (s1 hx) (Subtype.ext e ▸ s2 hy)
  have key : ∀ {V : Set M}, IsPreconnected V → ∀ {i j : T.P}, i ≠ j → (T.copy [i] ∩ V).Nonempty → (T.copy [j] ∩ V).Nonempty → T.root [i] ∈ Subtype.val '' V ∨ T.root [j] ∈ Subtype.val '' V := by
    intro V hV i j hij ⟨x, hx, hxV⟩ ⟨y, hy, hyV⟩
    exact root_mem_of_meets hij (hV.image _ continuous_subtype_val.continuousOn) (by rintro _ ⟨z, -, rfl⟩; exact z.2) ⟨x, ⟨x, hxV, rfl⟩, ⟨x, hx, rfl⟩⟩ ⟨y, ⟨y, hyV, rfl⟩, ⟨y, hy, rfl⟩⟩
  obtain ⟨t, ht, hcard⟩ := (h𝒰 _ ((ha V₁ n1).and (hb V₂ n2))).exists_subset_card_eq 3
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 hcard
  have hi := ht (show i ∈ (({i, j, k} : Finset T.P) : Set T.P) by simp)
  have hj := ht (show j ∈ (({i, j, k} : Finset T.P) : Set T.P) by simp)
  have hk := ht (show k ∈ (({i, j, k} : Finset T.P) : Set T.P) by simp)
  have a1 := key c1 hij hi.1 hj.1; have a2 := key c1 hik hi.1 hk.1; have a3 := key c1 hjk hj.1 hk.1
  have b1 := key c2 hij hi.2 hj.2; have b2 := key c2 hik hi.2 hk.2; have b3 := key c2 hjk hj.2 hk.2
  have d1 := hd' (T.root [i]); have d2 := hd' (T.root [j]); have d3 := hd' (T.root [k])
  tauto

/-- If the limit set is in a copy, it is in a copy of the next level. -/
lemma exists_next (h𝒰 : ∀ s ∈ 𝒰, s.Infinite) (hd : 0 < diam (limitSet 𝒰)) {w : List T.P} (hw : limitSet 𝒰 ⊆ T.copy w) : ∃ i, limitSet 𝒰 ⊆ T.copy (w ++ [i]) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  let F : Option T.P → Set ℂ := fun o => o.elim (Subtype.val '' {a | a ∈ limitSet 𝒰 ∧ Research.LocallyConnectedAtSet M a ∧ ∀ i, a ∉ T.copy (w ++ [i])}) fun i => Subtype.val '' T.copy (w ++ [i])
  have hsing : {a | a ∈ limitSet 𝒰 ∧ Research.LocallyConnectedAtSet M a ∧ ∀ i, a ∉ T.copy (w ++ [i])}.Subsingleton := fun a ha b hb => eq_of_locallyConnectedAt h𝒰 ha.1 hb.1 ha.2.1 hb.2.1
  have hF : ∀ o, IsClosed (F o) := by
    rintro (_ | i)
    · exact (hsing.image _).isClosed
    · exact ((isCompact_copy _).image continuous_subtype_val).isClosed
  have hdisj : ∀ i j, i ≠ j → Disjoint (T.copy (w ++ [i])) (T.copy (w ++ [j])) := fun i j hij => disjoint_left.2 fun x hi hj => by
    rcases T.prefix_or_prefix hi hj with h | h
    · exact hij (by simpa using h.eq_of_length (by simp))
    · exact hij (by simpa using (h.eq_of_length (by simp)).symm)
  have hFd : Pairwise (Function.onFun Disjoint F) := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
      exact ha.2.2 j (Subtype.ext e ▸ hb)
    · refine disjoint_left.2 ?_
      rintro _ ⟨b, hb, rfl⟩ ⟨a, ha, e⟩
      exact ha.2.2 i (Subtype.ext e ▸ hb)
    · refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
      exact disjoint_left.1 (hdisj i j fun h => hij (by rw [h])) ha (Subtype.ext e ▸ hb)
  obtain ⟨o, ho⟩ := sierpinski hF hFd (isClosed_limitSet.isCompact.image continuous_subtype_val) (isPreconnected_limitSet.image _ continuous_subtype_val.continuousOn)
    (limitSet_nonempty.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hc : ∃ i, x ∈ T.copy (w ++ [i])
      · obtain ⟨i, hi⟩ := hc; exact mem_iUnion.2 ⟨some i, x, hi, rfl⟩
      · push Not at hc
        rcases locallyConnectedAt_or_infRen x with h | h
        · exact mem_iUnion.2 ⟨none, x, ⟨hx, h, hc⟩, rfl⟩
        · obtain ⟨l, hl⟩ := h.exists_itin
          have e : T.pre l w.length = w := by
            rcases T.prefix_or_prefix (hl w.length) (hw hx) with h | h
            · exact h.eq_of_length (by simp)
            · exact (h.eq_of_length (by simp)).symm
          have h1 := hl (w.length + 1)
          rw [T.pre_add, e] at h1
          exact absurd h1 (hc (l w.length)))
  have himg : ∀ {s : Set M}, Subtype.val '' limitSet 𝒰 ⊆ Subtype.val '' s → limitSet 𝒰 ⊆ s := fun h => (image_subset_image_iff Subtype.val_injective).1 h
  cases o with
  | none => exact absurd (diam_subsingleton (hsing.anti (himg ho))) hd.ne'
  | some i => exact ⟨i, himg ho⟩

end limitSet

/-- **Large prime copies accumulate on a nest that does not shrink.** If infinitely many copies of a family `S` of prime types have diameter `≥ δ`, there is a nest whose intersection has diameter
`≥ δ`, and every neighbourhood of this intersection contains infinitely many copies of the family. -/
theorem accumulation {S : Set T.P} {δ : ℝ} (hδ : 0 < δ) (hS : {i ∈ S | δ ≤ diam (T.copy [i])}.Infinite) :
    ∃ l : ℕ → T.P, δ ≤ diam (⋂ n, T.copy (T.pre l n)) ∧ ∀ G : Set M, IsOpen G → ⋂ n, T.copy (T.pre l n) ⊆ G → {i ∈ S | T.copy [i] ⊆ G}.Infinite := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  set I := {i ∈ S | δ ≤ diam (T.copy [i])} with hI
  have hne : NeBot (cofinite ⊓ 𝓟 I) := cofinite_inf_principal_neBot_iff.2 hS
  let 𝒰 : Ultrafilter T.P := Ultrafilter.of (cofinite ⊓ 𝓟 I)
  have hle : (𝒰 : Filter T.P) ≤ cofinite ⊓ 𝓟 I := Ultrafilter.of_le _
  have hIU : ∀ᶠ i in (𝒰 : Filter T.P), i ∈ I := (hle.trans inf_le_right) (mem_principal_self I)
  have h𝒰 : ∀ s ∈ 𝒰, s.Infinite := fun s hs hfin => by
    have h1 : sᶜ ∈ (𝒰 : Filter T.P) := (hle.trans inf_le_left) hfin.compl_mem_cofinite
    obtain ⟨i, h2, h3⟩ := (Filter.nonempty_of_mem (Filter.inter_mem hs h1))
    exact h3 h2
  have hdiam : δ ≤ diam (limitSet 𝒰) := le_diam_limitSet (hIU.mono fun i hi => hi.2)
  choose f hf using fun w : {w : List T.P // limitSet 𝒰 ⊆ T.copy w} => exists_next h𝒰 (hδ.trans_le hdiam) w.2
  let L : ℕ → {w : List T.P // limitSet 𝒰 ⊆ T.copy w} := fun n => Nat.rec ⟨[], fun x _ => ⟨x, rfl⟩⟩ (fun _ w => ⟨w.1 ++ [f w], hf w⟩) n
  let l : ℕ → T.P := fun n => f (L n)
  have hL : ∀ n, T.pre l n = (L n).1 := fun n => by
    induction n with
    | zero => simp [TuningData.pre, L]
    | succ n ih => rw [T.pre_add, ih]; rfl
  have hsub : limitSet 𝒰 ⊆ ⋂ n, T.copy (T.pre l n) := subset_iInter fun n => by rw [hL]; exact (L n).2
  refine ⟨l, hdiam.trans (diam_mono hsub isBounded_of_compactSpace), fun G hG hGs => ?_⟩
  have hs : {i | T.copy [i] ⊆ G ∧ i ∈ I} ⊆ {i ∈ S | T.copy [i] ⊆ G} := fun i hi => ⟨hi.2.1, hi.1⟩
  exact (h𝒰 _ ((eventually_subset hG (hsub.trans hGs)).and hIU)).mono hs

/-! ## Families that shrink with the period -/

/-- The family `S` of prime types does not accumulate on a nest that does not shrink. -/
def Tame (S : Set T.P) : Prop := ∀ l : ℕ → T.P, ¬ Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) → ∃ G : Set M, IsOpen G ∧ ⋂ n, T.copy (T.pre l n) ⊆ G ∧ {i ∈ S | T.copy [i] ⊆ G}.Finite

/-- **In a tame family only finitely many copies are large.** -/
theorem finite_large_of_tame {S : Set T.P} (hS : Tame S) {δ : ℝ} (hδ : 0 < δ) : {i ∈ S | δ ≤ diam (T.copy [i])}.Finite := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  by_contra h
  obtain ⟨l, h1, h2⟩ := accumulation hδ h
  obtain ⟨G, h3, h4, h5⟩ := hS l fun h' => by
    obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds hδ)).exists
    exact absurd (h1.trans (diam_mono (iInter_subset _ n) isBounded_of_compactSpace)) (not_le.2 hn)
  exact h2 G h3 h4 h5

/-- A family is tame if near every prime copy there are only finitely many of its members. -/
theorem tame_of_avoid {S : Set T.P} (h : ∀ j, ∃ G : Set M, IsOpen G ∧ T.copy [j] ⊆ G ∧ {i ∈ S | T.copy [i] ⊆ G}.Finite) : Tame S := fun l _ => by
  obtain ⟨G, h1, h2, h3⟩ := h (l 0)
  exact ⟨G, h1, (iInter_subset _ 1).trans (by simpa [TuningData.pre] using h2), h3⟩

/-- If the necklace statement holds, every family is tame; so only finitely many prime copies are large, without the size estimates. -/
theorem finite_large_of_statement (h : Statement) {δ : ℝ} (hδ : 0 < δ) : {i : T.P | δ ≤ diam (T.copy [i])}.Finite := by
  simpa using finite_large_of_tame (S := univ) (fun l hl => absurd (h l) hl) hδ

/-- Nests with fast levels from a family with finitely many large copies shrink. -/
theorem shrinks_of_finite_large {S : Set T.P} (hS : ∀ δ > 0, {i ∈ S | δ ≤ diam (T.copy [i])}.Finite) : ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P,
    (∀ k, ∃ m, l m ∈ S ∧ Q (T.pre l m) k ≤ T.period (l m)) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  have key : ∀ (v : List T.P) (k : ℕ), ∃ Q : ℕ, ∀ i ∈ S, Q ≤ T.period i → diam (T.copy (v ++ [i])) < 1 / ((k : ℝ) + 1) := fun v k => by
    obtain ⟨δ, hδ, h⟩ := exists_small v (ε := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨Q, hQ⟩ := ((hS δ hδ).image T.period).bddAbove
    refine ⟨Q + 1, fun i hi hQi => h i (not_le.1 fun h' => ?_)⟩
    have := hQ (mem_image_of_mem T.period (show i ∈ {i ∈ S | δ ≤ diam (T.copy [i])} from ⟨hi, h'⟩))
    omega
  choose Q hQ using key
  refine ⟨Q, fun l h => shrinks_of_forall fun k => ?_⟩
  obtain ⟨m, h1, h2⟩ := h k
  refine ⟨m + 1, ?_⟩
  rw [T.pre_add]
  exact hQ _ k _ h1 h2

/-- **Nests with fast levels from a tame family shrink**: for every `k` one level of the family with period at least `Q (the levels before) k` is enough. The types may be primitive. -/
theorem shrinks_of_tame {S : Set T.P} (hS : Tame S) : ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m, l m ∈ S ∧ Q (T.pre l m) k ≤ T.period (l m)) →
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) :=
  shrinks_of_finite_large fun _ hδ => finite_large_of_tame hS hδ

end MLC.Necklace

import MlcUnconditional.FlowerWidth
import MlcUnconditional.PrimitiveFrame
import MlcUnconditional.UniqueClass
import MlcUnconditional.OwnLift
import MlcUnconditional.ThinThick

/-!
# The widths of the classes of a primitive level

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

`PrimLevel` collects the data of a primitive level: the cycle of the bushes, the system of the classes that are wide at the time `t`, and the frame with a cut of order `N₀`. The surfaces are `D_r ∖ ⋃ K i`, `D_r = {G < 2 ^ (-r)}`.

* **`PrimLevel.width_notGood_le`**: the arcs in `D_{t₁}`, `t₁ ≥ t + T`, that are not good at the time `T` have width at most `27 · 2 ^ T k (M + 81 π)`.
* **`PrimLevel.loss`**: the sum of the widths of some classes in `D_0` is at most the width of all their arcs in `D_{t₁}` and the widths of the vertical arcs at the bushes where they end.
* `PrimLevel.width_ne_top`: the widths of the classes are finite.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k} {P₀ P₁ : ℂ → ℂ} {Pa : Fin k → ℂ → ℂ} {l : Fin (k + 1) → ℝ} {t n : ℕ} {M : ℝ≥0∞} {q : Fin n → Fin k × Fin k × (ℝ → ℂ)} {L N : Fin n → Seg} {xs ys : Fin n → ℝ} {N₀ : ℕ} {E : Set ℂ} {U : Bool → Set ℂ} {e : ZMod k → Fin k}

/-- The data of a primitive level. -/
structure PrimLevel (c : ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k) (P₀ P₁ : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (l : Fin (k + 1) → ℝ) (t : ℕ) (M : ℝ≥0∞) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (L N : Fin n → Seg) (xs ys : Fin n → ℝ) (N₀ : ℕ) (E : Set ℂ) (U : Bool → Set ℂ) (e : ZMod k → Fin k) : Prop where
  mem : c ∈ MandelbrotSet
  three : 3 ≤ k
  inJ : ∀ i, K i ⊆ MLC.Quadratic.K c
  sys : HoleSystem (surface c K 1) (withOuter c K 1) (Fin.cons P₁ Pa) l 0 P₀
  wide : IsWideSystem c K P₀ Pa t M q L N xs ys
  rays : ∀ i, ∃ R, RayTo (K i) (outer (sysSet (P₀ ∘ uncayley) K xs ys)) R
  frame : Frame (Homeomorph.refl ℂ) c (surface c K 1) P₀ K Pa next xs ys (fun a => (q a).1) (fun a => (q a).2.1) E N₀ U e

/-- The surface at the time `r`. -/
abbrev surf (c : ℂ) (K : Fin k → Set ℂ) (r : ℕ) : Set ℂ := surface c K ((1 / 2) ^ r)

/-- Bounded connected sets from `A` to `B` have finite width, if `A` and `B` are disjoint and compact. -/
theorem width_bridges_lt_top {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B) {𝒯 : Set (Set ℂ)} {R : ℝ} (h𝒯 : ∀ T ∈ 𝒯, IsPreconnected T ∧ T ⊆ closedBall 0 R ∧ (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty) : width 𝒯 < ⊤ := by
  obtain ⟨δ, hδ, hd⟩ := exists_pos_dist hA hB hAB
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  set ρ : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) R).indicator fun _ => (ENNReal.ofReal δ)⁻¹ with hρ
  have hm : MeasurableSet (closedBall (0 : ℂ) R) := measurableSet_closedBall
  refine (width_le_rhoArea (ρ := ρ) (measurable_const.indicator hm) fun T hT _ => ?_).trans_lt ?_
  · obtain ⟨h1, h2, ⟨x, hx, hxA⟩, y, hy, hyB⟩ := h𝒯 T hT
    rw [hρ, lintegral_indicator hm, Measure.restrict_restrict hm, inter_eq_right.2 h2, setLIntegral_const]
    have h3 : ENNReal.ofReal δ ≤ μH[1] T := (ENNReal.ofReal_le_ofReal (hd x hxA y hyB)).trans (dist_le_of_mem_closure h1 (subset_closure hx) (subset_closure hy))
    calc (1 : ℝ≥0∞) = (ENNReal.ofReal δ)⁻¹ * ENNReal.ofReal δ := (ENNReal.inv_mul_cancel hδ' ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by gcongr
  · have e : MLC.Research.rhoArea volume ρ = (ENNReal.ofReal δ)⁻¹ ^ 2 * volume (closedBall (0 : ℂ) R) := by
      rw [MLC.Research.rhoArea, ← setLIntegral_const, ← lintegral_indicator hm]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · rw [hρ, indicator_of_mem hz, indicator_of_mem hz]
      · rw [hρ, indicator_of_notMem hz, indicator_of_notMem hz]; simp
    rw [e]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hδ))) measure_closedBall_lt_top

namespace PrimLevel

variable (D : PrimLevel c K next P₀ P₁ Pa l t M q L N xs ys N₀ E U e)
include D

lemma cyc : PrimCycle (Homeomorph.refl ℂ) c K next := D.frame.cyc

lemma sub_level {s : ℝ} (hs : 0 < s) (i : Fin k) : K i ⊆ {z | green_function c z < s} := fun z hz => by
  show green_function c z < s
  rw [(green_function_eq_zero_iff_mem_K c z).2 (D.inJ i hz)]; exact hs

lemma exists_holed {s : ℝ} (hs : 0 < s) : ∃ z₀ Pa', HoledDomain (surface c K s) {z | s ≤ green_function c z} K z₀ Pa' :=
  holedDomain_green D.mem D.three D.cyc.compact D.cyc.conn D.cyc.full D.cyc.nontrivial D.cyc.disj hs (D.sub_level hs)

/-- The first surface with its given annular coverings. -/
lemma exists_holed_one : ∃ z₀, HoledDomain (surface c K 1) {z | 1 ≤ green_function c z} K z₀ Pa := by
  obtain ⟨z₀, Pa', H⟩ := D.exists_holed one_pos
  exact ⟨z₀, H.three, H.isOpen, H.connY, H.compact, H.nonempty, H.off, H.disj, D.frame.ring, H.pieces⟩

lemma exists_dom {s : ℝ} (hs : 0 < s) : ∃ Q, Dom (surface c K s) Q := by
  obtain ⟨z₀, Pa', H⟩ := D.exists_holed hs
  have hne : (surface c K s).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : {z | green_function c z < s} ⊆ ⋃ i, K i := fun z hz => by
      by_contra h2
      have : z ∈ surface c K s := ⟨hz, h2⟩
      rw [h] at this; exact this
    have h2 : {z | green_function c z < s} = ⋃ i, K i := h1.antisymm (iUnion_subset fun i => D.sub_level hs i)
    have h4 : IsClopen {z | green_function c z < s} := ⟨by rw [h2]; exact (isCompact_iUnion D.cyc.compact).isClosed, isOpen_lt (continuous_green_function c) continuous_const⟩
    have h5 := h4.eq_univ ⟨0, by show green_function c 0 < s; rw [(green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K D.mem)]; exact hs⟩
    exact NormedSpace.unbounded_univ ℝ ℂ (h5 ▸ isBounded_sublevel (c := c) s)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨Q, hQ, -⟩ := exists_discCov_at H.isOpen H.pieces.bounded hy
  exact ⟨Q, H.isOpen, H.connY, hQ⟩

/-- **The arcs that are not good.** -/
theorem width_notGood_le {T t₁ : ℕ} (ht : t + T ≤ t₁) {k' : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} (hk' : k' ≤ 2 ^ T * k)
    (hlev : ∀ (s : ℝ) (P : ℂ → ℂ), 0 < s → Dom (surface c K s) P → ∃ (P' : ℂ → ℂ) (Pa' : Fin k' → ℂ → ℂ), Level (Homeomorph.refl ℂ) c (surface c K s) P K T I b P' Pa') :
    width {R | ∃ (i j : Fin k) (γ : ℝ → ℂ), Bridge (surf c K t₁) (K i) (K j) γ ∧ ¬ GoodAt (Homeomorph.refl ℂ) c (surface c K 1) P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) T I b γ ∧ R = γ '' Icc 0 1} ≤ (27 * (2 ^ T * k) : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) := by
  have hs : (0 : ℝ) < (1 / 2) ^ t := by positivity
  have hs1 : ((1 : ℝ) / 2) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨Q, hQ⟩ := D.exists_dom hs
  obtain ⟨z₁, Pa₁, H₁⟩ := D.exists_holed hs
  obtain ⟨Ps, Pas, Ls⟩ := hlev _ Q hs hQ
  obtain ⟨P', Pa', L₁⟩ := hlev 1 P₀ one_pos D.frame.dom
  obtain ⟨E', z', H'⟩ := Ls.holed
  obtain ⟨E'', z'', H''⟩ := L₁.holed
  have hf : Continuous (fc c)^[T] := (continuous_fc' c).iterate T
  refine le_trans (width_mono (𝒮 := {R | ∃ γ, Bridge (surf c K t₁) (⋃ i, K i) (⋃ i, K i) γ ∧ R = γ '' Icc 0 1 ∧ ∃ (s u : ℝ) (c' d : Fin k'), 0 ≤ s ∧ s < u ∧ u ≤ 1 ∧ γ s ∈ I c' ∧ γ u ∈ I d ∧ MapsTo γ (Ioo s u) ((fc c)^[T] ⁻¹' surf c K t) ∧
      ¬ (c' = d ∧ Trivial ((fc c)^[T] ⁻¹' surf c K t) (I c') (piece γ s u)) ∧ pathWidth (surf c K t) (K (b c')) (K (b d)) ((fc c)^[T] ∘ piece γ s u) ≤ M}) ?_) ((width_bad_le H' Ls.dom hQ H₁.ringCov hf Ls.eq Ls.maps M).trans (by gcongr))
  rintro _ ⟨i, j, γ, hγ, hbad, rfl⟩
  refine ⟨γ, ⟨hγ.cont, mem_iUnion.2 ⟨i, hγ.first⟩, mem_iUnion.2 ⟨j, hγ.last⟩, hγ.maps, hγ.inj⟩, rfl, ?_⟩
  unfold GoodAt at hbad
  push Not at hbad
  obtain ⟨s, u, d, d', h0, hsu, hu1, hsd, hud, hm, hnt, hncl⟩ := hbad
  have hγs : MapsTo γ (Ioo s u) ((fc c)^[T] ⁻¹' surf c K t) := fun x hx => by
    have h1 : green_function c (γ x) < (1 / 2) ^ t₁ := (hγ.maps ⟨h0.trans_lt hx.1, hx.2.trans_le hu1⟩).1
    have h2 : (fc c)^[T] (γ x) ∈ surface c K 1 := hm hx
    refine ⟨?_, h2.2⟩
    show green_function c ((fc c)^[T] (γ x)) < (1 / 2) ^ t
    rw [green_iterate]
    have h3 : (2 : ℝ) ^ T * (1 / 2) ^ (t + T) = (1 / 2) ^ t := by rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ t), ← mul_assoc, ← mul_pow]; norm_num
    have h4 : ((1 : ℝ) / 2) ^ t₁ ≤ (1 / 2) ^ (t + T) := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    calc (2 : ℝ) ^ T * green_function c (γ x) < 2 ^ T * (1 / 2) ^ (t + T) := by
          have := h1.trans_le h4
          have h2T : (0 : ℝ) < 2 ^ T := by positivity
          exact mul_lt_mul_of_pos_left this h2T
      _ = _ := h3
  -- the same triviality in the two domains
  have hsub : (fc c)^[T] ⁻¹' surf c K t ⊆ (fc c)^[T] ⁻¹' surface c K 1 := preimage_mono fun z hz => ⟨lt_of_lt_of_le hz.1 hs1, hz.2⟩
  have hpre : ∀ s : ℝ, (fc c)^[T] ⁻¹' surface c K s = surface c I (s / 2 ^ T) := fun s => by
    have h2r : (0 : ℝ) < 2 ^ T := by positivity
    ext z
    show (green_function c ((fc c)^[T] z) < s ∧ (fc c)^[T] z ∉ ⋃ i, K i) ↔ (green_function c z < s / 2 ^ T ∧ z ∉ ⋃ a, I a)
    rw [green_iterate, lt_div_iff₀' h2r]
    refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨a, -, ha⟩ := L₁.fib i z hi
      exact mem_iUnion.2 ⟨a, ha⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨_, L₁.maps a ha⟩
  have hIJ : ∀ a, I a ⊆ MLC.Quadratic.K c := fun a z hz => by
    have h1 : green_function c ((fc c)^[T] z) = 0 := (green_function_eq_zero_iff_mem_K c _).2 (D.inJ _ (L₁.maps a hz))
    rw [green_iterate] at h1
    exact (green_function_eq_zero_iff_mem_K c z).1 ((mul_eq_zero.1 h1).resolve_left (by positivity))
  have hesc : Escapes ((fc c)^[T] ⁻¹' surface c K 1) ((fc c)^[T] ⁻¹' surf c K t) := by
    rw [hpre, hpre]; exact escapes_green D.mem hIJ (by positivity)
  have hb1 := hγ.piece h0 hsu hu1 hsd hud hm
  have hb2 := hγ.piece h0 hsu hu1 hsd hud hγs
  refine ⟨s, u, d, d', h0, hsu, hu1, hsd, hud, hγs, fun ⟨e1, htr⟩ => ?_, ?_⟩
  · subst e1
    exact hnt rfl (htr.of_subdomain L₁.dom hsub hesc (H''.ringCov d) hb1.isPath)
  · by_contra hM
    have hnt' : b d = b d' → ¬ Trivial (surf c K t) (K (b d)) ((fc c)^[T] ∘ piece γ s u) := fun e1 htr => by
      obtain ⟨e2, htr2⟩ := trivial_of_image (b := b) H' Ls.dom hQ H₁.ringCov D.cyc.compact D.cyc.nonempty hf Ls.eq Ls.maps Ls.fib hb2.isPath e1 htr
      subst e2
      exact hnt rfl (htr2.of_subdomain L₁.dom hsub hesc (H''.ringCov d) hb1.isPath)
    obtain ⟨a, ha⟩ := D.wide.all (b d) (b d') ((fc c)^[T] ∘ piece γ s u) ⟨Ls.image_path hb2.isPath, hnt', not_le.1 hM⟩
    exact hncl a ha

/-- The width of the class `a` in the first surface. -/
abbrev _root_.MLC.Waves.pw (c : ℂ) (K : Fin k → Set ℂ) (P₀ : ℂ → ℂ) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (xs ys : Fin n → ℝ) (a : Fin n) : ℝ≥0∞ := pathWidth (surface c K 1) (K (q a).1) (K (q a).2.1) (arcPath P₀ xs ys a)

lemma no_loops (a : Fin n) : (q a).1 ≠ (q a).2.1 := by
  obtain ⟨z₀, H⟩ := D.exists_holed_one
  exact D.wide.no_loops D.sys H D.rays a

lemma unique {a b : Fin n} (hab : a ≠ b) : ¬ ((q a).1 = (q b).1 ∧ (q a).2.1 = (q b).2.1) ∧ ¬ ((q a).1 = (q b).2.1 ∧ (q a).2.1 = (q b).1) := by
  obtain ⟨z₀, H⟩ := D.exists_holed_one
  exact D.wide.unique D.sys H D.rays hab

/-- **The loss of width in a smaller surface.** Every class of `A` has an end in `B`. -/
theorem loss (t₁ : ℕ) (A : Finset (Fin n)) (B : Finset (Fin k)) (hAB : ∀ a ∈ A, (q a).1 ∈ B ∨ (q a).2.1 ∈ B) :
    ∑ a ∈ A, pw c K P₀ q xs ys a ≤ width {R | ∃ a ∈ A, ∃ (i j : Fin k) (γ : ℝ → ℂ), i ∈ B ∧ Bridge (surf c K t₁) (K i) (K j) γ ∧ SysClass P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) a i j γ ∧ R = γ '' Icc 0 1} +
      ∑ i ∈ B, width (vertical (surface c K 1) (surf c K t₁) (K i)) + n * ENNReal.ofReal classError := by
  classical
  have hs : (0 : ℝ) < (1 / 2) ^ t₁ := by positivity
  obtain ⟨z₀, H⟩ := D.exists_holed_one
  -- the classes, directed from an end in `B`
  set o : Fin n → Prop := fun a => (q a).1 ∈ B with ho
  set f : {a // a ∈ A} → Fin (k + 1) × Fin (k + 1) := fun a => if o a then ((q a).1.succ, (q a).2.1.succ) else ((q a).2.1.succ, (q a).1.succ) with hf
  set δ : {a // a ∈ A} → ℝ → ℂ := fun a => if o a then arcPath P₀ xs ys a else rev (arcPath P₀ xs ys a) with hδ
  have hor : ∀ a : {a // a ∈ A}, ((q a).1 ∈ B ∧ f a = ((q a).1.succ, (q a).2.1.succ) ∧ δ a = arcPath P₀ xs ys a) ∨ ((q a).2.1 ∈ B ∧ f a = ((q a).2.1.succ, (q a).1.succ) ∧ δ a = rev (arcPath P₀ xs ys a)) := fun a => by
    by_cases h : o a
    · exact .inl ⟨h, by simp only [hf, h, ite_true], by simp only [hδ, h, ite_true]⟩
    · exact .inr ⟨(hAB a a.2).resolve_left h, by simp only [hf, h, ite_false], by simp only [hδ, h, ite_false]⟩
  have hK' : ∀ i : Fin k, (withOuter c K 1) i.succ = K i := fun i => rfl
  have hpath := D.frame.path
  have h1 := D.sys.sum_pathWidth_le_union H.pieces.bounded (isOpen_surface (c := c) D.cyc.compact ((1 / 2) ^ t₁)) f δ (fun a => ?_) (fun a => ?_) (fun a => ?_) (fun a => ?_) (fun a b hab => ?_)
  rotate_left
  · -- near the bushes the surfaces are the same
    have key : ∀ i : Fin k, ∃ ε > 0, ∀ y ∈ surface c K 1, infDist y (K i) < ε → y ∈ surf c K t₁ := fun i => by
      obtain ⟨ε, hε, h1⟩ := (D.cyc.compact i).exists_thickening_subset_open (isOpen_lt (continuous_green_function c) continuous_const) (D.sub_level hs i)
      exact ⟨ε, hε, fun y hy hlt => ⟨h1 ((mem_thickening_iff_infDist_lt (D.cyc.nonempty i)).2 hlt), hy.2⟩⟩
    rcases hor a with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    exacts [key _, key _]
  · rcases hor a with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    exacts [⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩, ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩]
  · rcases hor a with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [h, h']
    exacts [hpath a, (hpath a).reverse]
  · have hn := D.no_loops a
    rcases hor a with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    exacts [fun h => absurd (Fin.succ_injective _ h) hn, fun h => absurd (Fin.succ_injective _ h) hn.symm]
  · obtain ⟨u1, u2⟩ := D.unique fun h => hab (Subtype.ext h)
    have hu : f a ≠ f b ∧ f a ≠ (f b).swap := by
      rcases hor a with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rcases hor b with ⟨-, h', -⟩ | ⟨-, h', -⟩ <;> rw [h, h'] <;> refine ⟨fun h3 => ?_, fun h3 => ?_⟩ <;> obtain ⟨h4, h5⟩ := Prod.mk.inj h3 <;> have h4 := Fin.succ_injective _ h4 <;> have h5 := Fin.succ_injective _ h5
      exacts [u1 ⟨h4, h5⟩, u2 ⟨h4, h5⟩, u2 ⟨h4, h5⟩, u1 ⟨h4, h5⟩, u2 ⟨h5, h4⟩, u1 ⟨h5, h4⟩, u1 ⟨h5, h4⟩, u2 ⟨h5, h4⟩]
    exact ⟨fun h => absurd h hu.1, fun h => absurd h hu.2⟩
  have e1 : ∑ a ∈ A, pw c K P₀ q xs ys a = ∑ a, pathWidth (surface c K 1) ((withOuter c K 1) (f a).1) ((withOuter c K 1) (f a).2) (δ a) := by
    rw [← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases hor a with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [h, h']
    · rfl
    · exact (pathWidth_rev ..).symm
  rw [e1]
  refine h1.trans (add_le_add (add_le_add (width_mono ?_) ?_) ?_)
  · rintro R hR
    obtain ⟨a, γ, g1, g2, rfl⟩ := mem_iUnion.1 hR
    rcases hor a with ⟨hB, h, h'⟩ | ⟨hB, h, h'⟩ <;> rw [h] at g1 g2 <;> rw [h'] at g2
    · exact ⟨a, a.2, _, _, γ, hB, g1, .inl ⟨rfl, rfl, g2⟩, rfl⟩
    · exact ⟨a, a.2, _, _, γ, hB, g1, .inr ⟨rfl, rfl, g2⟩, rfl⟩
  · have h2 : (Finset.univ.image fun a => (f a).1) ⊆ B.map (Fin.succEmb k) := fun i hi => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
      rcases hor a with ⟨hB, h, -⟩ | ⟨hB, h, -⟩ <;> rw [h]
      exacts [Finset.mem_map.2 ⟨_, hB, rfl⟩, Finset.mem_map.2 ⟨_, hB, rfl⟩]
    refine (Finset.sum_le_sum_of_subset h2).trans (le_of_eq ?_)
    rw [Finset.sum_map]; rfl
  · gcongr
    have := Finset.card_le_univ A
    rw [Fintype.card_fin] at this
    rwa [Fintype.card_coe]

/-- **The widths of the classes are finite.** -/
theorem width_ne_top (a : Fin n) : pw c K P₀ q xs ys a ≠ ⊤ := by
  obtain ⟨z₀, H⟩ := D.exists_holed_one
  have hn := D.no_loops a
  refine ((H.pathWidth_le D.frame.dom (D.frame.path a) fun h => absurd h hn).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ENNReal.ofReal_lt_top⟩)).ne
  obtain ⟨R, hR⟩ := (H.pieces.bounded.union (isCompact_iUnion H.compact).isBounded).subset_closedBall 0
  refine width_bridges_lt_top (R := R) (H.compact _) (H.compact _) (H.disj _ _ hn) ?_
  rintro _ ⟨γ, hγ, -, rfl⟩
  refine ⟨isPreconnected_Icc.image _ hγ.cont, ?_, ⟨_, ⟨0, by simp, rfl⟩, hγ.first⟩, ⟨_, ⟨1, by simp, rfl⟩, hγ.last⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  refine hR ?_
  rcases eq_or_lt_of_le hx.1 with h1 | h1
  · rw [← h1]; exact .inr (mem_iUnion.2 ⟨_, hγ.first⟩)
  rcases eq_or_lt_of_le hx.2 with h2 | h2
  · rw [h2]; exact .inr (mem_iUnion.2 ⟨_, hγ.last⟩)
  · exact .inl (hγ.maps ⟨h1, h2⟩)

end PrimLevel

end

end MLC.Waves

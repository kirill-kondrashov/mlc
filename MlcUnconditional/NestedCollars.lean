import MlcUnconditional.IterateLifts
import MlcUnconditional.DiscCapacity
import MlcUnconditional.NeighbourWidths

/-!
# The return map of a bush on its half collar

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Half collars are nested". No code of Kurik, no result of Jaswal.

* `Return`: the return map `F = f ^ q` of a bush `B` in a surface `Y` with `F⁻¹ Y ⊆ Y`.
* **`Return.closure_subset`**: let `V` be the disc of the angle `θ < π / 2` around `B`, and `U` the component of `F⁻¹ V` at `0`. Then the closure of `U` is in `V`. So the return map is quadratic-like, and no immersed domains are needed.
-/

open Set Filter Topology Metric Complex MeasureTheory

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

/-- Points whose images under an iterate are near a compact set are near its preimage. -/
lemma near_iter_preimage {c : ℂ} (q : ℕ) : ∀ {C : Set ℂ}, IsCompact C → C.Nonempty → ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ w, infDist ((fc c)^[q] w) C < δ → infDist w ((fc c)^[q] ⁻¹' C) < ε := by
  induction q with
  | zero => exact fun {C} _ _ {ε} hε => ⟨ε, hε, fun w hw => hw⟩
  | succ q ih =>
    intro C hC hCn ε hε
    have hcpt : ∀ n, IsCompact ((fc c)^[n] ⁻¹' C) := fun n => by
      induction n with
      | zero => exact hC
      | succ n ihn => rw [Function.iterate_succ, preimage_comp]; exact MLC.Covering.isCompact_preimage_fc ihn
    have hne : ((fc c)^[q] ⁻¹' C).Nonempty := by
      obtain ⟨y, hy⟩ := hCn
      obtain ⟨z, rfl⟩ := (show Function.Surjective (fc c) from fun w => exists_fc_eq c w).iterate q y
      exact ⟨z, hy⟩
    obtain ⟨δ, hδ, h1⟩ := near_preimage (ω := Homeomorph.refl ℂ) (c := c) (hcpt q) hne hε
    obtain ⟨δ', hδ', h2⟩ := ih hC hCn hδ
    refine ⟨δ', hδ', fun w hw => ?_⟩
    rw [Function.iterate_succ, preimage_comp]
    exact h1 w (h2 (fc c w) (by rwa [← Function.iterate_succ_apply]))

/-- **The return map of a bush.** -/
structure Return (c : ℂ) (q : ℕ) (P₁ : ℂ → ℂ) (Y B : Set ℂ) (l : ℝ) : Prop where
  cov : IsDiscCov P₁ (ball 0 1) Y
  isOpen : IsOpen Y
  conn : IsPreconnected Y
  ring : RingEnd (P₁ ∘ uncayley) Y B l
  gen : IsGen (P₁ ∘ uncayley) l
  pre : ∀ y, (fc c)^[q] y ∈ Y → y ∈ Y
  crit : ∀ j, 1 ≤ j → j ≤ q → (fc c)^[j] 0 ∉ Y
  proper : ∃ y ∈ Y, (fc c)^[q] y ∉ Y
  union : IsOpen (B ∪ Y)
  off : Disjoint B Y
  compact : IsCompact B
  connB : IsPreconnected B
  full : IsPreconnected Bᶜ
  zero : (0 : ℂ) ∈ B
  inj : ∀ z ∈ quad, ∀ w ∈ quad, (P₁ ∘ uncayley) z = (P₁ ∘ uncayley) w → ∃ c : ℝ, 0 < c ∧ w = c * z ∧ ∀ y ∈ upper, (P₁ ∘ uncayley) (c * y) = (P₁ ∘ uncayley) y
  maps : MapsTo (fc c)^[q] B B
  isolated : ∃ O, IsOpen O ∧ B ⊆ O ∧ ∀ y ∈ O, (fc c)^[q] y ∈ B → y ∈ B

namespace Return

variable {c : ℂ} {q : ℕ} {P₁ : ℂ → ℂ} {Y B : Set ℂ} {l θ : ℝ} (D : Return c q P₁ Y B l)
include D

lemma avoid : ∀ j, 1 ≤ j → j ≤ q → ∀ z ∈ upper, (P₁ ∘ uncayley) z ≠ (fc c)^[j] 0 := fun j h1 h2 _ hz e => D.crit j h1 h2 (e ▸ D.cov.halfPlane.2.1 hz)

lemma nonemptyB : B.Nonempty := ⟨0, D.zero⟩

omit D in
lemma continuous_iter : Continuous (fc c)^[q] := (continuous_fc' c).iterate q

/-- Images of open sets under a lift are open. -/
lemma isOpen_lift {S : ℂ → ℂ} (hS : DifferentiableOn ℂ S upper) (e : ∀ z ∈ upper, (fc c)^[q] (S z) = (P₁ ∘ uncayley) z) {U : Set ℂ} (hU : IsOpen U) (hUu : U ⊆ upper) : IsOpen (S '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := ((hS.analyticOnNhd isOpen_upper) z (hUu hz)).hasStrictDerivAt
  have h2 : deriv S z ≠ 0 := fun h0 => by
    have h3 : HasDerivAt ((fc c)^[q] ∘ S) (deriv (fc c)^[q] (S z) * deriv S z) z := ((differentiable_fc c).iterate q (S z)).hasDerivAt.comp z h1.hasDerivAt
    have h4 : (fc c)^[q] ∘ S =ᶠ[𝓝 z] P₁ ∘ uncayley := by filter_upwards [isOpen_upper.mem_nhds (hUu hz)] with w hw using e w hw
    have h5 := (h3.congr_of_eventuallyEq h4.symm).deriv
    rw [h0, mul_zero] at h5
    exact D.cov.halfPlane.2.2.1 z (hUu hz) h5
  rw [← h1.map_nhds_eq h2]
  exact image_mem_map (hU.mem_nhds hz)

/-- Points of the half collar with the same image have the same argument. -/
lemma arg_eq (hθ : θ ≤ Real.pi / 2) {z w : ℂ} (hz : z ∈ low θ) (hw : w ∈ low θ) (h : (P₁ ∘ uncayley) z = (P₁ ∘ uncayley) w) : arg z = arg w := by
  have hql : quad = low (Real.pi / 2) := quad_eq
  obtain ⟨a, ha, e, -⟩ := D.inj z (hql ▸ low_mono hθ hz) w (hql ▸ low_mono hθ hw) h
  rw [e, arg_real_mul _ ha]

/-- **The images of the collar under two lifts are equal or disjoint.** -/
lemma lift_off (hθ : θ ≤ Real.pi / 2) {S : ℂ → ℂ} (hS : DifferentiableOn ℂ S upper) (e : ∀ z ∈ upper, (fc c)^[q] (S z) = (P₁ ∘ uncayley) z) {y : ℂ} (hy : (fc c)^[q] y ∈ (P₁ ∘ uncayley) '' low θ) (hyS : y ∉ S '' low θ) :
    ∃ N, IsOpen N ∧ y ∈ N ∧ MapsTo (fc c)^[q] N ((P₁ ∘ uncayley) '' low θ) ∧ Disjoint N (S '' low θ) := by
  have hql : quad = low (Real.pi / 2) := quad_eq
  obtain ⟨a, ha, hay⟩ := hy
  obtain ⟨S', s1, s2, s3⟩ := exists_iter_lift q D.cov.halfPlane.1 D.avoid ha.1 hay.symm
  refine ⟨S' '' low θ, D.isOpen_lift s1 s2 (isOpen_low' θ) fun z hz => hz.1, ⟨a, ha, s3⟩, ?_, disjoint_left.2 ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (s2 z hz.1).symm⟩
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have h1 : (P₁ ∘ uncayley) w = (P₁ ∘ uncayley) z := by rw [← e w hw.1, ← s2 z hz.1, hwz]
    obtain ⟨b, hb, e1, e2⟩ := D.inj w (hql ▸ low_mono hθ hw) z (hql ▸ low_mono hθ hz) h1
    -- the lifts `S` and `S' (b ·)` agree
    have hd : DifferentiableOn ℂ (fun u => S' (b * u)) upper := s1.comp (by fun_prop) fun u hu => dil_mem hb hu
    have h2 := iter_lift_unique (S' := fun u => S' (b * u)) D.avoid hS hd e (fun u hu => by rw [s2 _ (dil_mem hb hu)]; exact e2 u hu) hw.1 (by rw [hwz, e1])
    have hb' : ((b⁻¹ : ℝ) : ℂ) * a ∈ low θ := dil_low (inv_pos.2 hb) ha
    refine hyS ⟨_, hb', ?_⟩
    have h3 := h2 hb'.1
    dsimp only at h3
    rw [h3, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hb.ne', ofReal_one, one_mul, s3]

/-- The points over the collar that are not in the image are in an open set off the image. -/
lemma exists_open_off (hθ : θ ≤ Real.pi / 2) {S : ℂ → ℂ} (hS : DifferentiableOn ℂ S upper) (e : ∀ z ∈ upper, (fc c)^[q] (S z) = (P₁ ∘ uncayley) z) :
    ∃ W, IsOpen W ∧ Disjoint (S '' low θ) W ∧ ∀ y, (fc c)^[q] y ∈ (P₁ ∘ uncayley) '' low θ → y ∉ S '' low θ → y ∈ W := by
  refine ⟨⋃₀ {N | IsOpen N ∧ Disjoint N (S '' low θ)}, isOpen_sUnion fun N hN => hN.1, disjoint_sUnion_right.2 fun N hN => hN.2.symm, fun y h1 h2 => ?_⟩
  obtain ⟨N, n1, n2, -, n4⟩ := D.lift_off hθ hS e h1 h2
  exact ⟨N, ⟨n1, n4⟩, n2⟩

/-- **A lift that covers a punctured neighbourhood of the bush.** -/
theorem exists_lift_around (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 2) : ∃ S : ℂ → ℂ, DifferentiableOn ℂ S upper ∧ (∀ z ∈ upper, (fc c)^[q] (S z) = (P₁ ∘ uncayley) z) ∧ ∃ O, IsOpen O ∧ B ⊆ O ∧ O \ B ⊆ S '' low θ := by
  have hBn := D.nonemptyB
  have hRm : MapsTo (P₁ ∘ uncayley) upper Y := D.cov.halfPlane.2.1
  have hVo : IsOpen (bushDisc (P₁ ∘ uncayley) B θ) := isOpen_bushDisc D.cov D.ring D.union hθ0
  obtain ⟨O₁, o1, o2, o3⟩ := D.isolated
  -- a simply connected neighbourhood of the bush
  obtain ⟨δ, hδ, hO⟩ := MLC.Foundations.Thick.exists_filledHull_subset D.compact D.full (o1.inter (hVo.preimage (continuous_iter (c := c) (q := q)))) (fun x hx => ⟨o2 hx, .inl (D.maps hx)⟩)
  have hTo : IsOpen (thickening δ B) := isOpen_thickening
  have hTb : Bornology.IsBounded (thickening δ B) := D.compact.isBounded.thickening
  have hTc : IsConnected (thickening δ B) := by
    have e : thickening δ B = MLC.Foundations.Thick.thick B (fun _ => 1) δ := by
      ext z; simp [MLC.Foundations.Thick.thick, mem_thickening_iff, dist_eq_norm]
    rw [e]; exact MLC.Foundations.Thick.isConnected_thick ⟨hBn, D.connB⟩ (fun _ => one_pos) hδ
  have hTO : thickening δ B ⊆ TauCeti.filledHull (thickening δ B) := TauCeti.subset_filledHull
  have hOo : IsOpen (TauCeti.filledHull (thickening δ B)) := MLC.Foundations.Thick.isOpen_filledHull hTo hTb
  have hOp := (MLC.Foundations.Thick.isConnected_filledHull hTo hTb hTc).isPreconnected
  generalize TauCeti.filledHull (thickening δ B) = O at hO hTO hOo hOp
  have hBO : B ⊆ O := (self_subset_thickening hδ B).trans hTO
  have hOc : IsPreconnected (O \ B) := by
    have e : O \ B = (Oᶜ ∪ B)ᶜ := by ext z; simp
    rw [e]
    exact MLC.Plane.isPreconnected_compl_union hOo.isClosed_compl D.compact.isClosed (disjoint_left.2 fun z hz hz' => hz (hBO hz')) (by rw [compl_compl]; exact hOp) D.full
  have hOW : ∀ y ∈ O \ B, (fc c)^[q] y ∈ (P₁ ∘ uncayley) '' low θ := fun y hy => by
    rcases (hO hy.1).2 with h | h
    · exact absurd (o3 y (hO hy.1).1 h) hy.2
    · exact h
  -- the lift at a point close to the bush
  obtain ⟨θ₁, hθ₁, h1⟩ := exists_low_near D.ring hδ
  obtain ⟨z₁, hz₁, hza₁⟩ := low_nonempty hθ₁
  have hy₀ : (P₁ ∘ uncayley) z₁ ∈ O \ B := ⟨hTO ((mem_thickening_iff_infDist_lt hBn).2 (h1 z₁ hz₁ hza₁)), fun h => disjoint_left.1 D.off h (hRm hz₁)⟩
  obtain ⟨a, ha, hay⟩ := hOW _ hy₀
  obtain ⟨S, s1, s2, s3⟩ := exists_iter_lift q D.cov.halfPlane.1 D.avoid ha.1 hay.symm
  obtain ⟨W, w1, w2, w3⟩ := D.exists_open_off hθ s1 s2
  refine ⟨S, s1, s2, O, hOo, hBO, hOc.subset_left_of_subset_union (D.isOpen_lift s1 s2 (isOpen_low' θ) fun z hz => hz.1) w1 w2 (fun y hy => ?_) ⟨_, hy₀, a, ha, s3⟩⟩
  by_cases h : y ∈ S '' low θ
  · exact .inl h
  · exact .inr (w3 y (hOW y hy) h)

/-- The preimage of the bush is the bush and a compact set away from it. -/
lemma exists_rest : ∃ B₂, IsCompact B₂ ∧ (fc c)^[q] ⁻¹' B ⊆ B ∪ B₂ ∧ Disjoint B B₂ := by
  obtain ⟨O₁, o1, o2, o3⟩ := D.isolated
  have hFq : ∀ n, IsCompact ((fc c)^[n] ⁻¹' B) := fun n => by
    induction n with
    | zero => exact D.compact
    | succ n ihn => rw [Function.iterate_succ, preimage_comp]; exact MLC.Covering.isCompact_preimage_fc ihn
  refine ⟨(fc c)^[q] ⁻¹' B \ O₁, (hFq q).diff o1, fun y hy => ?_, disjoint_left.2 fun x hx hx' => hx'.2 (o2 hx)⟩
  by_cases h : y ∈ O₁
  · exact .inl (o3 y h hy)
  · exact .inr ⟨hy, h⟩

/-- The images of small collars are near the bush or near the rest of its preimage. -/
lemma lift_near_two {S : ℂ → ℂ} (s2 : ∀ z ∈ upper, (fc c)^[q] (S z) = (P₁ ∘ uncayley) z) {B₂ : Set ℂ} (hsplit : (fc c)^[q] ⁻¹' B ⊆ B ∪ B₂) {r : ℝ} (hr : 0 < r) : ∃ θ₂ > 0, S '' low θ₂ ⊆ thickening r B ∪ thickening r B₂ := by
  obtain ⟨η, hη, h2⟩ := near_iter_preimage (c := c) q D.compact D.nonemptyB hr
  obtain ⟨θ₂, hθ₂, h3⟩ := exists_low_near D.ring hη
  refine ⟨θ₂, hθ₂, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h5 := h2 (S z) (by rw [s2 z hz.1]; exact h3 z hz.1 hz.2)
  have hne : ((fc c)^[q] ⁻¹' B).Nonempty := ⟨0, D.maps D.zero⟩
  obtain ⟨y, hy, hyz⟩ := (infDist_lt_iff hne).1 h5
  rcases hsplit hy with h | h
  · exact .inl (mem_thickening_iff.2 ⟨y, h, hyz⟩)
  · exact .inr (mem_thickening_iff.2 ⟨y, h, hyz⟩)

/-- Every small collar has a point whose image is near the bush. -/
lemma exists_near_point (hθ : θ ≤ Real.pi / 2) {S : ℂ → ℂ} (s2 : ∀ z ∈ upper, (fc c)^[q] (S z) = (P₁ ∘ uncayley) z) {O : Set ℂ} (hOo : IsOpen O) (hBO : B ⊆ O) (hOS : O \ B ⊆ S '' low θ) {r θ₃ : ℝ} (hr : 0 < r) (hθ₃ : 0 < θ₃) (hθ₃θ : θ₃ ≤ θ) :
    ∃ z ∈ low θ₃, infDist (S z) B < r := by
  have hBn := D.nonemptyB
  have hRm : MapsTo (P₁ ∘ uncayley) upper Y := D.cov.halfPlane.2.1
  have hFc : Continuous (fc c)^[q] := continuous_iter
  have hFm : MapsTo (fc c)^[q] B B := D.maps
  generalize (fc c)^[q] = F at hFc hFm s2
  obtain ⟨δ, hδ, hδO⟩ := D.compact.exists_thickening_subset_open hOo hBO
  obtain ⟨ε₁, hε₁, h5⟩ := D.ring.near θ₃ hθ₃
  have hop : IsOpen (F ⁻¹' thickening ε₁ B) := isOpen_thickening.preimage hFc
  obtain ⟨ρ, hρ, h6⟩ := D.compact.exists_thickening_subset_open hop fun x hx => self_subset_thickening hε₁ _ (hFm hx)
  obtain ⟨θ₄, hθ₄, h7⟩ := exists_low_near D.ring (lt_min hρ (lt_min hδ hr))
  obtain ⟨u, hu, hua⟩ := low_nonempty hθ₄
  have h8 := h7 u hu hua
  have a1 : infDist ((P₁ ∘ uncayley) u) B < ρ := h8.trans_le (min_le_left _ _)
  have a2 : infDist ((P₁ ∘ uncayley) u) B < δ := h8.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a3 : infDist ((P₁ ∘ uncayley) u) B < r := h8.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hyB : (P₁ ∘ uncayley) u ∉ B := fun h => disjoint_left.1 D.off h (hRm hu)
  obtain ⟨z, hz, hzu⟩ := hOS ⟨hδO ((mem_thickening_iff_infDist_lt hBn).2 a2), hyB⟩
  refine ⟨z, ?_, by rw [hzu]; exact a3⟩
  have h9 : infDist ((P₁ ∘ uncayley) z) B < ε₁ := by
    rw [← s2 z hz.1, hzu]
    exact (mem_thickening_iff_infDist_lt hBn).1 (h6 ((mem_thickening_iff_infDist_lt hBn).2 a1))
  obtain ⟨w, hw, hwa, hwe⟩ := h5 _ (hRm hz.1) h9
  exact ⟨hz.1, by rw [D.arg_eq hθ hz ⟨hw, hwa.trans_le hθ₃θ⟩ hwe.symm]; exact hwa⟩

/-- **The lift goes to the bush** near the positive half line. -/
theorem lift_near (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 2) {S : ℂ → ℂ} (s1 : DifferentiableOn ℂ S upper) (s2 : ∀ z ∈ upper, (fc c)^[q] (S z) = (P₁ ∘ uncayley) z) {O : Set ℂ} (hOo : IsOpen O) (hBO : B ⊆ O) (hOS : O \ B ⊆ S '' low θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ' > 0, ∀ z ∈ upper, arg z < θ' → infDist (S z) B < ε := by
  have hBn := D.nonemptyB
  obtain ⟨B₂, hB₂c, hsplit, hdB⟩ := D.exists_rest
  obtain ⟨r, hr, hdis⟩ := hdB.exists_thickenings D.compact hB₂c.isClosed
  obtain ⟨r', hr'0, hr'ε, hr'r⟩ : ∃ r' > 0, r' ≤ ε ∧ r' ≤ r := ⟨min ε r, lt_min hε hr, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨θ₂, hθ₂, h4⟩ := D.lift_near_two s2 hsplit hr'0
  obtain ⟨θ₃, hθ₃0, hθ₃2, hθ₃θ⟩ : ∃ θ₃ > 0, θ₃ ≤ θ₂ ∧ θ₃ ≤ θ := ⟨min θ₂ θ, lt_min hθ₂ hθ0, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨z, hz, hzr⟩ := D.exists_near_point hθ s2 hOo hBO hOS hr'0 hθ₃0 hθ₃θ
  have hconn : IsPreconnected (S '' low θ₃) := low_preconnected.image _ (s1.continuousOn.mono fun z hz => hz.1)
  have hdis' : Disjoint (thickening r' B) (thickening r' B₂) := hdis.mono (thickening_mono hr'r _) (thickening_mono hr'r _)
  have h9 := hconn.subset_left_of_subset_union isOpen_thickening isOpen_thickening hdis' ((image_mono (low_mono hθ₃2)).trans h4) ⟨S z, ⟨z, hz, rfl⟩, (mem_thickening_iff_infDist_lt hBn).2 hzr⟩
  exact ⟨θ₃, hθ₃0, fun w hw hwa => ((mem_thickening_iff_infDist_lt hBn).1 (h9 ⟨w, ⟨hw, hwa⟩, rfl⟩)).trans_le hr'ε⟩

/-- **The lift is in a smaller collar.** -/
theorem lift_smaller (hθ0 : 0 < θ) (hθ : θ < Real.pi) {S : ℂ → ℂ} (s1 : DifferentiableOn ℂ S upper) (s2 : ∀ z ∈ upper, (fc c)^[q] (S z) = (P₁ ∘ uncayley) z) (hnear : ∀ ε > 0, ∃ θ' > 0, ∀ z ∈ upper, arg z < θ' → infDist (S z) B < ε) :
    ∃ θ' < θ, ∀ z ∈ low θ, S z ∈ (P₁ ∘ uncayley) '' {w | w ∈ upper ∧ arg w ≤ θ'} := by
  have hRm : MapsTo (P₁ ∘ uncayley) upper Y := D.cov.halfPlane.2.1
  have hSm : MapsTo S upper Y := fun z hz => D.pre _ (by rw [s2 z hz]; exact hRm hz)
  obtain ⟨lam, hlam, hSl⟩ := exists_lift_period D.avoid D.ring.one_lt D.ring.dil s1 s2
  obtain ⟨J, i1, i2, i3, i5, n, he⟩ := exists_collar_lift D.cov D.isOpen D.conn D.ring D.gen s1 hSm hlam hSl hnear
  have hlam0 : 0 < lam := one_pos.trans hlam
  -- the lift is not a dilation
  have hno : ¬ ∃ τ : ℝ, 0 < τ ∧ ∀ z ∈ upper, J z = τ * z := by
    rintro ⟨τ, hτ, hJ⟩
    obtain ⟨y, hy, hyF⟩ := D.proper
    obtain ⟨b, hb, hbe⟩ := D.cov.surjOn D.isOpen D.conn ⟨0, mem_ball_self one_pos⟩ hy
    have hC := bijOn_cayley (ζ₁ := 1) norm_one
    have hw : cayley 1 b ∈ upper := hC.mapsTo hb
    have hw' : ((τ⁻¹ : ℝ) : ℂ) * cayley 1 b ∈ upper := dil_mem (inv_pos.2 hτ) hw
    have h1 : S (((τ⁻¹ : ℝ) : ℂ) * cayley 1 b) = y := by
      rw [← i3 _ hw', hJ _ hw', ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hτ.ne', ofReal_one, one_mul]
      show P₁ (uncayley (cayley 1 b)) = y
      rw [uncayley_cayley hb, hbe]
    exact hyF (by rw [← h1, s2 _ hw']; exact hRm hw')
  have hlt := fun {z : ℂ} (hz : z ∈ upper) => arg_lt_of_lift i1 i2 i5 hno hz
  -- the argument is invariant
  have hμ : 0 < l ^ n := zpow_pos (one_pos.trans D.ring.one_lt) n
  have hinv1 : ∀ z ∈ upper, arg (J (lam * z)) = arg (J z) := fun z hz => by rw [he z hz, arg_real_mul _ hμ]
  have hinv : ∀ k : ℤ, ∀ z ∈ upper, arg (J (((lam ^ k : ℝ) : ℂ) * z)) = arg (J z) := fun k => by
    induction k using Int.induction_on with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      have e : ((lam ^ ((k : ℤ) + 1) : ℝ) : ℂ) * z = lam * (((lam ^ (k : ℤ) : ℝ) : ℂ) * z) := by rw [zpow_add_one₀ hlam0.ne']; push_cast; ring
      rw [e, hinv1 _ (dil_mem (zpow_pos hlam0 _) hz), ih z hz]
    | pred k ih =>
      intro z hz
      have e : ((lam ^ (-(k : ℤ)) : ℝ) : ℂ) * z = lam * (((lam ^ (-(k : ℤ) - 1) : ℝ) : ℂ) * z) := by
        rw [← mul_assoc, ← ofReal_mul, ← zpow_one_add₀ hlam0.ne']; congr 3; ring
      rw [← ih z hz, e, hinv1 _ (dil_mem (zpow_pos hlam0 _) hz)]
  -- the largest argument on a compact part
  set N : Set ℂ := (fun p : ℝ × ℝ => rayPt p.1 p.2) '' (Icc 1 lam ×ˢ Icc (θ / 2) θ) with hN
  have hNu : N ⊆ upper := by
    rintro _ ⟨p, hp, rfl⟩; exact rayPt_mem (one_pos.trans_le hp.1.1) ⟨by linarith [hp.2.1], hp.2.2.trans_lt hθ⟩
  have hNc : IsCompact N := (isCompact_Icc.prod isCompact_Icc).image (by unfold rayPt; fun_prop)
  have hNn : N.Nonempty := ⟨_, (1, θ), ⟨⟨le_rfl, hlam.le⟩, by linarith, le_rfl⟩, rfl⟩
  have hNθ : ∀ z ∈ N, arg z ≤ θ := by
    rintro _ ⟨p, hp, rfl⟩
    show arg (rayPt p.1 p.2) ≤ θ
    rw [arg_rayPt (one_pos.trans_le hp.1.1) ⟨by linarith [hp.2.1], hp.2.2.trans_lt hθ⟩]; exact hp.2.2
  have hac : ContinuousOn (fun z => arg (J z)) N := fun z hz => by
    have h1 : ContinuousAt J z := (i1.differentiableAt (isOpen_upper.mem_nhds (hNu hz))).continuousAt
    exact ((continuousAt_arg (upper_subset_slit (i2 (hNu hz)))).comp h1).continuousWithinAt
  obtain ⟨z₀, hz₀, hmax⟩ := hNc.exists_isMaxOn hNn hac
  refine ⟨max (θ / 2) (arg (J z₀)), max_lt (by linarith) ((hlt (hNu hz₀)).trans_le (hNθ z₀ hz₀)), fun z hz => ⟨J z, ⟨i2 hz.1, ?_⟩, i3 z hz.1⟩⟩
  rcases lt_or_ge (arg z) (θ / 2) with h | h
  · exact ((hlt hz.1).le.trans h.le).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (slitPlane_ne_zero (upper_subset_slit hz.1))
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hz0 hlam
    have hlk : 0 < lam ^ k := zpow_pos hlam0 k
    rw [← hinv (-k) z hz.1]
    refine hmax ⟨(lam ^ (-k) * ‖z‖, arg z), ⟨⟨?_, ?_⟩, h, hz.2.le⟩, ?_⟩
    · show 1 ≤ lam ^ (-k) * ‖z‖
      rw [zpow_neg, inv_mul_eq_div, le_div_iff₀ hlk, one_mul]; exact hk1
    · show lam ^ (-k) * ‖z‖ ≤ lam
      rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ hlk]
      rw [zpow_add_one₀ hlam0.ne'] at hk2; linarith
    · show rayPt (lam ^ (-k) * ‖z‖) (arg z) = _
      have e := rayPt_norm_arg z
      nth_rw 3 [← e]
      rw [rayPt, rayPt]; push_cast; ring

/-- **Half collars are nested.** -/
theorem closure_subset (hθ0 : 0 < θ) (hθ : θ ≤ Real.pi / 2) : closure (connectedComponentIn ((fc c)^[q] ⁻¹' bushDisc (P₁ ∘ uncayley) B θ) 0) ⊆ bushDisc (P₁ ∘ uncayley) B θ := by
  have hpi := Real.pi_pos
  have hBn := D.nonemptyB
  have hRm : MapsTo (P₁ ∘ uncayley) upper Y := D.cov.halfPlane.2.1
  obtain ⟨S, s1, s2, O, hOo, hBO, hOS⟩ := D.exists_lift_around hθ0 hθ
  have hnear := fun ε (hε : 0 < ε) => D.lift_near hθ0 hθ s1 s2 hOo hBO hOS hε
  obtain ⟨θ', hθ', hsm⟩ := D.lift_smaller hθ0 (by linarith) s1 s2 hnear
  have hSo : IsOpen (S '' low θ) := D.isOpen_lift s1 s2 (isOpen_low' θ) fun z hz => hz.1
  have hUo : IsOpen (B ∪ S '' low θ) := by
    have e : B ∪ S '' low θ = O ∪ S '' low θ := by
      refine Subset.antisymm (union_subset_union_left _ hBO) (union_subset (fun y hy => ?_) subset_union_right)
      by_cases h : y ∈ B
      · exact .inl h
      · exact .inr (hOS ⟨hy, h⟩)
    rw [e]; exact hOo.union hSo
  -- the other points of the preimage
  have hoff : ∀ y, (fc c)^[q] y ∈ bushDisc (P₁ ∘ uncayley) B θ → y ∉ B ∪ S '' low θ → ∃ N, IsOpen N ∧ y ∈ N ∧ Disjoint (B ∪ S '' low θ) N := by
    intro y hy hyU
    have hyB : y ∉ B := fun h => hyU (.inl h)
    have hd : 0 < infDist y B := (D.compact.isClosed.notMem_iff_infDist_pos hBn).1 hyB
    rcases hy with hy | hy
    · obtain ⟨θ₂, hθ₂, h1⟩ := hnear _ (half_pos hd)
      obtain ⟨ε₁, hε₁, h2⟩ := D.ring.near (min θ₂ θ) (lt_min hθ₂ hθ0)
      refine ⟨{w | infDist ((fc c)^[q] w) B < ε₁} ∩ {w | infDist y B / 2 < infDist w B}, (isOpen_lt ((continuous_infDist_pt B).comp (continuous_iter (c := c) (q := q))) continuous_const).inter (isOpen_lt continuous_const (continuous_infDist_pt B)), ⟨?_, by show infDist y B / 2 < infDist y B; linarith⟩, disjoint_left.2 ?_⟩
      · show infDist ((fc c)^[q] y) B < ε₁
        rw [infDist_zero_of_mem hy]; exact hε₁
      · rintro w (hw | ⟨z, hz, rfl⟩) ⟨h3, h4⟩
        · have h4 : infDist y B / 2 < infDist w B := h4
          rw [infDist_zero_of_mem hw] at h4; linarith
        · have h3 : infDist ((fc c)^[q] (S z)) B < ε₁ := h3
          rw [s2 z hz.1] at h3
          obtain ⟨v, hv, hva, hve⟩ := h2 _ (hRm hz.1) h3
          have h5 := D.arg_eq hθ hz ⟨hv, hva.trans_le (min_le_right _ _)⟩ hve.symm
          have h6 := h1 z hz.1 (by rw [h5]; exact hva.trans_le (min_le_left _ _))
          have h4 : infDist y B / 2 < infDist (S z) B := h4
          linarith
    · obtain ⟨W, w1, w2, w3⟩ := D.exists_open_off hθ s1 s2
      refine ⟨W ∩ Bᶜ, w1.inter D.compact.isClosed.isOpen_compl, ⟨w3 y hy fun h => hyU (.inr h), hyB⟩, disjoint_left.2 ?_⟩
      rintro w (hw | hw) ⟨h1, h2⟩
      · exact h2 hw
      · exact disjoint_left.1 w2 hw h1
  have hsub : connectedComponentIn ((fc c)^[q] ⁻¹' bushDisc (P₁ ∘ uncayley) B θ) 0 ⊆ B ∪ S '' low θ := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo (isOpen_sUnion (s := {N | IsOpen N ∧ Disjoint (B ∪ S '' low θ) N}) fun N hN => hN.1) (disjoint_sUnion_right.2 fun N hN => hN.2) (fun y hy => ?_) ⟨0, mem_connectedComponentIn (show (fc c)^[q] 0 ∈ bushDisc (P₁ ∘ uncayley) B θ from .inl (D.maps D.zero)), .inl D.zero⟩
    by_cases h : y ∈ B ∪ S '' low θ
    · exact .inl h
    · obtain ⟨N, n1, n2, n3⟩ := hoff y (connectedComponentIn_subset ((fc c)^[q] ⁻¹' bushDisc (P₁ ∘ uncayley) B θ) 0 hy) h
      exact .inr ⟨N, ⟨n1, n3⟩, n2⟩
  have hcl := isClosed_sector_image D.cov D.ring D.compact hBn (β := θ') (by linarith)
  refine (closure_minimal (hsub.trans (union_subset_union_right _ ?_)) hcl).trans (union_subset_union_right _ (image_mono fun z hz => ⟨hz.1, hz.2.trans_lt hθ'⟩))
  rintro _ ⟨z, hz, rfl⟩; exact hsm z hz

end Return

end

end MLC.Waves

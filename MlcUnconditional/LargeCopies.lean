import MlcUnconditional.FrameTimes

/-!
# Only finitely many prime copies are large

**`finite_large`**: for every `δ > 0` only finitely many prime copies, primitive or satellite, have diameter `≥ δ`. **`shrinks_of_fast_levels`**: so there is a function `Q` such that a nest shrinks if for every
`k` it has a level whose period is at least `Q (the levels before) k`; the types of the levels are arbitrary. There is no hypothesis, and no estimate of the size of the copies is used.

The proof. If infinitely many copies are large, they accumulate on a continuum `A` in the intersection of a nest (`accumulation_at`), and `M` is not locally connected at a point `c ∈ A`. At `c` there is a frame
(`exists_frame`), whatever the types of the levels of the nest are. For the primitive copies near `c` it gives times with a bounded number of critical returns (`Frame.exists_time`), so parameter domains that do not
meet the continuum near `c`, and separating functions with one bound for the energy. So the copies cannot be large. The satellite copies of period `q` have diameter at most `9/q`.

That the decorations of a copy shrink is Dudko's theorem (arXiv:1004.0633). The two cases of the time, and the use of a second renormalization, are from there; the parameter plane is reached here by energy and not by
holomorphic motions, and the second graph is found by rays that separate `0` from its orbit.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

open Quadratic Dictionary MLC.Bridge MLC.LitRen

noncomputable section

/-! ## Separating functions at one point -/

/-- **Separating functions near `c`**: they are `1` on the copy near `c`, and `0` on the connected parts of `A` at `c` that are near `c`; one bound for the energy. -/
def SeparatedAt (S : Set T.P) (A : Set M) (c : M) : Prop :=
  ∃ s > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ V ∈ 𝓝 c, ∃ J : Set T.P, J.Finite ∧ ∀ i ∈ S, i ∉ J → (T.copy [i] ∩ V).Nonempty → ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧
    (∀ x ∈ T.copy [i], dist x c < s → u x = 1) ∧ (∀ C' ⊆ A, IsPreconnected C' → c ∈ C' → (∀ x ∈ C', dist x c < s) → ∀ x ∈ C', u x = 0) ∧ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤ C

/-- Two families that cover all but finitely many copies near `c`. -/
lemma SeparatedAt.of_cover {S S₁ S₂ : Set T.P} {A : Set M} {c : M} (h₁ : SeparatedAt S₁ A c) (h₂ : SeparatedAt S₂ A c) {J₀ : Set T.P} (hJ₀ : J₀.Finite) {V₀ : Set M} (hV₀ : V₀ ∈ 𝓝 c)
    (h : ∀ i ∈ S, i ∉ J₀ → (T.copy [i] ∩ V₀).Nonempty → i ∈ S₁ ∨ i ∈ S₂) : SeparatedAt S A c := by
  obtain ⟨s₁, hs₁, C₁, hC₁, V₁, hV₁, J₁, hJ₁, h₁⟩ := h₁
  obtain ⟨s₂, hs₂, C₂, hC₂, V₂, hV₂, J₂, hJ₂, h₂⟩ := h₂
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, C₁ + C₂, ENNReal.add_ne_top.2 ⟨hC₁, hC₂⟩, V₀ ∩ (V₁ ∩ V₂), inter_mem hV₀ (inter_mem hV₁ hV₂), J₀ ∪ (J₁ ∪ J₂), hJ₀.union (hJ₁.union hJ₂), fun i hi hiJ hne => ?_⟩
  simp only [mem_union, not_or] at hiJ
  rcases h i hi hiJ.1 (hne.mono (inter_subset_inter_right _ inter_subset_left)) with hi | hi
  · obtain ⟨u, u1, u2, u3, u4⟩ := h₁ i hi hiJ.2.1 (hne.mono (inter_subset_inter_right _ (inter_subset_right.trans inter_subset_left)))
    exact ⟨u, u1, fun x hx hxs => u2 x hx (hxs.trans_le (min_le_left _ _)), fun C' h1 h2 h3 h4 => u3 C' h1 h2 h3 fun x hx => (h4 x hx).trans_le (min_le_left _ _), u4.trans le_self_add⟩
  · obtain ⟨u, u1, u2, u3, u4⟩ := h₂ i hi hiJ.2.2 (hne.mono (inter_subset_inter_right _ (inter_subset_right.trans inter_subset_right)))
    exact ⟨u, u1, fun x hx hxs => u2 x hx (hxs.trans_le (min_le_right _ _)), fun C' h1 h2 h3 h4 => u3 C' h1 h2 h3 fun x hx => (h4 x hx).trans_le (min_le_right _ _), u4.trans le_add_self⟩

/-- **Separated copies near `c` are small.** -/
theorem SeparatedAt.not_accumulate {S : Set T.P} {A : Set M} {c : M} (hS : SeparatedAt S A c) {δ : ℝ} (hδ : 0 < δ) (hAcl : IsClosed A) (hAc : IsPreconnected A) (hAd : δ ≤ diam A) (hc : c ∈ A)
    (hacc : ∀ V ∈ 𝓝 c, ∀ J : Set T.P, J.Finite → ∃ i ∈ S, i ∉ J ∧ δ ≤ diam (T.copy [i]) ∧ (T.copy [i] ∩ V).Nonempty) : False := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨s, hs, C, hC, V, hV, J, hJ, hsep⟩ := hS
  set b := min (s / 2) (δ / 3) with hb
  have hb0 : 0 < b := lt_min (by linarith) (by linarith)
  set a := b * Real.exp (-(2 * π * (C.toReal + 1))) with ha
  have ha0 : 0 < a := by positivity
  have hab : a < b := by
    rw [ha]; refine mul_lt_of_lt_one_right hb0 ((Real.exp_lt_exp.2 ?_).trans_eq Real.exp_zero)
    have := Real.pi_pos; have := ENNReal.toReal_nonneg (a := C); nlinarith
  obtain ⟨i, hi, hiJ, hid, p, hp, hpV⟩ := hacc (V ∩ ball c a) (inter_mem hV (ball_mem_nhds c ha0)) J hJ
  obtain ⟨u, hu, u1, u0, hE⟩ := hsep i hi hiJ ⟨p, hp, hpV.1⟩
  have hbs : b < s := (min_le_left _ _).trans_lt (by linarith)
  have hrange : ∀ r ∈ Ioo a b, r < s ∧ 2 * r < δ := fun r hr => ⟨hr.2.trans hbs, by have := hr.2.trans_le (min_le_right (s / 2) (δ / 3)); linarith⟩
  -- a continuum of `A` from `c` to the circle of radius `b`
  obtain ⟨y, hyA, hyd⟩ : ∃ y ∈ A, b ≤ dist y c := by
    by_contra hcon
    push Not at hcon
    have h1 : diam A ≤ 2 * b := diam_le_of_subset_closedBall hb0.le fun y hy => mem_closedBall.2 (hcon y hy).le
    have := min_le_right (s / 2) (δ / 3); linarith
  obtain ⟨K, hKA, -, hKc, hcK, hKb, z, hzK, hzb⟩ := Crossing.bump (hAcl.isCompact.image continuous_subtype_val) (hAc.image _ continuous_subtype_val.continuousOn)
    (u := fun z : ℂ => dist z c) (by fun_prop) ⟨c, hc, rfl⟩ ⟨y, hyA, rfl⟩ (ρ := b) (by simp only [dist_self]; exact hb0.le) (by exact hyd)
  set C' : Set M := Subtype.val ⁻¹' K with hC'
  have hKM : K ⊆ range (Subtype.val : M → ℂ) := fun w hw => by obtain ⟨w', -, e⟩ := hKA hw; exact ⟨w', e⟩
  have hC'A : C' ⊆ A := fun w hw => by obtain ⟨w', h1, e⟩ := hKA hw; rwa [← Subtype.ext e]
  have hC'c : IsPreconnected C' := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset hKM]; exact hKc
  have hzero := u0 C' hC'A hC'c hcK fun x hx => (hKb _ hx).trans_lt hbs
  have h1 := log_le_energy hu ha0 hab (c := (c : ℂ))
    (fun r hr => by
      obtain ⟨q, hq, hqr⟩ := exists_dist_eq (isPreconnected_copy [i]) hp (mem_ball.1 hpV.2).le hr.1 (hrange r hr).2 hid
      exact ⟨q, hqr, u1 q hq (hqr.trans_lt (hrange r hr).1)⟩)
    fun r hr => by
      obtain ⟨q, hq, hqr⟩ := hKc.intermediate_value hcK hzK (f := fun z : ℂ => dist z c) (by fun_prop) (show r ∈ Icc (dist (c : ℂ) c) (dist z c) from
        ⟨by rw [dist_self]; exact (ha0.trans hr.1).le, by rw [hzb]; exact hr.2.le⟩)
      obtain ⟨q', rfl⟩ := hKM hq
      exact ⟨q', hqr, hzero q' hq⟩
  have h2 : Real.log (b / a) / (2 * π) = C.toReal + 1 := by
    have e : b / a = Real.exp (2 * π * (C.toReal + 1)) := by rw [ha, Real.exp_neg]; field_simp
    rw [e, Real.log_exp]; have := Real.pi_pos; field_simp
  rw [h2] at h1
  have h3 : ENNReal.ofReal (C.toReal + 1) ≤ C := h1.trans hE
  have h4 := ENNReal.toReal_mono hC h3
  rw [ENNReal.toReal_ofReal (by have := ENNReal.toReal_nonneg (a := C); linarith)] at h4
  linarith

/-! ## Parameter domains at one point -/

/-- **The graphs over the copies are in one compact set**, if they stay away from the points of the graph in the filled Julia sets. -/
theorem exists_compact_of_avoid {W : Set ℂ} {Γ : ℂ → Set ℂ} {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} {K : ι → Set ℂ} {t : ι → ℕ} {c : ℂ} {s : ℝ} (hKM : ∀ i, K i ⊆ MandelbrotSet)
    (hsW : closedBall c s ⊆ W) (hav : ∀ w ∈ closedBall c s, w ∈ MandelbrotSet → ∀ u ∈ Γ w, green_function w u = 0 → ∀ᶠ q : ℂ × ℂ in 𝓝 (w, u), ∀ i, ∀ w' ∈ K i, q ≠ (w', critF (t i) w')) :
    ∃ A : Set (ℂ × ℂ), IsCompact A ∧ (∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q ∈ {q : ℂ × ℂ | q.1 ∈ W ∧ q ∈ famDom Γ ρ 0}) ∧ ∀ i, ∀ w ∈ K i, dist w c < s → (w, critF (t i) w) ∈ A := by
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮 : Set (ℂ × ℂ), ∀ q, q ∈ 𝒮 ↔ ∃ i, ∃ w ∈ K i, dist w c < s ∧ q = (w, critF (t i) w) := ⟨{q | ∃ i, ∃ w ∈ K i, dist w c < s ∧ q = (w, critF (t i) w)}, fun q => Iff.rfl⟩
  have hG0 : ∀ q ∈ 𝒮, green_function q.1 q.2 = 0 := fun q hq => by
    obtain ⟨i, w, hw, -, rfl⟩ := (h𝒮 q).1 hq
    show green_function w ((fc w)^[t i] w) = 0
    rw [PuzzleBase.green_iterate, show green_function w w = 0 from greenM_eq_zero_iff.2 (hKM i hw), mul_zero]
  have hbdd : 𝒮 ⊆ closedBall c s ×ˢ closedBall (0 : ℂ) (max (48 * (1 + (‖c‖ + s))) (Real.exp 0 + 1)) := fun q hq' => by
    have h1 := hG0 q hq'
    obtain ⟨i, w, hw, hws, rfl⟩ := (h𝒮 q).1 hq'
    have h2 : w ∈ closedBall c s := mem_closedBall.2 hws.le
    refine ⟨h2, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    refine (norm_le_of_green_le w h1.le).trans (max_le_max ?_ le_rfl)
    have h3 := norm_le_of_mem_closedBall h2
    linarith
  have hclb := closure_minimal hbdd (isClosed_closedBall.prod isClosed_closedBall)
  have hclM : closure 𝒮 ⊆ Prod.fst ⁻¹' MandelbrotSet := closure_minimal (fun q hq => by obtain ⟨i, w, hw, -, rfl⟩ := (h𝒮 q).1 hq; exact hKM i hw) (isClosed_mandelbrot.preimage continuous_fst)
  have hclG : closure 𝒮 ⊆ {q | green_function q.1 q.2 = 0} := closure_minimal hG0 (isClosed_eq continuous_green_joint continuous_const)
  refine ⟨closure 𝒮, ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hclb, ?_, fun i w hw hws => subset_closure ((h𝒮 _).2 ⟨i, w, hw, hws, rfl⟩)⟩
  intro q hwu
  have h1 : q.1 ∈ MandelbrotSet := mem_preimage.1 (hclM hwu)
  have h2 : q.1 ∈ closedBall c s := (mem_prod.1 (hclb hwu)).1
  have h4 : green_function q.1 q.2 = 0 := mem_ofPred_eq.mp (hclG hwu)
  refine ⟨h1, hsW h2, (mem_famDom_zero Γ ρ q).2 ⟨by rw [h4]; exact hρ, fun hΓ => ?_⟩⟩
  obtain ⟨q', h5, hq'⟩ := mem_closure_iff_nhds.1 hwu _ (hav _ h2 h1 _ hΓ h4)
  obtain ⟨i, w', hw', -, e⟩ := (h𝒮 q').1 hq'
  exact h5 i w' hw' e

namespace Frame

/-- **Parameter domains for one class of copies.** `Γ` is one of the two graphs of the frame, or a graph between them. The copies of the class have centres `x i` and times `t i`. -/
theorem separatedAt {c : M} (F : Frame c) {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (FΓ : GraphFamily F.W Γ Θ) (hΓ₁ : ∀ x ∈ F.W, sysGraph F.σ F.θ x ⊆ Γ x) (hΓ₂ : ∀ x ∈ F.W, Γ x ⊆ sysGraph F.τ F.η x)
    {A : Set M} {l : ℕ → T.P} (hA : A ⊆ ⋂ n, T.copy (T.pre l n)) {s : ℝ} (hs : 0 < s) (hsW : closedBall (c : ℂ) s ⊆ F.W) {S : Set T.P} {D : ℕ} (x : T.P → M) (h t : T.P → ℕ)
    (hSW : ∀ i ∈ S, Subtype.val '' T.copy [i] ⊆ F.W) (hdom : ∀ i ∈ S, ∀ w ∈ T.copy [i], ∀ N, ((w : ℂ), (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N) (hx : ∀ i ∈ S, x i ∈ T.copy [i])
    (hesc : ∀ i ∈ S, (fc (x i : ℂ))^[F.q] 0 ∉ F.pG (h i + 1) (x i) 0) (ht : ∀ i ∈ S, h i + F.q ≤ t i) (hcount : ∀ i ∈ S, ∀ hW : (x i : ℂ) ∈ F.W, critCount (FΓ.base hW one_pos) 0 (t i) (x i) ≤ D)
    (hav : ∀ w ∈ closedBall (c : ℂ) s, w ∈ MandelbrotSet → ∀ u ∈ Γ w, green_function w u = 0 → ∀ᶠ q : ℂ × ℂ in 𝓝 (w, u), ∀ i ∈ S, ∀ w' ∈ T.copy [i], q ≠ ((w' : ℂ), critF (t i) w')) :
    SeparatedAt S A c := by
  have hcM : (c : ℂ) ∈ MandelbrotSet := (toQ c).2
  have hdomΓ : ∀ y ∈ F.W, (∀ N, (y, (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N) → ∀ N, (y, y) ∈ famDom Γ 1 N := fun y hy h N =>
    ⟨(F.dom_self h N).1, fun h' => (F.dom_self h N).2 (hΓ₂ y hy h')⟩
  have hxW : ∀ i : S, (x i : ℂ) ∈ F.W := fun i => hSW i i.2 ⟨x i, hx i i.2, rfl⟩
  have hfam := paraFamily_of_pieces (ι := S) (N := 0) (B := D) FΓ F.hWr one_pos (x := fun i => (x i : ℂ)) (τ := fun i => t i) (fun i => (toQ (x i)).2) hxW
    (fun i N => hdomΓ _ (hxW i) (hdom i i.2 _ (hx i i.2)) N) fun i => hcount i i.2 (hxW i)
  obtain ⟨A₀, hA₀, hA₀T, hA₀g⟩ := exists_compact_of_avoid (ρ := 1) one_pos (ι := S) (K := fun i => Subtype.val '' T.copy [i.1]) (t := fun i => t i) (by rintro i _ ⟨w, -, rfl⟩; exact (toQ w).2) hsW
    (Γ := Γ) fun w hw hwM u hu hu0 => (hav w hw hwM u hu hu0).mono fun q hq i w' ⟨w'', hw'', e⟩ => by rw [← e]; exact hq i i.2 w'' hw''
  obtain ⟨C, hC, hsep⟩ := hfam.exists_separator hA₀ hA₀T
  refine ⟨s, hs, C, hC, univ, univ_mem, ∅, finite_empty, fun i hi _ _ => ?_⟩
  obtain ⟨u, u1, u2, u3, u4⟩ := hsep ⟨i, hi⟩
  refine ⟨u, u1, fun w hw hws => u2 w ?_ (hA₀g ⟨i, hi⟩ w ⟨w, hw, rfl⟩ hws), fun C' hC'A hC'c hcC' hC's b hb => u3 b fun hmem => ?_, u4⟩
  · -- the copy is in the parameter piece of its centre
    have hKc : IsPreconnected (Subtype.val '' T.copy [i]) := (isPreconnected_copy [i]).image _ continuous_subtype_val.continuousOn
    refine hKc.subset_connectedComponentIn ⟨x i, hx i hi, rfl⟩ ?_ ⟨w, hw, rfl⟩
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨hSW i hi ⟨w', hw', rfl⟩, hdomΓ _ (hSW i hi ⟨w', hw', rfl⟩) (hdom i hi w' hw') _⟩
  · -- the continuum is not in the domain
    have GG := F.FG.toGraphFamily
    have hC'W : ∀ y ∈ C', (y : ℂ) ∈ F.W := fun y hy => hsW (mem_closedBall.2 (hC's y hy).le)
    have hC'dom : ∀ y ∈ C', ∀ N, ((y : ℂ), (y : ℂ)) ∈ famDom (sysGraph F.σ F.θ) 1 N := fun y hy N =>
      F.dom_sub (hC'W y hy) (F.dom_self (F.dom_zero (hC'W y hy) (toQ y).2 (renPeriods_infinite (mem_iInter.1 (hA (hC'A hy))))) N)
    have hcb : ∀ N, (c : ℂ) ∈ famParaPiece (sysGraph F.σ F.θ) 1 F.W N b := fun N => by
      refine (hC'c.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn ⟨b, hb, rfl⟩ ?_ ⟨c, hcC', rfl⟩
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hC'W y hy, hC'dom y hy N⟩
    have hq : F.q - 1 + 1 = F.q := Nat.sub_add_cancel F.one_lt.le
    have h1 : critF (F.q - 1) b ∈ F.pG (h i + 1) b 0 := rel_const GG one_pos (n := h i + 1 + (F.q - 1)) le_rfl (hcb _) (by rw [critF_eq_iterate, hq]; exact F.ret _)
    have h2 : (b : ℂ) ∈ famParaPiece (sysGraph F.σ F.θ) 1 F.W (0 + t i) (x i) := by
      have h3 : {z | z ∈ F.W ∧ (z, z) ∈ famDom Γ 1 (0 + t i)} ⊆ {z | z ∈ F.W ∧ (z, z) ∈ famDom (sysGraph F.σ F.θ) 1 (0 + t i)} := fun z hz => ⟨hz.1, hz.2.1, fun h' => hz.2.2 (hΓ₁ z hz.1 h')⟩
      exact connectedComponentIn_mono _ h3 hmem
    have h3 := rel_const GG one_pos (n := 0 + t i) (e := h i + 1) (k := F.q - 1) (by have := ht i hi; have := F.one_lt; omega) h2 h1
    rw [critF_eq_iterate, hq] at h3
    exact hesc i hi h3

/-- "The value is in a corner" does not change over a connected set of parameters of `M`. -/
lemma corner_const {c : ℂ} (F : Frame c) {M : ℕ} {S : Set ℂ} (hS : IsPreconnected S) (hSW : S ⊆ F.W) (hSM : S ⊆ MandelbrotSet) (hd : ∀ x ∈ S, ∀ N, (x, (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N) {t : ℕ}
    {j : F.J} {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (h : critF t a ∈ F.cJ M a j) : critF t b ∈ F.cJ M b j := by
  obtain ⟨v, hv⟩ := F.exists_marks M
  have hv' := fun x (hx : x ∈ S) => hv j x (hSW hx) (hSM hx)
  rw [((hv' a ha).2 M le_rfl).2] at h
  rw [((hv' b hb).2 M le_rfl).2]
  exact mem_piece_const F.FJ.toGraphFamily one_pos hS hSW (u := v j) (v := critF t) (fun x hx => (hv' x hx).1) (fun x _ => (differentiable_critF t).continuous.continuousAt) (fun x hx => F.dom_self (hd x hx) M)
    (fun x hx => ((hv' x hx).2 M le_rfl).1) (fun x hx => critF_mem_famDom.2 (F.dom_self (hd x hx) _)) ha hb h

/-- **The escape.** At a point of a prime copy of a period larger than `q` the critical orbit leaves the critical nest of the small graph. -/
theorem escape {c : ℂ} (F : Frame c) {x : M} (hx : (x : ℂ) ∈ F.W) {M : ℕ} (h3 : ∀ r, 0 < r → r < F.q → (fc (x : ℂ))^[r] 0 ∉ F.pG M x 0) {i : T.P} (hi : x ∈ T.copy [i]) (hqi : F.q < T.period i) :
    ¬ ∀ N, (fc (x : ℂ))^[F.q] 0 ∈ F.pG N x 0 := by
  intro hq
  have hxM : (x : ℂ) ∈ MandelbrotSet := (toQ x).2
  obtain ⟨E, A, h, htwo⟩ := F.sysG x hx
  have hl := lands_of_system hxM h
  have hrep : ∀ i, 1 < ‖deriv ((fc (x : ℂ))^[F.p]) (A i)‖ := fun i =>
    (h.repelling_of_mem_graph (l := 0) F.hp (fun i => by simpa using F.hper i) (z := A i) (by rw [h.graph_eq]; exact ⟨i, Or.inl rfl⟩) (h.green_alpha i)).2
  have H : Ret (x : ℂ) F.q F.n F.p F.σ F.θ A 1 := ⟨hxM, F.one_lt, F.hn, F.hp, one_pos, F.hθ, F.hper, hl, hrep, htwo, hq, fun j h1 h2 => ⟨M, h3 j h1 h2⟩⟩
  obtain ⟨u, hu, hur⟩ := exists_word H.renorm
  have hw1 : T.wordPeriod [i] = T.period i := by simp [TuningData.wordPeriod]
  have h1 := F.one_lt
  rcases T.prefix_or_prefix hu hi with h2 | h2
  · rcases u with _ | ⟨a, u⟩
    · simp [TuningData.wordPeriod] at hur; omega
    · have h4 := h2.length_le
      have h5 : a :: u = [i] := h2.eq_of_length (by simp at h4 ⊢; omega)
      rw [h5, hw1] at hur; omega
  · obtain ⟨u', rfl⟩ := h2
    rw [wordPeriod_append, hw1] at hur
    have : 0 < T.wordPeriod u' := Nat.pos_of_ne_zero fun h' => by rw [h', mul_zero] at hur; omega
    nlinarith

/-- The copies of a small period, and those that meet a finite set, are finitely many. -/
lemma _root_.MLC.Necklace.finite_exceptional (n : ℕ) {Y : Set ℂ} (hY : Y.Finite) : ({i | T.period i ≤ n} ∪ {i | (Subtype.val '' T.copy [i] ∩ Y).Nonempty} : Set T.P).Finite := by
  refine Set.Finite.union ?_ ?_
  · refine ((Finset.range (n + 1)).finite_toSet.biUnion (t := fun k => {i : T.P | T.period i = k}) fun k _ => finite_period k).subset fun i hi => ?_
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) rfl
  · classical
    refine Set.Finite.of_injOn (f := fun i : T.P => if h : (Subtype.val '' T.copy [i] ∩ Y).Nonempty then h.some else 0) (t := Y) (fun i hi => ?_) (fun i hi j hj e => ?_) hY
    · have hi' : (Subtype.val '' T.copy [i] ∩ Y).Nonempty := hi
      simp only [dite_eq_left hi']; exact hi'.some_mem.2
    · have hi' : (Subtype.val '' T.copy [i] ∩ Y).Nonempty := hi
      have hj' : (Subtype.val '' T.copy [j] ∩ Y).Nonempty := hj
      simp only [dite_eq_left hi', dite_eq_left hj'] at e
      by_contra hij
      obtain ⟨a, ⟨a', ha'⟩, ha⟩ := hi'.some_mem.1
      obtain ⟨b, ⟨b', hb'⟩, hb⟩ := hj'.some_mem.1
      have hab : a = b := Subtype.ext (by rw [ha, hb, e])
      exact disjoint_left.1 (T.disj i j hij) ⟨a', ha'⟩ ⟨b', hb'.trans hab.symm⟩

/-- **The primitive copies are separated near `c`.** -/
theorem separatedAt_primitive {c : M} (F : Frame c) {A : Set M} {l : ℕ → T.P} (hA : A ⊆ ⋂ n, T.copy (T.pre l n)) (hcA : c ∈ A) : SeparatedAt {i | ¬ T.satellite i} A c := by
  obtain ⟨m, hM, s, hs, hsW, hdepth⟩ := F.exists_depth (renPeriods_infinite (mem_iInter.1 (hA hcA)))
  set J₀ : Set T.P := {i | T.period i ≤ max F.r F.q} ∪ {i | (Subtype.val '' T.copy [i] ∩ F.Y).Nonempty} with hJ₀
  -- the copies near `c` are in `W`, and are not cut
  have hKW : ∀ i, i ∉ J₀ → (T.copy [i] ∩ ball c s).Nonempty → Subtype.val '' T.copy [i] ⊆ F.W := fun i hiJ ⟨x, hx, hxs⟩ => by
    have hKc : IsPreconnected (Subtype.val '' T.copy [i]) := (isPreconnected_copy [i]).image _ continuous_subtype_val.continuousOn
    refine hKc.subset_of_closure_inter_subset F.hWo ⟨x, ⟨x, hx, rfl⟩, hsW (mem_closedBall.2 (mem_ball.1 hxs).le)⟩ ?_
    rintro _ ⟨hw, ⟨w, hwi, rfl⟩⟩
    rcases F.hcl ⟨hw, (toQ w).2⟩ with h | h
    · exact h
    · exact absurd (Or.inr ⟨w, ⟨w, hwi, rfl⟩, h⟩) hiJ
  have hat : ∀ i, ¬ T.satellite i → i ∉ J₀ → ∀ x ∈ T.copy [i], (x : ℂ) ∈ F.W → (∀ N, ((x : ℂ), (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N) ∧
      ∀ k N, (fc (x : ℂ))^[T.period i * k] 0 ∈ F.pJ N x 0 := fun i hi hiJ x hx hxW => by
    obtain ⟨J', S', -⟩ := smallSet_of_word [] hi (x := x) (by simpa using hx)
    have hw1 : T.wordPeriod ([] ++ [i]) = T.period i := by simp [TuningData.wordPeriod]
    rw [hw1] at S'
    have hpi : max F.r F.q < T.period i := not_le.1 fun h => hiJ (Or.inl h)
    obtain ⟨E, A', h⟩ := F.sysJ x hxW
    have h2 : ∀ j, (fc (x : ℂ))^[F.r] (A' j) = A' j := fun j => by
      have h3 : ∀ n, (fc (x : ℂ))^[n] (A' j) = A' (F.τ^[n] j) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, h.fixed, Function.iterate_succ_apply']
      rw [h3, F.hτ]
    have hd : ¬ T.period i ∣ F.r := fun h => absurd (Nat.le_of_dvd F.hr h) (by have := le_max_left F.r F.q; omega)
    exact ⟨fun N => S'.subset_domain h one_pos hd h2 N S'.zero, fun k N => S'.subset_piece h one_pos hd h2 N (S'.iterate_mem k)⟩
  -- the data of one copy
  let good : T.P → Prop := fun i => ¬ T.satellite i ∧ i ∉ J₀ ∧ (T.copy [i] ∩ ball c s).Nonempty
  have hdata : ∀ i, good i → ∃ (x : M) (h t : ℕ), x ∈ T.copy [i] ∧ (fc (x : ℂ))^[F.q] 0 ∉ F.pG (h + 1) x 0 ∧ h + F.q ≤ t ∧ (∀ j ∈ F.P, critF t x ∉ F.cJ m x j) ∧
      ((∀ hW : (x : ℂ) ∈ F.W, critCount (F.FG.toGraphFamily.base hW one_pos) 0 t x ≤ 2 * m + F.q + 2) ∨
        (∀ hW : (x : ℂ) ∈ F.W, critCount (F.FJ.toGraphFamily.base hW one_pos) 0 t x ≤ 2 * m + F.q + 2) ∧ ∀ k ∉ F.P, critF t x ∉ F.cJ m x k) := by
    rintro i ⟨hi, hiJ, hiB⟩
    have hW := hKW i hiJ hiB
    obtain ⟨x, hx, hxs⟩ := hiB
    have hxW : (x : ℂ) ∈ F.W := hW ⟨x, hx, rfl⟩
    obtain ⟨hd0, hret⟩ := hat i hi hiJ x hx hxW
    obtain ⟨h1, h2, h3, h4⟩ := hdepth x (mem_closedBall.2 (mem_ball.1 hxs).le) (toQ x).2
    have hpi : max F.r F.q < T.period i := not_le.1 fun h => hiJ (Or.inl h)
    have hqi : F.q < T.period i := (le_max_right _ _).trans_lt hpi
    set B := F.FG.toGraphFamily.base hxW one_pos with hB
    have hesc := F.escape hxW h3 hx hqi
    push Not at hesc
    obtain ⟨h, hh2, hh3⟩ : ∃ h, (fc (x : ℂ))^[F.q] 0 ∉ B.piece (h + 1) 0 ∧ (fc (x : ℂ))^[F.q] 0 ∈ B.piece h 0 := by
      classical
      have hf := Nat.find_spec hesc
      have hgt : m + F.q < Nat.find hesc := by
        by_contra hle
        exact hf (B.mem_piece_of_le (not_lt.1 hle) h4)
      refine ⟨Nat.find hesc - 1, by rw [Nat.sub_add_cancel (by omega)]; exact hf, ?_⟩
      exact not_not.1 (Nat.find_min hesc (m := Nat.find hesc - 1) (by omega))
    obtain ⟨t, ht1, ht2, ht3⟩ := F.exists_time hxW hM hd0 h1 h2 h3 hh3 hh2 fun X => ⟨T.period i * X, Nat.le_mul_of_pos_left _ (by omega), hret X m⟩
    exact ⟨x, h, t, hx, hh2, ht1, ht2, ht3.imp (fun h _ => h) fun h => ⟨fun _ => h.1, h.2⟩⟩
  have : Nonempty M := ⟨c⟩
  choose! x h t hx hesc ht hP hcase using hdata
  -- over the whole copy the value stays off the corners
  have hoff : ∀ i, good i → ∀ j, critF (t i) (x i) ∉ F.cJ m (x i) j → ∀ w ∈ T.copy [i], critF (t i) w ∉ F.cJ m w j := fun i hi j hj w hw hmem => by
    have hW := hKW i hi.2.1 hi.2.2
    exact hj (F.corner_const ((isPreconnected_copy [i]).image _ continuous_subtype_val.continuousOn) hW (by rintro _ ⟨y, -, rfl⟩; exact (toQ y).2)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hat i hi.1 hi.2.1 y hy (hW ⟨y, hy, rfl⟩)).1) ⟨w, hw, rfl⟩ ⟨x i, hx i hi, rfl⟩ hmem)
  have hvalD : ∀ i, good i → ∀ w ∈ T.copy [i], ((w : ℂ), critF (t i) w) ∈ famDom (sysGraph F.τ F.η) 1 m := fun i hi w hw =>
    critF_mem_famDom.2 (F.dom_self (hat i hi.1 hi.2.1 w hw (hKW i hi.2.1 hi.2.2 ⟨w, hw, rfl⟩)).1 _)
  let S₁ : Set T.P := {i | good i ∧ ∀ hW : (x i : ℂ) ∈ F.W, critCount (F.FG.toGraphFamily.base hW one_pos) 0 (t i) (x i) ≤ 2 * m + F.q + 2}
  let S₂ : Set T.P := {i | good i ∧ (∀ hW : (x i : ℂ) ∈ F.W, critCount (F.FJ.toGraphFamily.base hW one_pos) 0 (t i) (x i) ≤ 2 * m + F.q + 2) ∧ ∀ k ∉ F.P, critF (t i) (x i) ∉ F.cJ m (x i) k}
  have h₁ : SeparatedAt S₁ A c := by
    refine F.separatedAt F.FG.toGraphFamily (fun _ _ => Subset.rfl) F.sub hA hs hsW x h t (fun i hi => hKW i hi.1.2.1 hi.1.2.2) (fun i hi w hw => (hat i hi.1.1 hi.1.2.1 w hw (hKW i hi.1.2.1 hi.1.2.2 ⟨w, hw, rfl⟩)).1)
      (fun i hi => hx i hi.1) (fun i hi => hesc i hi.1) (fun i hi => ht i hi.1) (fun i hi => hi.2) fun w hw hwM u hu hu0 => ?_
    filter_upwards [F.nearG w (hsW hw) hwM u hu hu0 m] with q hq i hi w' hw' e
    subst e
    obtain ⟨j, hj, hmem⟩ := hq (toQ w').2 (hvalD i hi.1 w' hw')
    exact hoff i hi.1 j (hP i hi.1 j hj) w' hw' hmem
  have h₂ : SeparatedAt S₂ A c := by
    refine F.separatedAt F.FJ.toGraphFamily F.sub (fun _ _ => Subset.rfl) hA hs hsW x h t (fun i hi => hKW i hi.1.2.1 hi.1.2.2) (fun i hi w hw => (hat i hi.1.1 hi.1.2.1 w hw (hKW i hi.1.2.1 hi.1.2.2 ⟨w, hw, rfl⟩)).1)
      (fun i hi => hx i hi.1) (fun i hi => hesc i hi.1) (fun i hi => ht i hi.1) (fun i hi => hi.2.1) fun w hw hwM u hu hu0 => ?_
    rcases F.nearJ w (hsW hw) hwM u hu hu0 m with hn | hn
    · filter_upwards [hn] with q hq i hi w' hw' e
      subst e
      obtain ⟨j, hj, hmem⟩ := hq (toQ w').2 (hvalD i hi.1 w' hw')
      exact hoff i hi.1 j (hP i hi.1 j hj) w' hw' hmem
    · filter_upwards [hn] with q hq i hi w' hw' e
      subst e
      obtain ⟨j, hj, hmem⟩ := hq (toQ w').2 (hvalD i hi.1 w' hw')
      exact hoff i hi.1 j (hi.2.2 j hj) w' hw' hmem
  exact h₁.of_cover h₂ (finite_exceptional _ F.hY) (ball_mem_nhds c hs) fun i hi hiJ hne => (hcase i ⟨hi, hiJ, hne⟩).imp (fun h => ⟨⟨hi, hiJ, hne⟩, h⟩) fun h => ⟨⟨hi, hiJ, hne⟩, h⟩

end Frame

/-! ## The theorems -/

/-- `M` is locally connected at `c`, or there is a frame. -/
theorem locallyConnectedAt_or_frame (c : M) : Research.LocallyConnectedAtSet M c ∨ Nonempty (Frame c) := by
  have hc : (c : ℂ) ∈ MandelbrotSet := (toQ c).2
  have h : ∀ (S : Set ℂ) (hS : M = S), Research.LocallyConnectedAtSet S ⟨c, hS ▸ c.2⟩ → Research.LocallyConnectedAtSet M c := by
    rintro _ rfl h; exact h
  let bud := MLC.Research.ReturnBudget.ofBound 1 one_pos
  have hlc : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) → Research.LocallyConnectedAtSet M c := fun ⟨P⟩ =>
    h _ Dictionary.M_eq (P.locallyConnectedAt hc (MLC.Research.ReturnBudget.ofBound_linearLossControl 1 one_pos))
  rcases parameterRealization_or_regular hc bud with h1 | ⟨hcl, hrep, h0⟩
  · exact Or.inl (hlc h1)
  by_cases hs : RaySeparable (c : ℂ)
  · exact Or.inl (hlc (nonempty_parameterRealization_of_raySeparable hc hs bud))
  · exact Or.inr (exists_frame hc hcl h0 hrep hs)

/-- **Only finitely many primitive prime copies are large.** No hypothesis, and no estimate of the size of the copies. -/
theorem finite_large_primitive_copies {δ : ℝ} (hδ : 0 < δ) : {i : T.P | ¬ T.satellite i ∧ δ ≤ diam (T.copy [i])}.Finite := by
  by_contra hcon
  obtain ⟨l, A, hA, hAcl, hAc, ⟨a, ha⟩, hAd, hAlc, hacc⟩ := accumulation_at (S := {i | ¬ T.satellite i}) hδ hcon
  -- a point where `M` is not locally connected
  obtain ⟨c, hc, hcl⟩ : ∃ c ∈ A, ¬ Research.LocallyConnectedAtSet M c := by
    by_contra h
    push Not at h
    have h1 : A.Subsingleton := fun x hx y hy => hAlc x hx y hy (h x hx) (h y hy)
    rw [diam_subsingleton h1] at hAd; linarith
  obtain ⟨F⟩ := (locallyConnectedAt_or_frame c).resolve_left hcl
  exact (F.separatedAt_primitive hA hc).not_accumulate hδ hAcl hAc hAd hc (hacc c hc)

/-- **Only finitely many prime copies are large**, primitive or satellite. -/
theorem finite_large {δ : ℝ} (hδ : 0 < δ) : {i : T.P | δ ≤ diam (T.copy [i])}.Finite := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (9 / δ)
  have h2 : {i : T.P | T.satellite i ∧ δ ≤ diam (T.copy [i])}.Finite := by
    refine ((Finset.range (Q + 1)).finite_toSet.biUnion (t := fun k => {i : T.P | T.period i = k}) fun k _ => finite_period k).subset fun i hi => ?_
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))) rfl
    have hq : (0 : ℝ) < T.period i := by have := T.two_le_period i; exact_mod_cast (by omega : 0 < T.period i)
    have h3 := hi.2.trans (diam_satellite_le hi.1)
    rw [le_div_iff₀ hq] at h3
    rw [div_lt_iff₀ hδ] at hQ
    have h4 : (T.period i : ℝ) < Q := by nlinarith
    exact_mod_cast h4.le
  refine ((finite_large_primitive_copies hδ).union h2).subset fun i hi => ?_
  by_cases h3 : T.satellite i
  · exact Or.inr ⟨h3, hi⟩
  · exact Or.inl ⟨h3, hi⟩

/-- **All nests with fast levels shrink**, with levels of any type: there is a function `Q` such that a nest shrinks if for every `k` it has a level whose period is at least `Q (the levels before) k`. -/
theorem shrinks_of_fast_levels : ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m, Q (T.pre l m) k ≤ T.period (l m)) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := shrinks_of_finite_large (S := univ) fun δ hδ => by simpa using finite_large hδ
  exact ⟨Q, fun l hl => hQ l fun k => (hl k).imp fun m hm => ⟨mem_univ _, hm⟩⟩

end

end MLC.Necklace

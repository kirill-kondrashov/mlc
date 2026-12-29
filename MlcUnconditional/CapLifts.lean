import MlcUnconditional.MarkChange
import MlcUnconditional.Caps

/-!
# A marking with a cap can be lifted many times

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "All levels", the part on the lifts. No code of Kurik, no result of Jaswal.

* `bconj_pt`, `pathConnected_ring`: the conjugacy of the basins in the logarithmic coordinate; the ring `{c < G < t}`.
* `exists_cap_lift`: the lift of a cap.
* **`Mark.exists_lifts`**: let a marking for the period `p` be the conjugacy `χ'⁻¹ ∘ B ∘ χ` in the disc `D 0`. If it is filled in the discs by a cap that takes the critical value to the critical value, the new map of the plane can be lifted `p - 1` times.
-/

open Set Filter Topology Complex NoWanderingDomains
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Quadratic
open MLC.Waves (isBounded_sublevel isPreconnected_superlevel)

noncomputable section

variable {η η' : ℂ}

lemma bconj_pt (hη : η ∈ MandelbrotSet) {v : ℂ} (hv : 0 < v.im) : bconj η η' (pt η v) = pt η' v := by
  rw [bconj, phiU_pt hη hv]; rfl

lemma ringMap_id (hη : η ∈ MandelbrotSet) {z : ℂ} (hz : z ∉ K η) : ringMap η η' id z = bconj η η' z := by
  obtain ⟨v, hv, rfl⟩ := exists_pt hη hz
  rw [ringMap_pt hη ⟨fun _ => rfl, continuousOn_id, fun _ h => h⟩ hv, bconj_pt hη hv]; rfl

/-- **The ring** `{c < G < t}` is path connected. -/
lemma pathConnected_ring (hη : η ∈ MandelbrotSet) {c t : ℝ} (hc : 0 ≤ c) (hct : c < t) : IsPathConnected ({w | green_function η w < t} \ {w | green_function η w ≤ c}) := by
  have e : {w | green_function η w < t} \ {w | green_function η w ≤ c} = pt η '' {v : ℂ | c < v.im ∧ v.im < t} := by
    ext w; constructor
    · rintro ⟨h1, h2⟩
      have h1' : green_function η w < t := h1
      have h2' : c < green_function η w := not_le.1 h2
      obtain ⟨v, hv, rfl⟩ := exists_pt hη fun h => by rw [(green_function_eq_zero_iff_mem_K η _).2 h] at h2'; linarith
      rw [green_pt hη hv] at h1' h2'
      exact ⟨v, ⟨h2', h1'⟩, rfl⟩
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      have hv : 0 < v.im := hc.trans_lt h1
      exact ⟨by show green_function η _ < t; rw [green_pt hη hv]; exact h2, by show ¬ green_function η _ ≤ c; rw [green_pt hη hv]; exact not_le.2 h1⟩
  rw [e]
  have hconv : Convex ℝ {v : ℂ | c < v.im ∧ v.im < t} := (convex_halfSpace_im_gt c).inter (convex_halfSpace_im_lt t)
  refine (hconv.isPathConnected ⟨((c + t) / 2 : ℝ) * I, ?_⟩).image' ((continuousOn_pt hη).mono fun v hv => hc.trans_lt hv.1)
  constructor <;> simp <;> linarith

/-- The level of the image of a point under a cap. -/
lemma cap_level (hη : η ∈ MandelbrotSet) (hη' : η' ∈ MandelbrotSet) {h : ℂ → ℂ} (hh : Function.Injective h) {c t : ℝ} (hc : 0 < c) (hct : c < t) (hB : ∀ z, c ≤ green_function η z → h z = bconj η η' z) {w : ℂ} (hw : green_function η w < t) : green_function η' (h w) < t := by
  by_contra hno
  have h1 : t ≤ green_function η' (h w) := not_lt.1 hno
  have h2 : h w ∉ K η' := fun e => by rw [(green_function_eq_zero_iff_mem_K η' _).2 e] at h1; linarith
  have h3 := green_bconj (y := η) hη' hη h2
  have h4 : h (bconj η' η (h w)) = h w := by
    rw [hB _ (by rw [h3]; linarith), bconj_bconj hη' hη h2, bconj_self hη' h2]
  rw [hh h4] at h3
  linarith

lemma Cell.isPreconnected {S : Set ℂ} (h : Cell S) : IsPreconnected S := by
  obtain ⟨κ, κ', C, hC, a, b, -, d, e⟩ := h
  have : S = κ '' C := Subset.antisymm (fun z hz => ⟨κ' z, d hz, e z hz⟩) b.image_subset
  rw [this]; exact hC.isPreconnected.image _ a

/-- **The lift of a cap.** -/
theorem exists_cap_lift (hη : η ∈ MandelbrotSet) (hη' : η' ∈ MandelbrotSet) {h : ℂ → ℂ} {Q c : ℝ} (hh : IsQCGeometric h Q) (hc : 0 < c) (hc1 : c ≤ 1) (hB : ∀ z, c ≤ green_function η z → h z = bconj η η' z) (hv : h η = η') :
    ∃ L : ℂ → ℂ, Continuous L ∧ (∀ z, fc η' (L z) = h (fc η z)) ∧ (∀ z, L (-z) = -L z) ∧ ∀ z, c / 2 ≤ green_function η z → L z = bconj η η' z := by
  have hBc := (differentiableOn_bconj hη hη').continuousOn
  have hBf : ∀ z ∉ K η, bconj η η' (fc η z) = fc η' (bconj η η' z) := fun z hz => bconj_fc hη hη' hz
  obtain ⟨L, l1, l2, l3⟩ := exists_lift_far hη hBc hBf hh hv fun z hz => hB z (hc1.trans hz)
  have li := l1.2.1.isHomeomorph
  obtain ⟨-, l4⟩ := lift_eq hη hBc hBf hc hc1 hh hv hB li.continuous l2 l3
  -- the map is odd
  have key : ∀ z, z ≠ 0 → L (-z) = -L z := fun z hz => by
    have h1 : fc η' (L (-z)) = fc η' (L z) := by rw [l2, l2, fc_neg]
    rcases fc_eq_iff.1 h1 with e | e
    · exact absurd (neg_eq_self.1 (li.injective e)) hz
    · exact e
  refine ⟨L, li.continuous, l2, fun z => ?_, l4⟩
  by_cases hz : z = 0
  · subst hz
    have c1 : Tendsto (fun w => L (-w) + L w) (𝓝[≠] 0) (𝓝 (L (-0) + L 0)) := ((li.continuous.comp continuous_neg).add li.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have c2 : (fun w => L (-w) + L w) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [key w hw, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique (c1.congr' c2) tendsto_const_nhds)
  · exact key z hz

variable {y y' : ℂ} {p : ℕ} {F : LevelFrame y p} {F' : LevelFrame y' p} {χ χi χ' χi' : ℂ → ℂ}

/-- **A marking with a cap can be lifted `p - 1` times.** -/
theorem Mark.exists_lifts (hy : y ∈ MandelbrotSet) (hy' : y' ∈ MandelbrotSet) (hint : interior (K y) = ∅) {t c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hct : 2 * c < t) (X : Tube F η χ χi {w | green_function η w < t}) (X' : Tube F' η' χ' χi' {w | green_function η' w < t})
    {J J' : Set ℂ} (hJ : J = {z ∈ F.D 0 | χ z ∈ K η}) (hJ' : J' = {z ∈ F'.D 0 | χ' z ∈ K η'}) {T Th S : ℂ → ℂ} (M : Mark F F' J J' {z | 1 ≤ green_function y z} T Th S) (far : ∀ z, 1 ≤ green_function y z → T z = bconj y y' z)
    (hT : ∀ z ∈ F.D 0, z ∉ J → T z = χi' (bconj η η' (χ z))) {h : ℂ → ℂ} {Q₀ Q : ℝ} (hh : IsQCGeometric h Q₀) (hB : ∀ z, c ≤ green_function η z → h z = bconj η η' z) (hv : h η = η')
    (hQ : IsQCGeometric (F.subst F' T fun z => χi' (h (χ z))) Q) :
    ∃ R : ℕ → ℂ → ℂ, R 0 = F.subst F' T (fun z => χi' (h (χ z))) ∧ ∀ i < p - 1, R i y = y' ∧ Continuous (R (i + 1)) ∧ (∀ z, fc y' (R (i + 1) z) = R i (fc y z)) ∧ ∀ z, 1 ≤ green_function y z → R (i + 1) z = bconj y y' z := by
  have hη := X.mem
  have hη' := X'.mem
  have hp := F.two_le
  have ht : 0 < t := by linarith
  have hG0 : ∀ {η w : ℂ}, w ∈ K η → green_function η w = 0 := fun {η w} h => (green_function_eq_zero_iff_mem_K η w).2 h
  have hi := hh.2.1.isHomeomorph.injective
  have hV : ∀ w, green_function η w < t → green_function η' (h w) < t := fun w hw => cap_level hη hη' hi hc (by linarith) hB hw
  obtain ⟨L, l1, l2, l3, l4⟩ := exists_cap_lift hη hη' hh hc hc1 hB hv
  have cell : Cell (F.D 0) := (cell_green hη ht).image X.icont X.imaps X.cont X.maps X.left
  have cell' : Cell (F'.D 0) := (cell_green hη' ht).image X'.icont X'.imaps X'.cont X'.maps X'.left
  have LV : ∀ w, green_function η (fc η w) < t → green_function η' (L w) < t := fun w hw => by
    have h1 := hV _ hw
    rw [← l2, green_function_functional_eq] at h1
    linarith [green_function_nonneg η' (L w)]
  have JD : J ⊆ F.D 0 := M.J_sub.trans F.E_sub
  have JD' : J' ⊆ F'.D 0 := M.J'_sub.trans F'.E_sub
  have nJ : ∀ z ∈ F.E, z ∉ J → fc y z ∉ F.all J := fun z hz hzJ e => by
    rw [F.mem_all_iff JD (by omega) (show fc y z ∈ F.D (p - 1) from hz), F.return_eq, hJ] at e
    have h1 := e.2
    rw [X.conj z hz, fc_mem_K_iff] at h1
    exact hzJ (by rw [hJ]; exact ⟨F.E_sub hz, h1⟩)
  have H := X.subst X' M cell cell' (σ₀ := bconj η η') (σ := h) (σh := L) (B := ∅) (B' := ∅) (c := c) (fun w hw => by show green_function η w < t; linarith) hc.le
    (fun z hz => by rw [hJ] at hz; rw [hG0 hz.2]; exact hc.le) (pathConnected_ring hη hc.le (by linarith)) isClosed_empty (fun w hw => absurd hw (notMem_empty w)) (fun w hw => absurd hw (notMem_empty w))
    (fun z hz hzJ _ => by
      show fc y' (T z) ∈ F'.D (p - 1)
      rw [← M.E_eq hz hzJ, M.inv.semi z (nJ z hz hzJ)]
      exact M.D_maps _ (by omega) _ hz (nJ z hz hzJ))
    hT hh.2.1.isHomeomorph.continuous.continuousOn (fun w hw => ⟨hV w hw.1, notMem_empty _⟩) (fun w _ hw => hB w hw.le) l1.continuousOn (fun w _ hw => LV w hw.1) (fun w _ _ => l2 w)
    (fun w _ _ hw => l4 w (by rw [green_function_functional_eq] at hw; linarith)) fun w _ _ => l3 w
  have eA : {z ∈ F.D 0 | χ z ∈ (∅ : Set ℂ)} = ∅ := by ext z; simp
  have eA' : {z ∈ F'.D 0 | χ' z ∈ (∅ : Set ℂ)} = ∅ := by ext z; simp
  rw [eA, eA'] at H
  set ψ : ℂ → ℂ := fun z => χi' (h (χ z)) with hψ
  set R := F.subst F' T ψ with hR
  set Rh := F.substLift F' T Th ψ (fun z => χi' (L (χ z))) with hRh
  have all0 : ∀ z, z ∉ F.all ∅ := fun z e => by obtain ⟨j, -, e⟩ := F.mem_all.1 e; exact notMem_empty _ e.2
  have Rc : Continuous R := hQ.2.1.isHomeomorph.continuous
  have Ri : Function.Injective R := hQ.2.1.isHomeomorph.injective
  have Rhc : Continuous Rh := continuousOn_univ.1 (H.substLift_cont.mono fun z _ => all0 _)
  have semi : ∀ z, fc y' (Rh z) = R (fc y z) := fun z => H.substLift_semi (all0 _)
  -- far out
  have farC : ∀ z, 1 ≤ green_function y z → z ∉ F.all {z ∈ F.D 0 | green_function η (χ z) ≤ c} := fun z hz e => by
    obtain ⟨j, hj, e⟩ := F.mem_all.1 e; exact disjoint_left.1 (M.far_disj j hj) hz e.1
  have farf : ∀ z, 1 ≤ green_function y z → 1 ≤ green_function y (fc y z) := fun z hz => by rw [green_function_functional_eq]; linarith
  have RB : ∀ z, 1 ≤ green_function y z → R z = bconj y y' z := fun z hz => by rw [hR, H.subst_eq (farC z hz), far z hz]
  have RhB : ∀ z, 1 ≤ green_function y z → Rh z = bconj y y' z := fun z hz => by
    rw [hRh, H.lift_eq_old (farC _ (farf z hz)), M.inv.eq z (.inl (.inl hz)), far z hz]
  -- the critical orbit
  have crit : ∀ i ≤ p - 1, (fc y)^[i] y ∈ F.D (p - 1 - i) ∧ (fc y')^[i] y' ∈ F'.D (p - 1 - i) ∧ R ((fc y)^[i] y) = (fc y')^[i] y' := fun i => by
    induction i with
    | zero =>
      refine fun _ => ⟨F.val_mem, F'.val_mem, ?_⟩
      show R y = y'
      rw [hR, subst_on (j := p - 1) (by omega) F.val_mem]
      show F'.g (p - 1) (χi' (h (χ ((fc y)^[p - 1] y)))) = y'
      rw [X.val, hv, ← X'.val, X'.left _ (F'.iter_map (by omega) F'.val_mem), F'.g_iter _ (by omega) _ F'.val_mem]
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have e : p - 1 - i = (p - 1 - (i + 1)) + 1 := by omega
      rw [e] at h1 h2
      refine ⟨by rw [Function.iterate_succ_apply']; exact F.map _ (by omega) h1, by rw [Function.iterate_succ_apply']; exact F'.map _ (by omega) h2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h3, ← semi, hRh, H.lift_D (by omega) h1]
  have hyK : ∀ i, (fc y)^[i] y ∈ K y := fun i => by
    induction i with
    | zero => exact (green_function_eq_zero_iff_mem_K y y).1 (green_self hy)
    | succ i ih => rw [Function.iterate_succ_apply']; exact fc_mem_K_iff.2 ih
  have hO : ∀ z ∈ critOrb y' (p - 1), z ∈ F'.all J' := fun z ⟨i, hi', e⟩ => by
    subst e
    have h1 := (crit i (by omega)).2.1
    refine F'.mem_all.2 ⟨p - 1 - i, by omega, h1, ?_⟩
    rw [← Function.iterate_add_apply, show p - 1 - i + i = p - 1 by omega, hJ']
    exact ⟨F'.iter_map (by omega) F'.val_mem, by rw [X'.val]; exact (green_function_eq_zero_iff_mem_K η' η').1 (green_self hη')⟩
  have hO0 : Disjoint (F'.D 0) (critOrb y' (p - 1)) := disjoint_left.2 fun z hz ⟨i, hi', e⟩ => by
    subst e; exact disjoint_left.1 (F'.disj 0 F'.pos (p - 1 - i) (by omega) (by omega)) hz (crit i (by omega)).2.1
  have RO : ∀ z ∉ K y, R z ∉ critOrb y' (p - 1) ∧ Rh z ∉ critOrb y' (p - 1) := fun z hz => ⟨fun ⟨i, hi', e⟩ => hz (by
      rw [← (crit i (by omega)).2.2] at e; rw [Ri e]; exact hyK i), fun ⟨i, hi', e⟩ => hz (by
      have h1 := semi z
      rw [e, ← Function.iterate_succ_apply' (fc y'), ← (crit (i + 1) (by omega)).2.2] at h1
      have h2 := Ri h1
      rw [← fc_mem_K_iff, ← h2]; exact hyK _)⟩
  -- the criterion
  refine exists_lifts_of_paths hy hint (differentiableOn_bconj hy hy').continuousOn (fun z hz => bconj_fc hy hy' hz) hQ RB (crit 0 (by omega)).2.2 RhB semi Rhc (N := p - 1) (D := fun j => F.D (p - 1 - j)) (fun j hj => F.isOpen _ (by omega))
    (fun j hj => ?_) F.val_mem (fun j hj => ⟨_, (crit j (by omega)).1⟩) (fun j hj => ?_) (fun j hj z hz => ?_) fun γ hγ hK h0 h1 => ?_
  · exact (F.cell_D cell (by omega)).isPreconnected
  · have := F.map (p - 1 - (j + 1)) (by omega)
    rwa [show p - 1 - (j + 1) + 1 = p - 1 - j by omega] at this
  · have e : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
    rw [e] at hz
    refine ⟨by rw [← semi, hRh, H.lift_D (by omega) hz], fun h0 => ?_⟩
    have h1 := H.subst_D (by omega) hz (all0 z)
    rw [← hR, h0] at h1
    exact F'.notMem_E (by omega) h1 F'.zero_mem_E
  · obtain ⟨j, hj, h1⟩ := h1
    let δ : ℝ → ℂ := fun t => γ (projIcc 0 1 zero_le_one t)
    have δc : Continuous δ := hγ.comp continuous_projIcc
    have e : ∀ Φ : ℂ → ℂ, piece (Φ ∘ δ) 0 1 = Φ ∘ γ := fun Φ => funext fun t => by
      show Φ (γ (projIcc 0 1 zero_le_one (0 + (t : ℝ) * (1 - 0)))) = Φ (γ t)
      rw [show (0 : ℝ) + t * (1 - 0) = t by ring, projIcc_val]
    have δ0 : δ 0 = γ 0 := by show γ _ = _; rw [projIcc_left]; rfl
    have δ1 : δ 1 = γ 1 := by show γ _ = _; rw [projIcc_right]; rfl
    have key := H.paths (O := critOrb y' (p - 1)) (Z₀ := ∅) (fun z hz => Subst.all_mono' subset_union_left (hO z hz)) (ret := id) continuousOn_id (fun z hz h => hz (hO z h)) (fun _ _ => rfl) Rc.continuousOn Rhc.continuousOn (fun z hz => absurd hz (all0 z))
      (fun γ' hγ' hE d0 d1 => ?_) (empty_subset _) δc (fun s _ => ⟨all0 _, (RO _ (hK _)).2, (RO _ (hK _)).1⟩) (by rw [δ0]; exact .inl (.inl (.inl h0)))
      (by rw [δ1]; exact .inr (mem_iUnion₂.2 ⟨p - 1 - (j + 1), by show _ < p; omega, by rw [show p - 1 - (j + 1) + 1 = p - 1 - j by omega]; exact h1⟩))
    · rwa [e, e] at key
    · -- in the disc of the return map
      have a1 : ∀ s, χ (γ' s) ∈ {w | green_function η w < t} := fun s => X.maps (F.E_sub (hE s).1)
      have a2 : ∀ s, green_function η (fc η (χ (γ' s))) < t := fun s => by
        rw [← X.conj _ (hE s).1]; exact X.maps (F.return_E (hE s).1)
      have a3 : ∀ s, Rh (γ' s) = χi' (L (χ (γ' s))) := fun s => H.lift_E (hE s).1
      have a4 : ∀ s, R (γ' s) = χi' (h (χ (γ' s))) := fun s => by
        rw [hR, subst_on F.pos (F.E_sub (hE s).1)]; exact F'.g_zero (X'.imaps (hV _ (a1 s)))
      have ends : ∀ s, γ' s ∈ F.E \ {z ∈ F.D 0 | green_function η (χ z) ≤ c} ∪ ∅ → Rh (γ' s) = R (γ' s) := fun s hs => by
        rw [union_empty] at hs
        have h2 : c < green_function η (χ (γ' s)) := not_le.1 fun e => hs.2 ⟨F.E_sub hs.1, e⟩
        rw [a3, a4, l4 _ (by linarith), hB _ h2.le]
      exact cell'.htpy hO0 (Rhc.comp hγ') (Rc.comp hγ') (fun s => by show Rh (γ' s) ∈ _; rw [a3]; exact X'.imaps (LV _ (a2 s))) (fun s => by show R (γ' s) ∈ _; rw [a4]; exact X'.imaps (hV _ (a1 s))) (ends 0 d0) (ends 1 d1)

end

end MLC.Qc

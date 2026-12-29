import MlcUnconditional.Substitution
import MlcUnconditional.RingMaps
import MlcUnconditional.GreenNest

/-!
# Straightened discs, and substitution in the straightened coordinate

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "Invariant markings". No code of Kurik, no result of Jaswal.

* `Mark`: an invariant marking with its inverse, for two frames.
* `Tube`: the disc `D 0` of a frame in the coordinate `χ` in which the return map is `z² + η`.
* **`Tube.subst`**: a change of a marking that is given in the straightened coordinate is a substitution.
-/

open Set Filter Topology Complex

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Quadratic
open MLC.Waves (isSimplyConnected_green isBounded_sublevel)

noncomputable section

variable {y y' : ℂ} {p : ℕ}

/-- The zone of a marking. -/
def LevelFrame.zone (F : LevelFrame y p) (J Far : Set ℂ) : Set ℂ := Far ∪ (F.E \ J) ∪ ⋃ j ∈ {j | j + 1 < p}, (F.D (j + 1) \ F.part J (j + 1))

/-- **An invariant marking for two frames**, with its inverse `S`. `J`, `J'` are the small Julia sets around `0`. -/
structure Mark (F : LevelFrame y p) (F' : LevelFrame y' p) (J J' Far : Set ℂ) (T Th S : ℂ → ℂ) : Prop where
  J_comp : IsCompact J
  J_sub : J ⊆ F.E
  J'_sub : J' ⊆ F'.E
  fwd : ∀ z ∈ F.all J, fc y z ∈ F.all J
  fwd' : ∀ z ∈ F'.all J', fc y' z ∈ F'.all J'
  inv : Inv y y' (F.all J) (F'.all J') (F.zone J Far) T Th
  far_neg : ∀ z ∈ Far, -z ∈ Far
  far_disj : ∀ j < p, Disjoint Far (F.D j)
  D_maps : ∀ j < p, ∀ z ∈ F.D j, z ∉ F.all J → T z ∈ F'.D j
  S_cont : ContinuousOn S (F'.all J')ᶜ
  S_maps : MapsTo S (F'.all J')ᶜ (F.all J)ᶜ
  ST : ∀ z ∉ F.all J, S (T z) = z
  TS : ∀ z ∉ F'.all J', T (S z) = z
  S_D : ∀ j < p, ∀ z ∈ F'.D j, z ∉ F'.all J' → S z ∈ F.D j

/-- **A straightened disc.** `V` is the image of `D 0` under the coordinate `χ`, with the inverse `χi`. -/
structure Tube (F : LevelFrame y p) (η : ℂ) (χ χi : ℂ → ℂ) (V : Set ℂ) : Prop where
  mem : η ∈ MandelbrotSet
  cont : ContinuousOn χ (F.D 0)
  maps : MapsTo χ (F.D 0) V
  icont : ContinuousOn χi V
  imaps : MapsTo χi V (F.D 0)
  left : ∀ z ∈ F.D 0, χi (χ z) = z
  right : ∀ w ∈ V, χ (χi w) = w
  conj : ∀ z ∈ F.E, χ ((fc y)^[p] z) = fc η (χ z)
  mem_E : ∀ z ∈ F.D 0, fc η (χ z) ∈ V → z ∈ F.E

namespace LevelFrame

variable (F : LevelFrame y p)

lemma mem_all_iff {J : Set ℂ} (hJ : J ⊆ F.D 0) {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) : z ∈ F.all J ↔ (fc y)^[j] z ∈ J := by
  rw [F.mem_all]
  constructor
  · rintro ⟨i, hi, h⟩
    have hij : i = j := by by_contra hne; exact disjoint_left.1 (F.disj i hi j hj hne) h.1 hz
    subst hij; exact h.2
  · exact fun h => ⟨j, hj, hz, h⟩

lemma mem_all_zero {J : Set ℂ} (hJ : J ⊆ F.D 0) {z : ℂ} (hz : z ∈ F.D 0) : z ∈ F.all J ↔ z ∈ J := F.mem_all_iff hJ F.pos hz

lemma return_E {z : ℂ} (hz : z ∈ F.E) : (fc y)^[p] z ∈ F.D 0 := by
  have h1 : fc y z ∈ F.D (p - 1) := hz
  have h2 := F.iter_map (by have := F.pos; omega) h1
  rw [← Function.iterate_succ_apply, show (p - 1).succ = p by have := F.pos; omega] at h2
  exact h2

include F in
lemma return_eq (z : ℂ) : (fc y)^[p - 1] (fc y z) = (fc y)^[p] z := by
  rw [← Function.iterate_succ_apply, show (p - 1).succ = p by have := F.pos; omega]

end LevelFrame

namespace Mark

variable {F : LevelFrame y p} {F' : LevelFrame y' p} {J J' Far : Set ℂ} {T Th S : ℂ → ℂ} (M : Mark F F' J J' Far T Th S)

include M

lemma D_eq {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : z ∈ F.D (j + 1)) (hP : z ∉ F.all J) : Th z = T z :=
  M.inv.eq z (.inr (mem_iUnion₂.2 ⟨j, hj, hz, fun h => hP (F.mem_all.2 ⟨j + 1, hj, h⟩)⟩))

lemma E_eq {z : ℂ} (hz : z ∈ F.E) (hP : z ∉ J) : Th z = T z := M.inv.eq z (.inl (.inr ⟨hz, hP⟩))

lemma fc_notMem {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : z ∈ F.D (j + 1)) (hP : z ∉ F.all J) : fc y z ∉ F.all J := fun h => by
  have hJ := M.J_sub.trans F.E_sub
  rw [F.mem_all_iff hJ (by omega) (F.map j hj hz), ← Function.iterate_succ_apply] at h
  exact hP ((F.mem_all_iff hJ hj hz).2 h)

/-- On the discs the marking is a conjugacy. -/
lemma conj {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : z ∈ F.D (j + 1)) (hP : z ∉ F.all J) : fc y' (T z) = T (fc y z) := by
  rw [← M.D_eq hj hz hP]; exact M.inv.semi z (M.fc_notMem hj hz hP)

lemma iter_conj {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) (hP : z ∉ F.all J) : (fc y')^[j] (T z) = T ((fc y)^[j] z) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, M.conj hj hz hP, ih (by omega) (F.map j hj hz) (M.fc_notMem hj hz hP)]

lemma iter_conj_symm {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F'.D j) (hP : z ∉ F'.all J') : (fc y)^[j] (S z) = S ((fc y')^[j] z) := by
  have h1 := M.S_D j hj z hz hP
  have h2 := M.S_maps hP
  have h3 := M.iter_conj hj h1 h2
  rw [M.TS z hP] at h3
  have h4 : (fc y)^[j] (S z) ∉ F.all J := fun h => h2 ((F.mem_all_iff (M.J_sub.trans F.E_sub) hj h1).2 ((F.mem_all_zero (M.J_sub.trans F.E_sub) (F.iter_map hj h1)).1 h))
  rw [h3, M.ST _ h4]

end Mark

/-- A disc `{G < s}` is a cell. -/
lemma cell_green {η : ℂ} (hη : η ∈ MandelbrotSet) {s : ℝ} (hs : 0 < s) : Cell {z | green_function η z < s} := by
  have hU : IsOpen {z | green_function η z < s} := isOpen_lt (continuous_green_function η) continuous_const
  have hne : {z | green_function η z < s} ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ isBounded_sublevel (c := η) s)
  obtain ⟨Φ, h1, h2, h3⟩ := MLC.Foundations.Riem.exists_isConformalOntoDisc hU (isSimplyConnected_green hη hs) hne
  have h4 := (MLC.Foundations.Riem.differentiableOn_invFunOn hU h1 h2).continuousOn
  rw [h3] at h4
  have h5 : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ∈ Φ '' {z | green_function η z < s} := fun w hw => by rw [h3]; exact hw
  exact ⟨Function.invFunOn Φ {z | green_function η z < s}, Φ, Metric.ball 0 1, convex_ball 0 1, h4, fun w hw => Function.invFunOn_mem (h5 w hw), h1.continuousOn, fun z hz => h3 ▸ mem_image_of_mem Φ hz, fun z hz => h2.leftInvOn_invFunOn hz⟩

variable {F : LevelFrame y p} {F' : LevelFrame y' p} {η η' : ℂ} {χ χi χ' χi' : ℂ → ℂ} {V V' : Set ℂ}

/-- The coordinate is odd. -/
lemma Tube.neg (X : Tube F η χ χi V) {z : ℂ} (hz : z ∈ F.E) : χ (-z) = -χ z := by
  have hneg : ∀ w ∈ F.E, -w ∈ F.E := fun w hw => by show fc y (-w) ∈ F.D (p - 1); rw [fc_neg]; exact hw
  have key : ∀ w ∈ F.E, w ≠ 0 → χ (-w) = -χ w := fun w hw h0 => by
    have h1 : fc η (χ (-w)) = fc η (χ w) := by
      rw [← X.conj _ (hneg w hw), ← X.conj w hw, ← F.return_eq (-w), ← F.return_eq w, fc_neg]
    rcases fc_eq_iff.1 h1 with h | h
    · have h2 := congrArg χi h
      rw [X.left _ (F.E_sub (hneg w hw)), X.left w (F.E_sub hw)] at h2
      exact absurd (neg_eq_self.1 h2) h0
    · exact h
  by_cases h0 : z = 0
  · subst h0
    -- by continuity
    have o := F.isOpen_E.mem_nhds hz
    have c1 : ContinuousAt χ 0 := X.cont.continuousAt ((F.isOpen 0 F.pos).mem_nhds (F.E_sub hz))
    have c2 : ContinuousAt (fun w => χ (-w) + χ w) 0 := by
      refine ContinuousAt.add ?_ c1
      exact ContinuousAt.comp (g := χ) (f := fun w => -w) (by rwa [neg_zero]) continuous_neg.continuousAt
    have c3 : Tendsto (fun w => χ (-w) + χ w) (𝓝[≠] 0) (𝓝 (χ (-0) + χ 0)) := c2.tendsto.mono_left nhdsWithin_le_nhds
    have c4 : (fun w => χ (-w) + χ w) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds o, self_mem_nhdsWithin] with w h1 h2
      rw [key w h1 h2, neg_add_cancel]
    exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique (c3.congr' c4) tendsto_const_nhds)
  · exact key z hz h0

lemma Tube.ineg (X : Tube F η χ χi V) {w : ℂ} (hw : w ∈ V) (hw' : fc η w ∈ V) : χi (-w) = -χi w := by
  have h1 : χi w ∈ F.E := X.mem_E _ (X.imaps hw) (by rw [X.right w hw]; exact hw')
  have h2 : -χi w ∈ F.E := by show fc y (-χi w) ∈ F.D (p - 1); rw [fc_neg]; exact h1
  have h3 := X.neg h1
  rw [X.right w hw] at h3
  rw [← h3, X.left _ (F.E_sub h2)]

/-- **Substitution in the straightened coordinate.** The marking is `σ₀` in the coordinate; it is changed to `σ`, with the lift `σh`, in the disc `{G ≤ c}`. -/
theorem Tube.subst (X : Tube F η χ χi V) (X' : Tube F' η' χ' χi' V') {J J' Far : Set ℂ} {T Th S : ℂ → ℂ} (M : Mark F F' J J' Far T Th S) (cell : Cell (F.D 0)) (cell' : Cell (F'.D 0))
    {σ₀ σ σh : ℂ → ℂ} {c : ℝ} {B B' : Set ℂ} (hc : ∀ w, green_function η w ≤ 2 * c → w ∈ V) (hc0 : 0 ≤ c) (hJ : ∀ z ∈ J, green_function η (χ z) ≤ c)
    (hann : IsPathConnected (V \ {w | green_function η w ≤ c})) (hBc : IsClosed B) (hB : ∀ w ∈ B, green_function η w ≤ c) (hB' : ∀ w ∈ B', w ∈ V' ∧ (χi' w ∈ J' ∨ ∃ z ∈ F.D 0, z ∉ J ∧ green_function η (χ z) ≤ c ∧ T z = χi' w))
    (hTC : ∀ z ∈ F.E, z ∉ J → green_function η (χ z) ≤ c → T z ∈ F'.E)
    (hT : ∀ z ∈ F.D 0, z ∉ J → T z = χi' (σ₀ (χ z)))
    (σ_cont : ContinuousOn σ (V \ B)) (σ_maps : MapsTo σ (V \ B) (V' \ B')) (σ_eq : ∀ w ∈ V, c < green_function η w → σ w = σ₀ w)
    (σh_cont : ContinuousOn σh {w | w ∈ V ∧ fc η w ∈ V \ B}) (σh_maps : ∀ w ∈ V, fc η w ∈ V \ B → σh w ∈ V') (σh_semi : ∀ w ∈ V, fc η w ∈ V \ B → fc η' (σh w) = σ (fc η w))
    (σh_eq : ∀ w ∈ V, fc η w ∈ V → c < green_function η (fc η w) → σh w = σ₀ w) (σh_odd : ∀ w ∈ V, fc η w ∈ V \ B → σh (-w) = -σh w) :
    Subst F F' (F.all J) (F'.all J') (F.zone J Far) Far T Th S (fun z => χi' (σ (χ z))) (fun z => χi' (σh (χ z))) {z ∈ F.D 0 | green_function η (χ z) ≤ c}
      (J' ∪ T '' {z ∈ F.D 0 | z ∉ J ∧ green_function η (χ z) ≤ c}) {z ∈ F.D 0 | χ z ∈ B} {z ∈ F'.D 0 | χ' z ∈ B'} := by
  have hp := F.pos
  have JD := M.J_sub.trans F.E_sub
  have JD' := M.J'_sub.trans F'.E_sub
  have hG0 : ∀ w, 0 ≤ green_function η w := green_function_nonneg η
  set C : Set ℂ := {z ∈ F.D 0 | green_function η (χ z) ≤ c} with hC
  set C' : Set ℂ := J' ∪ T '' {z ∈ F.D 0 | z ∉ J ∧ green_function η (χ z) ≤ c} with hC'
  have hcV : ∀ w, green_function η w ≤ c → w ∈ V := fun w hw => hc w (by linarith)
  have CD : C ⊆ F.D 0 := fun z hz => hz.1
  have CE : C ⊆ F.E := fun z hz => X.mem_E z hz.1 (hc _ (by rw [green_function_functional_eq]; linarith [hz.2]))
  have JC : J ⊆ C := fun z hz => ⟨JD hz, hJ z hz⟩
  have lvl : IsCompact {w | green_function η w ≤ c} := Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_green_function η) continuous_const) ((isBounded_sublevel (c := η) (c + 1)).subset fun w (hw : green_function η w ≤ c) => by show green_function η w < c + 1; linarith)
  have eC : C = χi '' {w | green_function η w ≤ c} := by
    ext z; constructor
    · exact fun hz => ⟨χ z, hz.2, X.left z hz.1⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : green_function η w ≤ c := hw
      exact ⟨X.imaps (hcV w hw'), by rw [X.right w (hcV w hw')]; exact hw'⟩
  have eA : {z ∈ F.D 0 | χ z ∈ B} = χi '' B := by
    ext z; constructor
    · exact fun hz => ⟨χ z, hz.2, X.left z hz.1⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' := hcV w (hB w hw)
      exact ⟨X.imaps hw', by rw [X.right w hw']; exact hw⟩
  have ret : ∀ z ∈ F.E, χ ((fc y)^[p - 1] (fc y z)) = fc η (χ z) := fun z hz => by rw [F.return_eq, X.conj z hz]
  have retD : ∀ z ∈ F.E, (fc y)^[p - 1] (fc y z) ∈ F.D 0 := fun z hz => by rw [F.return_eq]; exact F.return_E hz
  have hEV : ∀ z ∈ F.E, χ z ∈ V ∧ fc η (χ z) ∈ V := fun z hz => ⟨X.maps (F.E_sub hz), by rw [← ret z hz]; exact X.maps (retD z hz)⟩
  have hEB : ∀ z ∈ F.E, fc y z ∉ F.part {z ∈ F.D 0 | χ z ∈ B} (p - 1) → fc η (χ z) ∈ V \ B := fun z hz h => ⟨(hEV z hz).2, fun e => h ⟨hz, retD z hz, by rw [ret z hz]; exact e⟩⟩
  have hBc' : IsCompact B := lvl.of_isClosed_subset hBc hB
  exact
  { inv := M.inv
    far_Z := fun z hz => .inl (.inl hz)
    far_disj := M.far_disj
    E_Z := fun z hz => .inl (.inr ⟨hz.1, fun h => hz.2 (JC h)⟩)
    D_Z := fun j hj z hz => .inr (mem_iUnion₂.2 ⟨j, hj, hz.1, fun h => hz.2 (F.part_mono JC _ h)⟩)
    C_comp := by rw [eC]; exact lvl.image_of_continuousOn (X.icont.mono hcV)
    C_sub := CE
    C'_sub := by
      rintro w (hw | ⟨z, hz, rfl⟩)
      · exact M.J'_sub hw
      · exact hTC z (CE ⟨hz.1, hz.2.2⟩) hz.2.1 hz.2.2
    A_sub := fun z hz => ⟨hz.1, hB _ hz.2⟩
    A_closed := by rw [eA]; exact (hBc'.image_of_continuousOn (X.icont.mono fun w hw => hcV w (hB w hw))).isClosed
    A'_sub := fun z hz => by
      obtain ⟨h1, h2⟩ := hB' _ hz.2
      rw [X'.left z hz.1] at h2
      rcases h2 with h2 | ⟨u, u1, u2, u3, u4⟩
      · exact .inl h2
      · exact .inr ⟨u, ⟨u1, u2, u3⟩, u4⟩
    P_sub := Subst.all_mono' JC
    P'_sub := Subst.all_mono' subset_union_left
    Z_neg := fun z hz j hj h => by
      rcases hz with (hz | hz) | hz
      · exact disjoint_left.1 (M.far_disj _ hj) (M.far_neg z hz) h.1
      · exact F.neg_notMem_E hj h.1 hz.1
      · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
        exact F.neg_notMem_D hj hi h.1 hz.1
    pull_C := fun z hz h => by
      have h1 : green_function η (χ ((fc y)^[p - 1] (fc y z))) ≤ c := h.2.2
      rw [ret z hz, green_function_functional_eq] at h1
      exact ⟨F.E_sub hz, by linarith [hG0 (χ z)]⟩
    ann := by
      have e : F.D 0 \ C = χi '' (V \ {w | green_function η w ≤ c}) := by
        ext z; constructor
        · exact fun hz => ⟨χ z, ⟨X.maps hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩, X.left z hz.1⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨X.imaps hw.1, fun h => hw.2 (by have := h.2; rwa [X.right w hw.1] at this)⟩
      rw [e]; exact hann.image' (X.icont.mono sdiff_subset)
    cell := cell
    cell' := cell'
    conj := fun j hj z hz hP => M.conj hj hz hP
    D_maps := M.D_maps
    S_cont := M.S_cont
    S_maps := M.S_maps
    ST := M.ST
    TS := M.TS
    S_D := M.S_D
    S_C := fun j hj z hz hP => by
      refine ⟨M.S_D j hj z hz.1 hP, ?_⟩
      rw [M.iter_conj_symm hj hz.1 hP]
      rcases hz.2 with h | ⟨u, hu, h⟩
      · exact absurd ((F'.mem_all_iff JD' hj hz.1).2 h) hP
      · rw [← h, M.ST u fun e => hu.2.1 ((F.mem_all_zero JD hu.1).1 e)]; exact ⟨hu.1, hu.2.2⟩
    ψ_cont := X'.icont.comp (σ_cont.comp (X.cont.mono sdiff_subset) fun z hz => ⟨X.maps hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩) fun z hz => (σ_maps ⟨X.maps hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩).1
    ψ_maps := fun z hz => by
      have h1 := σ_maps ⟨X.maps hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩
      exact ⟨X'.imaps h1.1, fun h => h1.2 (by have := h.2; rwa [X'.right _ h1.1] at this)⟩
    ψ_eq := fun z hz => by
      have h1 : c < green_function η (χ z) := not_le.1 fun h => hz.2 ⟨hz.1, h⟩
      show χi' (σ (χ z)) = T z
      rw [hT z hz.1 (fun h => hz.2 (JC h)), σ_eq _ (X.maps hz.1) h1]
    ψh_cont := X'.icont.comp (σh_cont.comp (X.cont.mono fun z hz => F.E_sub hz.1) fun z hz => ⟨(hEV z hz.1).1, hEB z hz.1 hz.2⟩) fun z hz => σh_maps _ (hEV z hz.1).1 (hEB z hz.1 hz.2)
    ψh_semi := fun z hz h => by
      have h1 := hEB z hz h
      have h2 := σh_maps _ (hEV z hz).1 h1
      have h3 := σh_semi _ (hEV z hz).1 h1
      have h4 : χi' (σh (χ z)) ∈ F'.E := X'.mem_E _ (X'.imaps h2) (by rw [X'.right _ h2, h3]; exact (σ_maps h1).1)
      have h5 := X'.conj _ h4
      rw [X'.right _ h2, h3] at h5
      show fc y' (χi' (σh (χ z))) = F'.g (p - 1) (χi' (σ (χ ((fc y)^[p - 1] (fc y z)))))
      rw [ret z hz, ← h5, X'.left _ (F'.return_E h4), ← F'.return_eq, F'.g_iter (p - 1) (by omega) _ h4]
    ψh_eq := fun z hz h => by
      have h1 : c < green_function η (fc η (χ z)) := not_le.1 fun e => h ⟨hz, retD z hz, by rw [ret z hz]; exact e⟩
      have h2 : z ∉ J := fun e => by
        have h3 := M.fwd z ((F.mem_all_zero JD (JD e)).2 e)
        rw [F.mem_all_iff JD (by omega) (show fc y z ∈ F.D (p - 1) from hz)] at h3
        exact h ⟨hz, JC h3⟩
      show χi' (σh (χ z)) = Th z
      rw [σh_eq _ (hEV z hz).1 (hEV z hz).2 h1, M.E_eq hz h2, hT z (F.E_sub hz) h2]
    ψh_odd := fun z hz h => by
      have h1 := hEB z hz h
      have h2 := σh_maps _ (hEV z hz).1 h1
      show χi' (σh (χ (-z))) = -χi' (σh (χ z))
      rw [X.neg hz, σh_odd _ (hEV z hz).1 h1, X'.ineg h2 (by rw [σh_semi _ (hEV z hz).1 h1]; exact (σ_maps h1).1)] }

end

end MLC.Qc

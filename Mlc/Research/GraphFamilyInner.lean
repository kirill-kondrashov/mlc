import Mlc.Research.YoccozEnergy

/-!
# Inner pieces of depth `1` stay inner, for a family of graphs

A piece of depth `1` *touches* the graph `Γ` if its closure contains a point of `Γ` of a potential `< ρ/2` (`FamTouch`).

`InnerFamily W Γ Θ` is a `GraphFamily` with three more properties: near `Γ` the preimage `f^{-1}(Γ)` is only `Γ`, also for nearby parameters (`sat`), the
points of `Γ` move with the parameter (`lower`), and a piece of depth `1` of a ray that touches `Γ` is the piece of a ray next to `Γ` (`near`). The last
property is the only one that needs a separation theorem.

* `GraphFamily.sat_of_odd`: `sat` holds if `f^{-1}(Γ) ⊆ Γ ∪ -Γ` and `Γ ∩ -Γ = ∅`, so for periodic rays. A graph with preperiodic rays can meet its
  negative; then `sat` is the condition that the graph is saturated (`docs/plans/preperiodic_rays.md`, section 3.4).

* `InnerFamily.touch_eventually`: near a point of `Γ` of a potential `≤ ρ/2` all the pieces of depth `1` touch `Γ`, also for nearby parameters.
* **`InnerFamily.not_touch_of_not_touch`**: if the piece of depth `1` of `f_{c₀}^n(c₀)` does not touch `Γ`, the same holds for `f_x^n(x)` for all `x` in
  the parameter piece `𝒫_{n+1}`.

This is the first half of section 5 of `docs/plans/yoccoz_theorem_proof.md`; step R5 of `docs/plans/finitely_renormalizable.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} {c c₀ : ℂ} {ρ : ℝ}

/-- The piece of depth `1` at `v` touches the graph below the potential `ρ/2`. -/
def FamTouch (Γ : ℂ → Set ℂ) (ρ : ℝ) (c v : ℂ) : Prop := ∃ g ∈ closure (famPiece Γ ρ 1 c v), g ∈ Γ c ∧ green_function c g < ρ / 2

/-- **A family of graphs with control of the pieces of depth `1` next to the graph.** -/
structure InnerFamily (W : Set ℂ) (Γ : ℂ → Set ℂ) (Θ : ℝ → Prop) : Prop extends GraphFamily W Γ Θ where
  sat : ∀ c ∈ W, ∀ g ∈ Γ c, ∀ᶠ q : ℂ × ℂ in 𝓝 (c, g), fc q.1 q.2 ∈ Γ q.1 → q.2 ∈ Γ q.1
  lower : ∀ c ∈ W, ∀ g ∈ Γ c, ∀ δ > 0, ∀ᶠ x in 𝓝 c, ∃ g' ∈ Γ x, dist g' g < δ
  near : ∀ c ∈ W, ∀ ρ, 0 < ρ → green_function c 0 < ρ / 2 → ∀ θ s, ¬ Θ (2 * θ) → eG c < s → s < Real.exp (ρ / 2) → FamTouch Γ ρ c (dynRay c θ s) →
    ∃ θ₀ η, Θ θ₀ ∧ θ₀ < η ∧ (∀ x, θ₀ < x → x ≤ η → ¬ Θ (2 * x)) ∧ dynRay c η s ∈ famPiece Γ ρ 1 c (dynRay c θ s)

/-- **The preimage of the graph near the graph.** If `f^{-1}(Γ) ⊆ Γ ∪ -Γ` and `Γ` does not meet `-Γ`, then `f^{-1}(Γ)` is only `Γ` near a point of `Γ`, also
for nearby parameters. -/
theorem GraphFamily.sat_of_odd (F : GraphFamily W Γ Θ) (hodd : ∀ c ∈ W, ∀ v, fc c v ∈ Γ c → v ∈ Γ c ∨ -v ∈ Γ c) (hdisj : ∀ c ∈ W, ∀ v ∈ Γ c, -v ∉ Γ c)
    (hc : c ∈ W) {g : ℂ} (hg : g ∈ Γ c) : ∀ᶠ q : ℂ × ℂ in 𝓝 (c, g), fc q.1 q.2 ∈ Γ q.1 → q.2 ∈ Γ q.1 := by
  have ht : Tendsto (fun q : ℂ × ℂ => (q.1, -q.2)) (𝓝 (c, g)) (𝓝 (c, -g)) :=
    (by fun_prop : Continuous fun q : ℂ × ℂ => (q.1, -q.2)).tendsto (c, g)
  filter_upwards [ht.eventually (F.joint c hc _ (hdisj c hc g hg)), (continuous_fst.tendsto (c, g)).eventually (F.isOpen.mem_nhds hc)] with q h1 h2 h3
  exact (hodd q.1 h2 q.2 h3).resolve_right h1

lemma mul_paraRayPt (κ φ s : ℝ) : (κ : ℂ) * paraRayPt φ s = paraRayPt φ (κ * s) := by unfold paraRayPt; push_cast; ring

/-- The exterior coordinate of `f_c`, for all `c`. -/
def phiU (q : ℂ × ℂ) : ℂ := bottcherU q.1 (LogChoice q.1) q.2

lemma continuousAt_phiU {q : ℂ × ℂ} (hq : q.2 ∈ Uc q.1) : ContinuousAt phiU q :=
  (continuousOn_phiJoint fun c => (goodLog_choice c).1).continuousAt (isOpen_W.mem_nhds hq)

lemma norm_phiU {q : ℂ × ℂ} (hq : q.2 ∈ Uc q.1) : ‖phiU q‖ = Real.exp (green_function q.1 q.2) := by
  have h1 := log_norm_bottcherU (goodLog_choice q.1).1 hq
  have h2 : 0 < ‖phiU q‖ := (Real.exp_pos _).trans (bottcherU_mem_Omc (goodLog_choice q.1).1 hq)
  rw [← h1]; exact (Real.exp_log h2).symm

lemma phiU_dynRay {x : ℂ} {φ s : ℝ} (hs : eG x < s) : phiU (x, dynRay x φ s) = paraRayPt φ s := (psiU_mem (paraRayPt_mem_Omc hs)).2

lemma critF_mem_famDom {x : ℂ} {N k : ℕ} : (x, critF k x) ∈ famDom Γ ρ N ↔ (x, x) ∈ famDom Γ ρ (N + k) := by
  unfold famDom critF
  simp only [mem_ofPred_eq]
  rw [Function.iterate_add_apply]

/-- **An angle next to a set of angles.** `θ₀` is the last angle of `Ψ` before `θ`, and `η` is so near to it that no `2x`, `θ₀ < x ≤ η`, is an angle of
`Θ`. -/
lemma exists_near_angle_of_finite {Ψ Θ : ℝ → Prop} (hΨ : ∀ x z, {φ | Ψ φ ∧ x ≤ φ ∧ φ ≤ z}.Finite) (hΘ : ∀ x z, {φ | Θ φ ∧ x ≤ φ ∧ φ ≤ z}.Finite)
    (hadd : ∀ φ, Ψ φ → ∀ k : ℤ, Ψ (φ + k)) (hne : ∃ φ, Ψ φ) {θ : ℝ} (hθ : ¬ Ψ θ) :
    ∃ θ₀ η, Ψ θ₀ ∧ θ₀ < η ∧ η ≤ θ ∧ (∀ x, θ₀ < x → x ≤ θ → ¬ Ψ x) ∧ ∀ x, θ₀ < x → x ≤ η → ¬ Θ (2 * x) := by
  have hF := hΨ (θ - 1) θ
  obtain ⟨a, ha⟩ := hne
  have hne : {φ | Ψ φ ∧ θ - 1 ≤ φ ∧ φ ≤ θ}.Nonempty :=
    ⟨a + ⌊θ - a⌋, hadd a ha _, by linarith [Int.lt_floor_add_one (θ - a)], by linarith [Int.floor_le (θ - a)]⟩
  obtain ⟨θ₀, ⟨h0, h1, h2⟩, hmax⟩ := hF.exists_maximal hne
  have hlt : θ₀ < θ := lt_of_le_of_ne h2 fun e => hθ (e ▸ h0)
  have hgap : ∀ x, θ₀ < x → x ≤ θ → ¬ Ψ x := fun x h3 h4 h5 => absurd (hmax ⟨h5, by linarith, h4⟩ h3.le) (not_le.2 h3)
  have hF2 : ({x | Θ (2 * x) ∧ θ₀ ≤ x ∧ x ≤ θ} \ {θ₀}).Finite := by
    refine Finite.sdiff (((hΘ (2 * θ₀) (2 * θ)).preimage (f := fun x : ℝ => 2 * x) fun x _ y _ e => by
      have : 2 * x = 2 * y := e; linarith).subset ?_)
    rintro x ⟨h3, h4, h5⟩
    exact ⟨h3, by show 2 * θ₀ ≤ 2 * x; linarith, by show 2 * x ≤ 2 * θ; linarith⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF2.isClosed.isOpen_compl θ₀ (fun h => h.2 rfl)
  refine ⟨θ₀, θ₀ + min (ε / 2) (θ - θ₀), h0, ?_, by linarith [min_le_right (ε / 2) (θ - θ₀)], hgap, fun x h3 h4 h5 => ?_⟩
  · linarith [lt_min (half_pos hε) (sub_pos.2 hlt)]
  · have h6 := min_le_left (ε / 2) (θ - θ₀)
    have h7 := min_le_right (ε / 2) (θ - θ₀)
    exact hball (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith) ⟨⟨h5, h3.le, by linarith⟩, h3.ne'⟩

/-- A ray next to a ray of the graph touches this ray. -/
lemma GraphFamily.mem_closure_of_near (F : GraphFamily W Γ Θ) (hc : c ∈ W) {θ₀ η s : ℝ} (h1 : θ₀ < η)
    (h2 : ∀ x, θ₀ < x → x ≤ η → ¬ Θ (2 * x)) (hs : eG c < s) (hsρ : s < Real.exp (ρ / 2)) :
    dynRay c θ₀ s ∈ closure (famPiece Γ ρ 1 c (dynRay c η s)) := by
  have hlog : Real.log s < ρ / 2 := (Real.log_lt_iff_lt_exp ((eG_pos c).trans hs)).2 hsρ
  have hcont : Continuous fun φ : ℝ => dynRay c φ s :=
    (continuousOn_dynRay_snd c).comp_continuous (f := fun φ : ℝ => (φ, s)) (by fun_prop) fun φ => ⟨mem_univ _, hs⟩
  have hsub : (fun φ => dynRay c φ s) '' Ioc θ₀ η ⊆ famPiece Γ ρ 1 c (dynRay c η s) := by
    refine (isPreconnected_Ioc.image _ hcont.continuousOn).subset_connectedComponentIn ⟨η, ⟨h1, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (F.dynRay_mem_famDom_iff hc hs).2 ⟨by rw [pow_one]; linarith, by simpa using h2 x hx.1 hx.2⟩
  refine closure_mono hsub ?_
  exact image_closure_subset_closure_image hcont ⟨θ₀, by rw [closure_Ioc h1.ne]; exact ⟨le_rfl, h1.le⟩, rfl⟩

/-- So it touches the graph. -/
lemma GraphFamily.touch_of_near (F : GraphFamily W Γ Θ) (hc : c ∈ W) {θ₀ η s : ℝ} (h0 : Θ θ₀) (h1 : θ₀ < η)
    (h2 : ∀ x, θ₀ < x → x ≤ η → ¬ Θ (2 * x)) (hs : eG c < s) (hsρ : s < Real.exp (ρ / 2)) : FamTouch Γ ρ c (dynRay c η s) :=
  ⟨dynRay c θ₀ s, F.mem_closure_of_near hc h1 h2 hs hsρ, (F.ray c hc _ _ hs).2 h0, by
    rw [green_dynRay hs]; exact (Real.log_lt_iff_lt_exp ((eG_pos c).trans hs)).2 hsρ⟩

/-! ## One touching piece -/

/-- The domain of depth `1` is `{G < ρ/2}` without `f^{-1}(Γ)`. -/
lemma mem_famDom_one {v : ℂ} : (c, v) ∈ famDom Γ ρ 1 ↔ green_function c v < ρ / 2 ∧ fc c v ∉ Γ c := by
  have h1 : (c, v) ∈ famDom Γ ρ 1 ↔ green_function c (fc c v) < ρ ∧ fc c v ∉ Γ c := Iff.rfl
  rw [h1, PuzzleBase.green_fc, lt_div_iff₀ two_pos, mul_comm]

/-- The domain of depth `1` is `{G < ρ/2}` without `Γ` and `-Γ`. -/
lemma mem_famDom_one_iff (hinv : ∀ w ∈ Γ c, fc c w ∈ Γ c) (hodd : ∀ v, fc c v ∈ Γ c → v ∈ Γ c ∨ -v ∈ Γ c) {v : ℂ} :
    (c, v) ∈ famDom Γ ρ 1 ↔ green_function c v < ρ / 2 ∧ v ∉ Γ c ∧ -v ∉ Γ c := by
  have h1 : (c, v) ∈ famDom Γ ρ 1 ↔ green_function c (fc c v) < ρ ∧ fc c v ∉ Γ c := Iff.rfl
  rw [h1, PuzzleBase.green_fc]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨by linarith, fun h4 => h3 (hinv v h4), fun h4 => h3 (by rw [← fc_neg]; exact hinv _ h4)⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨by linarith, fun h5 => (hodd v h5).elim h3 h4⟩

/-- **At most one touching component.** Let `S`, `R` be disjoint closed sets, and let `S ∩ {G < ρ/2}` be connected. In one component of `{G < ρ/2} ∖ S` at
most one component of `{G < ρ/2} ∖ (S ∪ R)` touches `S`: if there are two, neither `S` nor `R` separates them, and so their union does not (Janiszewski's
theorem). -/
theorem component_unique_of_touch (hρ : 0 < ρ) (hG : green_function c 0 < ρ / 2) {S R : Set ℂ} (hS : IsClosed S) (hR : IsClosed R)
    (hSR : ∀ z ∈ S, z ∉ R) (hΓc : IsPreconnected (S ∩ {z | green_function c z < ρ / 2})) {v q : ℂ}
    (hv : ∃ g ∈ closure (connectedComponentIn {z | green_function c z < ρ / 2 ∧ z ∉ S ∧ z ∉ R} v), g ∈ S ∧ green_function c g < ρ / 2)
    (hq : ∃ g ∈ closure (connectedComponentIn {z | green_function c z < ρ / 2 ∧ z ∉ S ∧ z ∉ R} q), g ∈ S ∧ green_function c g < ρ / 2)
    (hs : q ∈ connectedComponentIn {z | green_function c z < ρ / 2 ∧ z ∉ S} v) :
    q ∈ connectedComponentIn {z | green_function c z < ρ / 2 ∧ z ∉ S ∧ z ∉ R} v := by
  set Q : ℂ → Set ℂ := fun w => connectedComponentIn {z | green_function c z < ρ / 2 ∧ z ∉ S ∧ z ∉ R} w with hQ
  obtain ⟨g₁, hg₁, hg₁Γ, hg₁ρ⟩ := hv
  obtain ⟨g₂, hg₂, hg₂Γ, hg₂ρ⟩ := hq
  have hdom : ∀ {w x : ℂ}, x ∈ Q w → green_function c x < ρ / 2 ∧ x ∉ S ∧ x ∉ R := fun {w x} hx => connectedComponentIn_subset _ _ hx
  have hv1 : v ∈ Q v := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 (closure_nonempty_iff.1 ⟨g₁, hg₁⟩))
  have hq1 : q ∈ Q q := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 (closure_nonempty_iff.1 ⟨g₂, hg₂⟩))
  have hGc := continuous_green_function c
  -- the ring `T`
  set T : Set ℂ := {z | ρ / 2 ≤ green_function c z ∧ green_function c z ≤ ρ} with hT
  have hsub : ∀ {X : Set ℂ}, IsClosed X → (∀ z ∈ X, green_function c z ≤ ρ) → IsCompact X := fun {X} hS hb =>
    (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset hS fun z hz => by
      rw [mem_closedBall, dist_zero_right]; exact norm_le_of_green_le c (hb z hz)
  have hTcl : IsClosed T := (isClosed_le continuous_const hGc).inter (isClosed_le hGc continuous_const)
  have hTc : IsPreconnected T := by
    have e : T = (fun q : ℝ × ℝ => dynRay c q.1 q.2) '' (univ ×ˢ Icc (Real.exp (ρ / 2)) (Real.exp ρ)) := by
      have hlev : ∀ s, Real.exp (ρ / 2) ≤ s → eG c < s := fun s hs => (Real.exp_lt_exp.2 hG).trans_le hs
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨φ, hφ⟩ := exists_dynRay_eq (c := c) (z := z) (hG.trans_le h1)
        exact ⟨(φ, _), ⟨mem_univ _, Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩, hφ⟩
      · rintro ⟨⟨φ, s⟩, ⟨-, h1, h2⟩, rfl⟩
        show ρ / 2 ≤ green_function c (dynRay c φ s) ∧ green_function c (dynRay c φ s) ≤ ρ
        have hs0 : 0 < s := (Real.exp_pos _).trans_le h1
        rw [green_dynRay (hlev s h1)]
        exact ⟨(Real.le_log_iff_exp_le hs0).2 h1, (Real.log_le_iff_le_exp hs0).2 h2⟩
    rw [e]
    exact ((convex_univ.prod (convex_Icc _ _)).isPreconnected).image _ ((continuousOn_dynRay_snd c).mono fun q hq =>
      ⟨mem_univ _, (Real.exp_lt_exp.2 hG).trans_le hq.2.1⟩)
  set A : Set ℂ := (S ∩ {z | green_function c z ≤ ρ}) ∪ T with hA
  set B : Set ℂ := (R ∩ {z | green_function c z ≤ ρ}) ∪ T with hB
  have hAc : IsCompact A := (hsub (hS.inter (isClosed_le hGc continuous_const)) fun z hz => hz.2).union (hsub hTcl fun z hz => hz.2)
  have hBc : IsCompact B := (hsub (hR.inter (isClosed_le hGc continuous_const)) fun z hz => hz.2).union (hsub hTcl fun z hz => hz.2)
  have hABi : A ∩ B = T := by
    ext z
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact (hSR _ h1.1 h2.1).elim
      · exact h2
      · exact h1
      · exact h1
    · exact fun hz => ⟨Or.inr hz, Or.inr hz⟩
  have hnT : ∀ {z}, green_function c z < ρ / 2 → z ∉ T := fun hz h' => absurd h'.1 (not_le.2 hz)
  -- `Γ` does not separate `v` from `q`
  have hsA : q ∈ connectedComponentIn Aᶜ v := by
    refine connectedComponentIn_mono v ?_ hs
    intro z hz
    rintro (h1 | h1)
    · exact hz.2 h1.1
    · exact hnT hz.1 h1
  -- `-Γ` does not separate them, as both pieces touch `Γ`
  have hpiece : ∀ {w g}, g ∈ closure (Q w) → IsPreconnected (insert g (Q w)) := fun {w g} hg =>
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hg subset_closure)
  have hSc : IsPreconnected (insert g₁ (Q v) ∪ (S ∩ {z | green_function c z < ρ / 2}) ∪ insert g₂ (Q q)) :=
    IsPreconnected.union g₂ (Or.inr ⟨hg₂Γ, hg₂ρ⟩) (mem_insert _ _)
      (IsPreconnected.union g₁ (mem_insert _ _) ⟨hg₁Γ, hg₁ρ⟩ (hpiece hg₁) hΓc) (hpiece hg₂)
  have hΓB : ∀ z ∈ S, green_function c z < ρ / 2 → z ∉ B := by
    rintro z h1 h2 (h3 | h3)
    · exact hSR _ h1 h3.1
    · exact hnT h2 h3
  have hPB : ∀ {w z}, z ∈ Q w → z ∉ B := by
    rintro w z hz (h3 | h3)
    · exact (hdom hz).2.2 h3.1
    · exact hnT (hdom hz).1 h3
  have hsB : q ∈ connectedComponentIn Bᶜ v := by
    refine hSc.subset_connectedComponentIn (Or.inl (Or.inl (mem_insert_of_mem _ hv1))) ?_ (Or.inr (mem_insert_of_mem _ hq1))
    rintro z (((rfl | hz) | hz) | (rfl | hz))
    · exact hΓB _ hg₁Γ hg₁ρ
    · exact hPB hz
    · exact hΓB z hz.1 hz.2
    · exact hΓB _ hg₂Γ hg₂ρ
    · exact hPB hz
  have hnA : ∀ {w z}, z ∈ Q w → z ∉ A := by
    rintro w z hz (h3 | h3)
    · exact (hdom hz).2.1 h3.1
    · exact hnT (hdom hz).1 h3
  have hJ := MLC.Foundations.Wind.janiszewski hAc hBc (by rw [hABi]; exact hTc) (hnA hv1) (hPB hv1) (hnA hq1) (hPB hq1) hsA hsB
  -- the component is below the level `ρ/2`
  have hvAB : v ∈ (A ∪ B)ᶜ := fun h' => h'.elim (hnA hv1) (hPB hv1)
  set C := connectedComponentIn (A ∪ B)ᶜ v with hC
  have hCl : C ⊆ {z | green_function c z < ρ / 2} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_lt hGc continuous_const) (isOpen_lt continuous_const hGc)
      (disjoint_left.2 fun z (h1 : green_function c z < ρ / 2) (h2 : ρ < green_function c z) => by linarith) (fun z hz => ?_)
      ⟨v, mem_connectedComponentIn hvAB, (hdom hv1).1⟩
    by_contra hno
    rw [mem_union, not_or] at hno
    exact connectedComponentIn_subset _ _ hz (Or.inl (Or.inr ⟨not_lt.1 hno.1, not_lt.1 hno.2⟩))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hvAB) (fun z hz => ?_) hJ
  have h1 : green_function c z < ρ / 2 := hCl hz
  have h2 := connectedComponentIn_subset _ _ hz
  exact ⟨h1, fun h3 => h2 (Or.inl (Or.inl ⟨h3, by show green_function c z ≤ ρ; linarith⟩)),
    fun h3 => h2 (Or.inr (Or.inl ⟨h3, by show green_function c z ≤ ρ; linarith⟩))⟩

namespace InnerFamily

/-- An inner family over a smaller open set. -/
lemma mono (F : InnerFamily W Γ Θ) {U : Set ℂ} (hU : IsOpen U) (h : U ⊆ W) : InnerFamily U Γ Θ :=
  ⟨F.toGraphFamily.mono hU h, fun c hc => F.sat c (h hc), fun c hc => F.lower c (h hc), fun c hc => F.near c (h hc)⟩

/-! ## Near the graph all pieces touch it -/

/-- Near a point of the graph of a potential `< ρ/2` all the pieces of depth `1` touch the graph. -/
theorem touch_eventually_of_lt (F : InnerFamily W Γ Θ) (hc₀W : c₀ ∈ W) {g : ℂ} (hg : g ∈ Γ c₀) (hgρ : green_function c₀ g < ρ / 2) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), q ∈ famDom Γ ρ 1 → FamTouch Γ ρ q.1 q.2 := by
  have e1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), green_function q.1 q.2 < ρ / 2 := (continuous_green_joint.tendsto (c₀, g)).eventually (gt_mem_nhds hgρ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (F.sat c₀ hc₀W g hg))
  -- the graph of a nearby parameter meets the ball
  have e3 : ∀ᶠ x in 𝓝 c₀, x ∈ W ∧ ∃ g' ∈ Γ x, dist g' g < δ := by
    filter_upwards [F.isOpen.mem_nhds hc₀W, F.lower c₀ hc₀W g hg δ hδ] with x h1 h2 using ⟨h1, h2⟩
  filter_upwards [ball_mem_nhds (c₀, g) hδ, (continuous_fst.tendsto (c₀, g)).eventually e3] with ⟨x, v⟩ hq ⟨hx, g', hg', hgd⟩ hv
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
  have hb : ∀ w, dist w g < δ → green_function x w < ρ / 2 ∧ (fc x w ∈ Γ x → w ∈ Γ x) := fun w hw =>
    hball (x, w) (by rw [mem_ball, Prod.dist_eq]; exact max_lt hq.1 hw)
  set γ : ℝ → ℂ := fun t => AffineMap.lineMap v g' t with hγ
  have hγc : Continuous γ := AffineMap.lineMap_continuous
  have hγb : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) g < δ := fun t ht =>
    (convex_ball g δ).segment_subset hq.2 hgd (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
  have hcl : IsClosed (Γ x) := F.closed x hx
  -- the first point of the segment on the graph
  set Z : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Γ x with hZ
  have hZc : IsCompact Z := isCompact_Icc.inter_right (hcl.preimage hγc)
  have hZn : Z.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by show γ 1 ∈ Γ x; simpa [hγ] using hg'⟩
  obtain ⟨t₀, ⟨ht₀, ht₀Γ⟩, hmin⟩ := hZc.exists_isLeast hZn
  have hvΓ : fc x v ∉ Γ x := (mem_famDom_one.1 hv).2
  have ht₀0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun e => hvΓ (F.inv x hx _ (by
    have : γ t₀ ∈ Γ x := ht₀Γ
    rw [← e] at this; simpa [hγ] using this))
  have hsub : γ '' Ico 0 t₀ ⊆ famPiece Γ ρ 1 x v := by
    refine (isPreconnected_Ico.image _ hγc.continuousOn).subset_connectedComponentIn ⟨0, ⟨le_rfl, ht₀0⟩, by simp [hγ]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht₀.2⟩
    obtain ⟨q1, q2⟩ := hb _ (hγb t ht')
    exact mem_famDom_one.2 ⟨q1, fun h1 => absurd (hmin ⟨ht', q2 h1⟩) (not_le.2 ht.2)⟩
  refine ⟨γ t₀, closure_mono hsub ?_, ht₀Γ, (hb _ (hγb t₀ ht₀)).1⟩
  have h1 : t₀ ∈ closure (Ico 0 t₀) := by rw [closure_Ico ht₀0.ne]; exact ⟨ht₀0.le, le_rfl⟩
  exact image_closure_subset_closure_image hγc ⟨t₀, h1, rfl⟩

lemma famTouch_congr {v w : ℂ} (hw : w ∈ famPiece Γ ρ 1 c v) (ht : FamTouch Γ ρ c w) : FamTouch Γ ρ c v := by
  obtain ⟨g, h1, h2⟩ := ht
  have e : famPiece Γ ρ 1 c v = famPiece Γ ρ 1 c w := connectedComponentIn_eq hw
  exact ⟨g, by rw [e]; exact h1, h2⟩

/-- A ray of the domain of depth `1` stays in one piece between two levels. -/
lemma ray_piece_one (F : InnerFamily W Γ Θ) (hc : c ∈ W) {φ s t : ℝ} (hφ : ¬ Θ (2 * φ)) (hs : eG c < s) (ht : eG c < t) (hsρ : s < Real.exp (ρ / 2))
    (htρ : t < Real.exp (ρ / 2)) : dynRay c φ t ∈ famPiece Γ ρ 1 c (dynRay c φ s) := by
  refine (isPreconnected_uIcc.image (dynRay c φ) ((continuousOn_dynRay_level c φ).mono fun u hu => ?_)).subset_connectedComponentIn
    ⟨s, left_mem_uIcc, rfl⟩ ?_ ⟨t, right_mem_uIcc, rfl⟩
  · exact (lt_min hs ht).trans_le hu.1
  · rintro _ ⟨u, hu, rfl⟩
    have h1 : eG c < u := (lt_min hs ht).trans_le hu.1
    refine (F.dynRay_mem_famDom_iff hc h1).2 ⟨?_, by simpa using hφ⟩
    have h2 : Real.log u < ρ / 2 := (Real.log_lt_iff_lt_exp ((eG_pos c).trans h1)).2 (hu.2.trans_lt (max_lt hsρ htρ))
    rw [pow_one]; linarith

/-- **Near a point of the graph of a potential `≤ ρ/2` all the pieces of depth `1` touch the graph**, for a parameter of `M`. -/
theorem touch_eventually (F : InnerFamily W Γ Θ) (hc₀W : c₀ ∈ W) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) {g : ℂ} (hg : g ∈ Γ c₀)
    (hgρ : green_function c₀ g ≤ ρ / 2) : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), q ∈ famDom Γ ρ 1 → FamTouch Γ ρ q.1 q.2 := by
  rcases hgρ.lt_or_eq with hlt | heq
  · exact F.touch_eventually_of_lt hc₀W hg hlt
  -- `g` is on a ray at the level `ρ/2`: go down to the level `ρ/4` along the rays
  have hG0 : green_function c₀ 0 = 0 := (green_function_eq_zero_iff_mem_K c₀ 0).2 (zero_mem_K hc₀)
  have hG1 : eG c₀ = 1 := by unfold eG; rw [hG0, Real.exp_zero]
  have hgU : g ∈ Uc c₀ := by show green_function c₀ 0 < green_function c₀ g; rw [hG0, heq]; linarith
  set κ : ℝ := Real.exp (-(ρ / 4)) with hκ
  have hΦc : ContinuousAt phiU (c₀, g) := continuousAt_phiU hgU
  set low : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, psiU q.1 (κ * phiU q)) with hlow
  have hdom : (c₀, (κ : ℂ) * phiU (c₀, g)) ∈ Dom := by
    show Real.exp (green_function c₀ 0) < ‖(κ : ℂ) * phiU (c₀, g)‖
    rw [norm_mul, norm_phiU (q := (c₀, g)) hgU, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, heq, ← Real.exp_add, hG0]
    exact Real.exp_lt_exp.2 (by linarith)
  have hlowc : Tendsto low (𝓝 (c₀, g)) (𝓝 (low (c₀, g))) := by
    have c1 : ContinuousAt (fun q : ℂ × ℂ => (q.1, (κ : ℂ) * phiU q)) (c₀, g) := continuousAt_fst.prodMk (continuousAt_const.mul hΦc)
    have c2 : ContinuousAt (fun q : ℂ × ℂ => psiU q.1 q.2) (c₀, (κ : ℂ) * phiU (c₀, g)) := continuousOn_psiU.continuousAt (isOpen_Dom.mem_nhds hdom)
    exact continuousAt_fst.prodMk (ContinuousAt.comp (g := fun q : ℂ × ℂ => psiU q.1 q.2) (f := fun q : ℂ × ℂ => (q.1, (κ : ℂ) * phiU q)) c2 c1)
  -- the lower point is on the graph
  have hg' : (low (c₀, g)).2 ∈ Γ c₀ ∧ green_function c₀ (low (c₀, g)).2 < ρ / 2 := by
    obtain ⟨φ, hφ⟩ := exists_dynRay_eq hgU
    set s := Real.exp (green_function c₀ g) with hs
    have hs1 : eG c₀ < s := Real.exp_lt_exp.2 hgU
    have hκs : κ * s = Real.exp (ρ / 4) := by rw [hκ, hs, heq, ← Real.exp_add]; congr 1; ring
    have hs2 : eG c₀ < κ * s := by rw [hκs, hG1]; exact Real.one_lt_exp_iff.2 (by linarith)
    have e : (low (c₀, g)).2 = dynRay c₀ φ (κ * s) := by
      show psiU c₀ (κ * phiU (c₀, g)) = psiU c₀ (paraRayPt φ (κ * s))
      rw [← mul_paraRayPt, ← phiU_dynRay hs1, hφ]
    rw [e]
    refine ⟨(F.ray c₀ hc₀W _ _ hs2).2 ((F.ray c₀ hc₀W _ _ hs1).1 (by rw [hφ]; exact hg)), ?_⟩
    rw [green_dynRay hs2, hκs, Real.log_exp]; linarith
  have hT := F.touch_eventually_of_lt (ρ := ρ) hc₀W hg'.1 hg'.2
  have e1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), q.2 ∈ Uc q.1 := isOpen_W.mem_nhds hgU
  have e2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, g), (q.1, (κ : ℂ) * phiU q) ∈ Dom :=
    (continuousAt_fst.prodMk (continuousAt_const.mul hΦc)).eventually (isOpen_Dom.mem_nhds hdom)
  filter_upwards [hlowc.eventually hT, e1, e2, (continuous_fst.tendsto (c₀, g)).eventually (F.isOpen.mem_nhds hc₀W)]
    with ⟨x, v⟩ q1 q2 q3 hx hv
  obtain ⟨φ, hφ⟩ : ∃ φ, dynRay x φ (Real.exp (green_function x v)) = v := exists_dynRay_eq q2
  set s := Real.exp (green_function x v) with hs
  have hs1 : eG x < s := Real.exp_lt_exp.2 q2
  have e : (low (x, v)).2 = dynRay x φ (κ * s) := by
    show psiU x (κ * phiU (x, v)) = psiU x (paraRayPt φ (κ * s))
    rw [← mul_paraRayPt, ← phiU_dynRay hs1, hφ]
  have hs2 : eG x < κ * s := by
    have : Real.exp (green_function x 0) < ‖(κ : ℂ) * phiU (x, v)‖ := q3
    rwa [norm_mul, norm_phiU (q := (x, v)) q2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
  have hvD := hv
  rw [← hφ] at hvD
  obtain ⟨d1, d2⟩ := (F.dynRay_mem_famDom_iff hx hs1).1 hvD
  rw [pow_one] at d1 d2
  have hsρ : s < Real.exp (ρ / 2) := (Real.log_lt_iff_lt_exp (Real.exp_pos _)).1 (by linarith)
  have hκ1 : κ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsρ' : κ * s < Real.exp (ρ / 2) := (mul_le_of_le_one_left (Real.exp_pos _).le hκ1).trans_lt hsρ
  have hmem := F.ray_piece_one (ρ := ρ) hx d2 hs1 hs2 hsρ hsρ'
  rw [hφ, ← e] at hmem
  refine famTouch_congr hmem (q1 ?_)
  have : (low (x, v)).2 ∈ {w | (x, w) ∈ famDom Γ ρ 1} := connectedComponentIn_subset _ _ hmem
  exact this

/-! ## Inner stays inner -/

/-- **An inner piece stays inner over the parameter piece.** -/
theorem not_touch_of_not_touch (F : InnerFamily W Γ Θ) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) {n : ℕ} (h0 : ¬ FamTouch Γ ρ c₀ (critF n c₀)) {x : ℂ}
    (hx : x ∈ famParaPiece Γ ρ W (n + 1) c₀) : ¬ FamTouch Γ ρ x (critF n x) := by
  set Pn := famParaPiece Γ ρ W (n + 1) c₀ with hPP
  have hPPc : IsPreconnected Pn := isPreconnected_connectedComponentIn
  have hsub : ∀ z ∈ Pn, z ∈ W ∧ (z, z) ∈ famDom Γ ρ (n + 1) := fun z hz => connectedComponentIn_subset _ _ hz
  have hc₀Pn : c₀ ∈ Pn := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩)
  have h1D : ∀ z ∈ Pn, (z, critF n z) ∈ famDom Γ ρ 1 := fun z hz => critF_mem_famDom.2 (by rw [add_comm]; exact (hsub z hz).2)
  have hv1 : ∀ z ∈ Pn, (z, z) ∈ famDom Γ ρ 1 := fun z hz => by
    have key : ∀ k, (z, z) ∈ famDom Γ ρ (k + 1) → (z, z) ∈ famDom Γ ρ 1 := fun k => by
      induction k with
      | zero => exact id
      | succ k ih => exact fun h' => ih ((F.base (hsub z hz).1 hρ).domain_succ_subset _ h')
    exact key n (hsub z hz).2
  -- a fixed level
  set s := Real.exp (ρ / 3) with hs
  have hsG : ∀ z ∈ Pn, eG z < s ∧ green_function z 0 < ρ / 2 := fun z hz => by
    have h1 : green_function z (fc z z) < ρ := (hv1 z hz).1
    have h2 := PuzzleBase.green_fc (c := z) 0
    rw [fc_zero_eq] at h2
    rw [PuzzleBase.green_fc] at h1
    exact ⟨Real.exp_lt_exp.2 (by linarith), by linarith⟩
  have hsρ : s < Real.exp (ρ / 2) := Real.exp_lt_exp.2 (by linarith)
  have hslog : Real.log s = ρ / 3 := by rw [hs, Real.log_exp]
  have hrayD : ∀ {φ}, ¬ Θ (2 * φ) → ∀ z ∈ Pn, (z, dynRay z φ s) ∈ famDom Γ ρ 1 := fun hφ z hz =>
    (F.dynRay_mem_famDom_iff (hsub z hz).1 (hsG z hz).1).2 ⟨by rw [pow_one, hslog]; linarith, by simpa using hφ⟩
  -- relations of moving points are constant over `Pn`
  have hconst : ∀ f g : ℂ → ℂ, (∀ z ∈ Pn, ContinuousAt f z) → (∀ z ∈ Pn, ContinuousAt g z) → (∀ z ∈ Pn, (z, f z) ∈ famDom Γ ρ 1) →
      (∀ z ∈ Pn, (z, g z) ∈ famDom Γ ρ 1) → ∀ z ∈ Pn, g z ∈ famPiece Γ ρ 1 z (f z) → ∀ w ∈ Pn, g w ∈ famPiece Γ ρ 1 w (f w) := by
    intro f g hf hg hfD hgD z hz hgz
    refine PairAngles.forall_of_locally_constant hPPc (S := fun z => g z ∈ famPiece Γ ρ 1 z (f z)) (fun w hw => ?_) hz hgz
    have ht : Tendsto (fun z => (z, f z, g z)) (𝓝 w) (𝓝 (w, f w, g w)) := continuousAt_id.prodMk ((hf w hw).prodMk (hg w hw))
    by_cases hS : g w ∈ famPiece Γ ρ 1 w (f w)
    · filter_upwards [ht.eventually (F.mem_piece_eventually (hsub w hw).1 hρ hS)] with z hz using ⟨fun _ => hS, fun _ => hz⟩
    · filter_upwards [ht.eventually (F.not_mem_piece_eventually (hsub w hw).1 hρ (hv1 w hw) (hfD w hw) (hgD w hw) hS)] with z hz
      exact ⟨fun h' => (hz h').elim, fun h' => (hS h').elim⟩
  have hFc : ∀ z ∈ Pn, ContinuousAt (critF n) z := fun z _ => (differentiable_critF n z).continuousAt
  have hRc : ∀ φ, ∀ z ∈ Pn, ContinuousAt (fun z => dynRay z φ s) z := fun φ z hz => continuousAt_dynRay_param (hsG z hz).1
  -- an angle of the piece at `c₀`
  obtain ⟨θ, hθ, hθP⟩ : ∃ θ, ¬ Θ (2 * θ) ∧ dynRay c₀ θ s ∈ famPiece Γ ρ 1 c₀ (critF n c₀) := by
    have hcW := (hsub c₀ hc₀Pn).1
    set B := F.base hcW hρ with hB
    have hu : critF n c₀ ∈ B.domain 1 := h1D c₀ hc₀Pn
    have hfu : fc c₀ (critF n c₀) ∈ B.domain 0 := by rw [B.domain_succ] at hu; exact hu
    have hG0 : green_function c₀ 0 = 0 := (green_function_eq_zero_iff_mem_K c₀ 0).2 (zero_mem_K hc₀)
    obtain ⟨φ, t, ht, -, -, hmem⟩ := F.point c₀ hcW ρ hρ (by rw [hG0]; exact hρ) _ hfu
    have hmem : dynRay c₀ φ t ∈ B.piece 0 (fc c₀ (critF n c₀)) := hmem
    rw [← B.image_piece_succ hu] at hmem
    obtain ⟨w, hw, e⟩ := hmem
    have hwG : green_function c₀ 0 < green_function c₀ w := by
      have h1 := PuzzleBase.green_fc (c := c₀) w
      rw [e, green_dynRay ht] at h1
      have h2 := Real.log_pos ((one_le_eG c₀).trans_lt ht)
      rw [hG0]; linarith
    obtain ⟨θ, hθ⟩ := exists_dynRay_eq hwG
    have ht' : eG c₀ < Real.exp (green_function c₀ w) := Real.exp_lt_exp.2 hwG
    have hwD : (c₀, dynRay c₀ θ (Real.exp (green_function c₀ w))) ∈ famDom Γ ρ 1 := by rw [hθ]; exact B.piece_subset_domain _ _ hw
    obtain ⟨d1, d2⟩ := (F.dynRay_mem_famDom_iff hcW ht').1 hwD
    rw [pow_one] at d1 d2
    refine ⟨θ, d2, ?_⟩
    have h3 := F.ray_piece_one (ρ := ρ) hcW d2 ht' (hsG c₀ hc₀Pn).1 ((Real.log_lt_iff_lt_exp (Real.exp_pos _)).1 (by linarith)) hsρ
    rw [hθ] at h3
    have e2 : famPiece Γ ρ 1 c₀ w = famPiece Γ ρ 1 c₀ (critF n c₀) := (connectedComponentIn_eq hw).symm
    rwa [e2] at h3
  intro ht
  have hxW := (hsub x hx).1
  -- at `x` the piece of `θ` touches, so it is the piece of a ray `η` next to the graph
  have hθx := hconst (critF n) (fun z => dynRay z θ s) hFc (hRc θ) h1D (hrayD hθ) c₀ hc₀Pn hθP x hx
  have hθx' : critF n x ∈ famPiece Γ ρ 1 x (dynRay x θ s) := by
    have e : famPiece Γ ρ 1 x (critF n x) = famPiece Γ ρ 1 x (dynRay x θ s) := connectedComponentIn_eq hθx
    rw [← e]; exact mem_connectedComponentIn (h1D x hx)
  obtain ⟨θ₀, η, a0, a1, a4, hηx⟩ := F.near x hxW ρ hρ (hsG x hx).2 θ s hθ (hsG x hx).1 hsρ (famTouch_congr hθx' ht)
  -- so it is the piece of `η` at `c₀`, which touches
  have hη : ¬ Θ (2 * η) := a4 η a1 le_rfl
  have hη₀ := hconst (fun z => dynRay z θ s) (fun z => dynRay z η s) (hRc θ) (hRc η) (hrayD hθ) (hrayD hη) x hx hηx c₀ hc₀Pn
  exact h0 (famTouch_congr hθP (famTouch_congr hη₀ (F.touch_of_near (hsub c₀ hc₀Pn).1 a0 a1 a4 (hsG c₀ hc₀Pn).1 hsρ)))

end InnerFamily

end

end MLC.Quadratic

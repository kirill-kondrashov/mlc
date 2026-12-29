import MlcUnconditional.Recoord
import MlcUnconditional.NextLevel

/-!
# The induction step over the levels, with the dilatation

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "All levels". No code of Kurik, no result of Jaswal.

* `qcAt_subst`: the dilatation of a marking after a substitution.
* `Tube.compTube`: the straightening of the disc of the next level.
* `LevelData`: a pair of frames with straightenings and a marking that is the conjugacy `χ'⁻¹ ∘ B ∘ χ` in the disc `D 0`, with a bound of the dilatation.
* **`LevelData.step`**: from one level to the next, with a bound of the dilatation in the discs that does not depend on the bound at the level before.
-/

open Set Filter Topology Complex NoWanderingDomains
open scoped Real

namespace MLC.Qc

open MLC.Quadratic MLC.Research

noncomputable section

variable {y y' : ℂ} {p m : ℕ} {F : LevelFrame y p} {F' : LevelFrame y' p}

lemma differentiable_iter (y : ℂ) (j : ℕ) : Differentiable ℂ (fc y)^[j] := by
  induction j with
  | zero => exact differentiable_id
  | succ j ih =>
    rw [Function.iterate_succ]
    exact ih.comp (Quadratic.differentiable_fc y)

namespace LevelFrame

variable (F : LevelFrame y p)

lemma injOn_iter {j : ℕ} (hj : j < p) : InjOn (fc y)^[j] (F.D j) := fun a ha b hb e => by rw [← F.g_iter j hj a ha, e, F.g_iter j hj b hb]

lemma deriv_iter_ne {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) : deriv (fc y)^[j] z ≠ 0 :=
  MLC.Foundations.Riem.deriv_ne_zero_of_injOn (F.isOpen j hj) (differentiable_iter y j).differentiableOn (F.injOn_iter hj) hz

lemma qcAt_iter {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) : QcAt 0 (fc y)^[j] z :=
  qcAt_of_holo ((differentiable_iter y j).analyticAt z) (F.deriv_iter_ne hj hz)

lemma qcAt_g {j : ℕ} (hj : j < p) {w : ℂ} (hw : w ∈ F.D 0) : QcAt 0 (F.g j) w := by
  have o := F.isOpen 0 F.pos
  have hd : DifferentiableOn ℂ (F.g j) (F.D 0) := fun u hu => by
    have h1 : HasDerivAt (F.g j) (deriv (fc y)^[j] (F.g j u))⁻¹ u :=
      HasDerivAt.of_local_left_inverse ((F.g_cont j hj).continuousAt (o.mem_nhds hu)) ((differentiable_iter y j).differentiableAt.hasDerivAt) (F.deriv_iter_ne hj (F.g_map j hj hu)) (by filter_upwards [o.mem_nhds hu] with v hv using F.iter_g j hj v hv)
    exact h1.differentiableAt.differentiableWithinAt
  have hi : InjOn (F.g j) (F.D 0) := fun a ha b hb e => by rw [← F.iter_g j hj a ha, e, F.iter_g j hj b hb]
  exact qcAt_of_holo (hd.analyticAt (o.mem_nhds hw)) (MLC.Foundations.Riem.deriv_ne_zero_of_injOn o hd hi hw)

end LevelFrame

/-- The dilatation of the inverse at a point. -/
lemma dil_inverse {H g : ℂ → ℂ} {k : ℝ} {w : ℂ} (hg : ∀ w, H (g w) = w) (dH : DifferentiableAt ℝ H (g w)) (dg : DifferentiableAt ℝ g w) (nH : dz H (g w) ≠ 0) (lH : ‖dzbar H (g w)‖ ≤ k * ‖dz H (g w)‖) : ‖dzbar g w‖ ≤ k * ‖dz g w‖ := by
  obtain ⟨-, c2⟩ := dz_comp dH dg
  have e : H ∘ g = id := funext hg
  have i2 : dzbar (H ∘ g) w = 0 := by
    rw [e, dzbar, fderiv_id]
    simp only [ContinuousLinearMap.id_apply]
    linear_combination ((1 / 2) : ℂ) * Complex.I_sq
  rw [i2] at c2
  have hn : ‖dz H (g w)‖ * ‖dzbar g w‖ = ‖dzbar H (g w)‖ * ‖dz g w‖ := by
    have := congrArg norm (eq_neg_of_add_eq_zero_left c2.symm)
    rwa [norm_neg, norm_mul, norm_mul, Complex.norm_conj] at this
  have h1 : ‖dz H (g w)‖ * ‖dzbar g w‖ ≤ ‖dz H (g w)‖ * (k * ‖dz g w‖) := by
    rw [hn]
    calc _ ≤ k * ‖dz H (g w)‖ * ‖dz g w‖ := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 nH)

/-- **The inverse** has the same dilatation. -/
theorem QcAt.inverse {κ : ℝ} {T S : ℂ → ℂ} {w : ℂ} (h : QcAt κ T (S w)) (hS : ContinuousAt S w) (hTS : ∀ᶠ u in 𝓝 w, T (S u) = u) : QcAt κ S w := by
  obtain ⟨g, b, h1, h2, U, hU, h3⟩ := h
  have gh := h1.1.1
  set gi : ℂ → ℂ := ⇑(gh.homeomorph g).symm with hgi
  have e1 : ∀ z, gi (g z) = z := fun z => (gh.homeomorph g).symm_apply_apply z
  have e2 : ∀ z, g (gi z) = z := fun z => (gh.homeomorph g).apply_symm_apply z
  have q1 := geometric h1
  obtain ⟨b', -, h4⟩ := isQCAnalytic_of_isQCGeometric q1.1 (isQCGeometric_inv_of_isQCGeometric q1)
  have e3 : S =ᶠ[𝓝 w] gi := by
    filter_upwards [hS.eventually h2, hTS] with u hu hu'
    rw [← e1 (S u), ← hu, hu']
  have cgi : Continuous gi := (gh.homeomorph g).symm.continuous
  refine ⟨gi, b', h4, e3, gi ⁻¹' U, cgi.continuousAt.preimage_mem_nhds (by rw [← e3.self_of_nhds]; exact hU), ?_⟩
  have a1 := ae_of_ae_inverse h1 e2 ((IsQCAnalytic.ae_differentiableAt h1).and (h1.1.2.and h3))
  filter_upwards [a1, IsQCAnalytic.ae_differentiableAt h4] with u ⟨b1, b2, b3⟩ b4 hu
  exact dil_inverse e2 b1 b4 (dz_ne_of_det b2) (b3 hu)

/-- The bound after a transport by conformal maps. -/
def transBound (κ : ℝ) : ℝ := compBound (compBound 0 κ) 0

lemma transBound_mem {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) : 0 ≤ transBound κ ∧ transBound κ < 1 :=
  ⟨Real.sqrt_nonneg _, compBound_lt (Real.sqrt_nonneg _) (compBound_lt le_rfl one_pos h0 h1) le_rfl one_pos⟩

/-- **The dilatation of a map after a substitution**, in the discs. -/
theorem qcAt_subst {T ψ : ℂ → ℂ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) (hψ : QcAt κ ψ ((fc y)^[j] z)) (hm : ψ ((fc y)^[j] z) ∈ F'.D 0) : QcAt (transBound κ) (F.subst F' T ψ) z := by
  have q1 := QcAt.comp le_rfl one_pos h0 h1 hψ (F.qcAt_iter hj hz)
  have q2 := QcAt.comp (Real.sqrt_nonneg _) (compBound_lt le_rfl one_pos h0 h1) le_rfl one_pos (F'.qcAt_g hj (w := (ψ ∘ (fc y)^[j]) z) hm) q1
  refine q2.congr ?_
  filter_upwards [(F.isOpen j hj).mem_nhds hz] with w hw using subst_on hj hw

/-- The same for a map that is a conjugacy on the discs. -/
theorem qcAt_of_transport {T ψ : ℂ → ℂ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) (hψ : QcAt κ ψ ((fc y)^[j] z)) (hT : ∀ᶠ w in 𝓝 z, T w ∈ F'.D j ∧ (fc y')^[j] (T w) = ψ ((fc y)^[j] w)) : QcAt (transBound κ) T z := by
  have h2 := hT.self_of_nhds
  refine (qcAt_subst (F' := F') (T := T) h0 h1 hj hz hψ (by rw [← h2.2]; exact F'.iter_map hj h2.1)).congr ?_
  filter_upwards [hT, (F.isOpen j hj).mem_nhds hz] with w hw hwD
  rw [subst_on hj hwD, ← hw.2, F'.g_iter j hj _ hw.1]

variable {η η' θ θ' : ℂ} {χ χi χ' χi' ω ωi : ℂ → ℂ} {t τ : ℝ}

/-- **The straightening of the disc of the next level.** -/
theorem Tube.compTube (X : Tube F η χ χi {w | green_function η w < t}) {G : LevelFrame η m} (hG : ∀ a < m, G.D a ⊆ {w | green_function η w < t}) (Z : Tube G θ ω ωi {w | green_function θ w < τ}) :
    Tube (X.comp G hG) θ (ω ∘ χ) (χi ∘ ωi) {w | green_function θ w < τ} := by
  have hD : ∀ z, z ∈ (X.comp G hG).D 0 ↔ z ∈ F.D 0 ∧ χ z ∈ G.D 0 := fun z => X.nextD_zero G hG
  have hV := hG 0 G.pos
  exact
  { mem := Z.mem
    cont := Z.cont.comp (X.cont.mono fun z hz => ((hD z).1 hz).1) fun z hz => ((hD z).1 hz).2
    maps := fun z hz => Z.maps ((hD z).1 hz).2
    icont := X.icont.comp Z.icont fun w hw => hV (Z.imaps hw)
    imaps := fun w hw => by
      have h1 := Z.imaps hw
      exact (hD _).2 ⟨X.imaps (hV h1), by show χ (χi (ωi w)) ∈ _; rw [X.right _ (hV h1)]; exact h1⟩
    left := fun z hz => by
      obtain ⟨h1, h2⟩ := (hD z).1 hz
      show χi (ωi (ω (χ z))) = z
      rw [Z.left _ h2, X.left z h1]
    right := fun w hw => by
      show ω (χ (χi (ωi w))) = w
      rw [X.right _ (hV (Z.imaps hw)), Z.right w hw]
    conj := fun z hz => by
      obtain ⟨h1, h2⟩ := (X.mem_comp_E G hG).1 hz
      show ω (χ ((fc y)^[p * m] z)) = fc θ (ω (χ z))
      have h3 := G.map
      have h5 : χ z ∈ G.D 0 := G.E_sub h2
      -- the iterate of the return map
      have key : ∀ a ≤ m, (fc y)^[p * a] z ∈ F.D 0 ∧ χ ((fc y)^[p * a] z) = (fc η)^[a] (χ z) := fun a => by
        induction a with
        | zero => exact fun _ => ⟨F.E_sub h1, rfl⟩
        | succ a ih =>
          intro ha
          obtain ⟨i1, i2⟩ := ih (by omega)
          have i3 : fc η ((fc η)^[a] (χ z)) ∈ {w | green_function η w < t} := by
            rw [← Function.iterate_succ_apply' (fc η)]
            by_cases hm : a + 1 = m
            · have e5 : (fc η)^[a + 1] (χ z) = (fc η)^[m] (χ z) := congrArg (fun i => (fc η)^[i] (χ z)) hm
              have h7 := hV (G.return_E h2)
              rw [← e5] at h7; exact h7
            · -- `f^(a+1)` of a point of `E` is in the disc number `m - (a + 1)`
              have h6 : ∀ i, i < m → (fc η)^[i + 1] (χ z) ∈ G.D (m - 1 - i) := fun i => by
                induction i with
                | zero => exact fun _ => h2
                | succ i ih' =>
                  intro hi
                  have h7 := ih' (by omega)
                  rw [show m - 1 - i = (m - 1 - (i + 1)) + 1 by omega] at h7
                  rw [Function.iterate_succ_apply' (fc η)]
                  exact G.map _ (by omega) h7
              exact hG _ (by omega) (h6 a (by omega))
          have i4 : (fc y)^[p * a] z ∈ F.E := X.mem_E _ i1 (by rw [i2]; exact i3)
          rw [show p * (a + 1) = p + p * a by ring, Function.iterate_add_apply]
          exact ⟨F.return_E i4, by rw [X.conj _ i4, i2, Function.iterate_succ_apply' (fc η)]⟩
      rw [(key m le_rfl).2, Z.conj _ h2]
    mem_E := fun z hz h => by
      obtain ⟨h1, h2⟩ := (hD z).1 hz
      have h3 := Z.mem_E _ h2 h
      exact (X.mem_comp_E G hG).2 ⟨X.mem_E z h1 (hG _ (by have := G.pos; omega) (show fc η (χ z) ∈ G.D (m - 1) from h3)), h3⟩ }

lemma Tube.congr (X : Tube F η χ χi {w | green_function η w < t}) {χ₂ : ℂ → ℂ} (h : ∀ z ∈ F.D 0, χ₂ z = χ z) : Tube F η χ₂ χi {w | green_function η w < t} where
  mem := X.mem
  cont := X.cont.congr h
  maps := fun z hz => by rw [h z hz]; exact X.maps hz
  icont := X.icont
  imaps := X.imaps
  left := fun z hz => by rw [h z hz]; exact X.left z hz
  right := fun w hw => by rw [h _ (X.imaps hw)]; exact X.right w hw
  conj := fun z hz => by rw [h _ (F.return_E hz), h z (F.E_sub hz)]; exact X.conj z hz
  mem_E := fun z hz h' => X.mem_E z hz (by rw [← h z hz]; exact h')

/-- **The state at a level**: frames with straightenings `χ`, `χ'` on discs of the size `t` in given sets `W`, `W'`, and an invariant marking with the bound `κ` that is `χ'⁻¹ ∘ B ∘ χ` in the disc. -/
def LevelOK (x x' : ℂ) (q : ℕ) (η η' : ℂ) (χ χ' : ℂ → ℂ) (W W' : Set ℂ) (t κ : ℝ) : Prop :=
  ∃ (F : LevelFrame x q) (F' : LevelFrame x' q) (χi χi' T Th S : ℂ → ℂ), F.D 0 ⊆ W ∧ F'.D 0 ⊆ W' ∧ Tube F η χ χi {w | green_function η w < t} ∧ Tube F' η' χ' χi' {w | green_function η' w < t} ∧
    Mark F F' {z ∈ F.D 0 | χ z ∈ K η} {z ∈ F'.D 0 | χ' z ∈ K η'} {z | 1 ≤ green_function x z} T Th S ∧ (∀ z, 1 ≤ green_function x z → T z = bconj x x' z) ∧ (∀ z ∈ F.D 0, χ z ∉ K η → T z = χi' (bconj η η' (χ z))) ∧
      ∀ z ∉ F.all {z ∈ F.D 0 | χ z ∈ K η}, QcAt κ T z

/-- **One level of the straightened polynomials**: a marking for the period `m` that is the conjugacy of the basins on `{c ≤ G}` and `ω'⁻¹ ∘ B ∘ ω` in the disc `D 0`, which has the size `τ` in the coordinate `ω`. -/
def OneOK (η η' : ℂ) (m : ℕ) (θ θ' : ℂ) (ω ω' : ℂ → ℂ) (Y Y' : Set ℂ) (c τ κ : ℝ) : Prop :=
  ∃ (G : LevelFrame η m) (G' : LevelFrame η' m) (ωi ωi' σ σh σi : ℂ → ℂ), G.D 0 ⊆ Y ∧ G'.D 0 ⊆ Y' ∧ Tube G θ ω ωi {w | green_function θ w < τ} ∧ Tube G' θ' ω' ωi' {w | green_function θ' w < τ} ∧
    Mark G G' {z ∈ G.D 0 | ω z ∈ K θ} {z ∈ G'.D 0 | ω' z ∈ K θ'} {z | c ≤ green_function η z} σ σh σi ∧ (∀ z, c ≤ green_function η z → σ z = bconj η η' z) ∧ (∀ z ∈ G.D 0, ω z ∉ K θ → σ z = ωi' (bconj θ θ' (ω z))) ∧
      (∀ a < m, G'.D a ⊆ {w | green_function η' w < c}) ∧ G.all {z ∈ G.D 0 | ω z ∈ K θ} ⊆ K η ∧ G'.all {z ∈ G'.D 0 | ω' z ∈ K θ'} ⊆ K η' ∧ ∀ z ∉ G.all {z ∈ G.D 0 | ω z ∈ K θ}, QcAt κ σ z

lemma compBound_mem {a b : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (h0' : 0 ≤ b) (h1' : b < 1) : 0 ≤ compBound a b ∧ compBound a b < 1 := ⟨Real.sqrt_nonneg _, compBound_lt h0 h1 h0' h1'⟩

/-- The inverse of a straightening. -/
lemma Tube.qcAt_inv (X : Tube F η χ χi {w | green_function η w < t}) {κ : ℝ} (h : ∀ z ∈ F.D 0, QcAt κ χ z) {w : ℂ} (hw : green_function η w < t) : QcAt κ χi w := by
  have o : IsOpen {w | green_function η w < t} := isOpen_lt (continuous_green_function η) continuous_const
  exact (h _ (X.imaps hw)).inverse (X.icont.continuousAt (o.mem_nhds hw)) (by filter_upwards [o.mem_nhds hw] with u hu using X.right u hu)

/-- The part of a disc below a level is compact. -/
lemma Tube.compact_level (X : Tube F η χ χi {w | green_function η w < t}) {c : ℝ} (hc : c < t) : IsCompact {z ∈ F.D 0 | green_function η (χ z) ≤ c} := by
  have hsub : {w | green_function η w ≤ c} ⊆ {w | green_function η w < t} := fun w (hw : green_function η w ≤ c) => by show green_function η w < t; linarith
  have h1 : IsCompact {w | green_function η w ≤ c} := Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_green_function η) continuous_const) ((MLC.Waves.isBounded_sublevel (c := η) t).subset hsub)
  have e : {z ∈ F.D 0 | green_function η (χ z) ≤ c} = χi '' {w | green_function η w ≤ c} := by
    ext z; constructor
    · exact fun hz => ⟨χ z, hz.2, X.left z hz.1⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨X.imaps (hsub hw), by rw [X.right w (hsub hw)]; exact hw⟩
  rw [e]; exact h1.image_of_continuousOn (X.icont.mono hsub)

/-- **The induction step.** The new bound in the discs does not depend on the old one. -/
theorem exists_level_step {k s c₀ : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hc₀ : 0 < c₀) (hcs₀ : 4 * c₀ ≤ s) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (κχ κ₃ : ℝ), 0 ≤ κχ → κχ < 1 → 0 ≤ κ₃ → κ₃ < 1 → ∃ κ₅ : ℝ, 0 ≤ κ₅ ∧ κ₅ < 1 ∧
    ∀ (n : ℕ) {t τ cS : ℝ} (_ : 2 * (c₀ / 2 ^ n) < τ) (_ : 0 < cS) (_ : 2 * cS < t) {x x' : ℂ} {q m : ℕ} {η η' θ θ' μ μ' : ℂ} {χ χ' ω ω' Ψ Ψ' χn χn' : ℂ → ℂ} {W W' Wn Wn' Y Y' : Set ℂ} {κ : ℝ},
      LevelOK x x' q η η' χ χ' W W' t κ → OneOK η η' m θ θ' ω ω' Y Y' cS τ κ₃ → Coord k s θ μ Ψ → Coord k s θ' μ' Ψ' →
      (∀ z ∈ W, χ z ∈ Y → green_function θ (ω (χ z)) < τ → z ∈ Wn ∧ χn z = Ψ (ω (χ z))) → (∀ z ∈ W', χ' z ∈ Y' → green_function θ' (ω' (χ' z)) < τ → z ∈ Wn' ∧ χn' z = Ψ' (ω' (χ' z))) →
      (∀ z ∈ W, QcAt κχ χ z) → (∀ z ∈ W', QcAt κχ χ' z) → (∀ w ∈ Y, QcAt κχ ω w) → (∀ w ∈ Y', QcAt κχ ω' w) →
      LevelOK x x' (q * m) μ μ' χn χn' Wn Wn' (2 * (ρ₀ / 2 ^ n)) (max κ κ₅) := by
  obtain ⟨ρ₀, κr, hρ₀, r0, r1, hrec⟩ := exists_recoord hk0 hk1 hc₀ hcs₀
  refine ⟨ρ₀, hρ₀, fun κχ κ₃ a0 a1 b0 b1 => ?_⟩
  -- the bounds
  obtain ⟨u10, u11⟩ := compBound_mem a0 a1 b0 b1
  obtain ⟨u20, u21⟩ := compBound_mem u10 u11 a0 a1
  obtain ⟨v10, v11⟩ := compBound_mem a0 a1 a0 a1
  obtain ⟨v20, v21⟩ := compBound_mem v10 v11 r0 r1
  obtain ⟨v30, v31⟩ := compBound_mem v20 v21 a0 a1
  obtain ⟨v40, v41⟩ := compBound_mem v30 v31 a0 a1
  set A₁ := compBound (compBound κχ κ₃) κχ with hA₁
  set A₂ := compBound (compBound (compBound (compBound κχ κχ) κr) κχ) κχ with hA₂
  obtain ⟨w10, w11⟩ := transBound_mem u20 u21
  obtain ⟨w20, w21⟩ := transBound_mem v40 v41
  refine ⟨max (transBound A₁) (transBound A₂), le_max_of_le_left w10, max_lt w11 w21, ?_⟩
  intro n t τ cS hcτ hcS hcSt x x' q m η η' θ θ' μ μ' χ χ' ω ω' Ψ Ψ' χn χn' W W' Wn Wn' Y Y' κ L O C C' link link' qχ qχ' qω qω'
  obtain ⟨F, F', χi, χi', T, Th, S, FW, FW', X, X', M, Tfar, TD, Tq⟩ := L
  obtain ⟨G, G', ωi, ωi', σ, σh, σi, GY, GY', Z, Z', N, σfar, σD, GD', GK, GK', σq⟩ := O
  have hη := X.mem
  have hη' := X'.mem
  have JD : {z ∈ F.D 0 | χ z ∈ K η} ⊆ F.D 0 := fun _ h => h.1
  have GD : ∀ a < m, ∀ w ∈ G.D a, green_function η w < cS := fun a ha w hw => not_le.1 fun h => disjoint_left.1 (N.far_disj a ha) h hw
  have hG : ∀ a < m, G.D a ⊆ {w | green_function η w < t} := fun a ha w hw => by show green_function η w < t; linarith [GD a ha w hw]
  have hG' : ∀ a < m, G'.D a ⊆ {w | green_function η' w < t} := fun a ha w hw => by have h : green_function η' w < cS := GD' a ha hw; show green_function η' w < t; linarith
  have hback : ∀ w ∈ G.E, (fc η)^[m] w ∈ {z ∈ G.D 0 | ω z ∈ K θ} → w ∈ {z ∈ G.D 0 | ω z ∈ K θ} := fun w hw h => ⟨G.E_sub hw, by have h1 := h.2; rwa [Z.conj w hw, fc_mem_K_iff] at h1⟩
  -- the marking of the next level
  obtain ⟨Th₂, S₂, M₂⟩ := M.next hcS hcSt X X' rfl rfl (fun z hz hzJ => TD z hz fun h => hzJ ⟨hz, h⟩) N σfar hG hG' GK' hback
  set T₂ : ℂ → ℂ := F.subst F' T fun z => χi' (σ (χ z)) with hT₂
  have X₂ := X.compTube hG Z
  have X₂' := X'.compTube hG' Z'
  have eJ : ∀ {x η θ : ℂ} {F : LevelFrame x q} {G : LevelFrame η m} {χ χi ω ωi : ℂ → ℂ} (X : Tube F η χ χi {w | green_function η w < t}) (hG : ∀ a < m, G.D a ⊆ {w | green_function η w < t}), {z ∈ F.D 0 | χ z ∈ {z ∈ G.D 0 | ω z ∈ K θ}} = {z ∈ (X.comp G hG).D 0 | (ω ∘ χ) z ∈ K θ} := fun {x η θ F G χ χi ω ωi} X hG => by
    ext z
    have h1 : z ∈ (X.comp G hG).D 0 ↔ z ∈ F.D 0 ∧ χ z ∈ G.D 0 := X.nextD_zero G hG
    constructor
    · exact fun h => ⟨h1.2 ⟨h.1, h.2.1⟩, h.2.2⟩
    · exact fun h => ⟨(h1.1 h.1).1, (h1.1 h.1).2, h.2⟩
  have eJ1 := eJ (ω := ω) (ωi := ωi) (θ := θ) X hG
  have eJ2 := eJ (ω := ω') (ωi := ωi') (θ := θ') X' hG'
  have D₂ : ∀ z, z ∈ (X.comp G hG).D 0 ↔ z ∈ F.D 0 ∧ χ z ∈ G.D 0 := fun z => X.nextD_zero G hG
  have D₂' : ∀ z, z ∈ (X'.comp G' hG').D 0 ↔ z ∈ F'.D 0 ∧ χ' z ∈ G'.D 0 := fun z => X'.nextD_zero G' hG'
  -- the formula in the new disc
  have TD₂ : ∀ z ∈ (X.comp G hG).D 0, z ∉ {z ∈ F.D 0 | χ z ∈ {z ∈ G.D 0 | ω z ∈ K θ}} → T₂ z = (χi' ∘ ωi') (bconj θ θ' ((ω ∘ χ) z)) := fun z hz hzJ => by
    obtain ⟨h1, h2⟩ := (D₂ z).1 hz
    have h3 : ω (χ z) ∉ K θ := fun h => hzJ ⟨h1, h2, h⟩
    have h4 : bconj θ θ' (ω (χ z)) ∈ {w | green_function θ' w < τ} := by
      show green_function θ' _ < τ
      rw [green_bconj Z.mem Z'.mem h3]; exact Z.maps h2
    show F.subst F' T _ z = _
    rw [subst_on F.pos h1]
    show F'.g 0 (χi' (σ (χ z))) = χi' (ωi' (bconj θ θ' (ω (χ z))))
    rw [σD _ h2 h3, F'.g_zero (X'.imaps (hG' 0 G'.pos (Z'.imaps h4)))]
  -- the change of the straightening
  set Ψi : ℂ → ℂ := Function.surjInv (show Function.Surjective Ψ by obtain ⟨β, h, -⟩ := C.qc; exact h.1.1.surjective) with hΨi
  set Ψi' : ℂ → ℂ := Function.surjInv (show Function.Surjective Ψ' by obtain ⟨β, h, -⟩ := C'.qc; exact h.1.1.surjective) with hΨi'
  have r₁ : ∀ z, Ψ (Ψi z) = z := Function.surjInv_eq _
  have r₂ : ∀ z, Ψ' (Ψi' z) = z := Function.surjInv_eq _
  have l₁ : ∀ z, Ψi (Ψ z) = z := fun z => by obtain ⟨β, h, -⟩ := C.qc; exact h.1.1.injective (r₁ _)
  have l₂ : ∀ z, Ψi' (Ψ' z) = z := fun z => by obtain ⟨β, h, -⟩ := C'.qc; exact h.1.1.injective (r₂ _)
  rw [eJ1, eJ2] at M₂
  rw [eJ1] at TD₂
  obtain ⟨H, H', Tn, Thn, Sn, σr, Mn, n1, n2, n3, n4, n5, n6⟩ := hrec n rfl rfl hcτ X₂ X₂' M₂ rfl rfl TD₂ C C' l₁ r₁ l₂ r₂
  have U₁ : ∀ z, z ∈ H.frame.D 0 ↔ z ∈ recU (X.comp G hG) θ μ (ω ∘ χ) Ψ (c₀ / 2 ^ n) (ρ₀ / 2 ^ n) := fun z => by
    show z ∈ (X.comp G hG).part _ 0 ↔ _
    rw [LevelFrame.part_zero _ H.U_sub]
  have U₂ : ∀ z, z ∈ H'.frame.D 0 ↔ z ∈ recU (X'.comp G' hG') θ' μ' (ω' ∘ χ') Ψ' (c₀ / 2 ^ n) (ρ₀ / 2 ^ n) := fun z => by
    show z ∈ (X'.comp G' hG').part _ 0 ↔ _
    rw [LevelFrame.part_zero _ H'.U_sub]
  have lk : ∀ z ∈ H.frame.D 0, z ∈ Wn ∧ χn z = Ψ (ω (χ z)) := fun z hz => by
    obtain ⟨h1, h2⟩ := (D₂ z).1 ((U₁ z).1 hz).1
    exact link z (FW h1) (GY h2) (Z.maps h2)
  have lk' : ∀ z ∈ H'.frame.D 0, z ∈ Wn' ∧ χn' z = Ψ' (ω' (χ' z)) := fun z hz => by
    obtain ⟨h1, h2⟩ := (D₂' z).1 ((U₂ z).1 hz).1
    exact link' z (FW' h1) (GY' h2) (Z'.maps h2)
  have Xn := H.tube.congr (χ₂ := χn) fun z hz => (lk z hz).2
  have Xn' := H'.tube.congr (χ₂ := χn') fun z hz => (lk' z hz).2
  have eK : {z ∈ (X.comp G hG).D 0 | (ω ∘ χ) z ∈ K θ} = {z ∈ H.frame.D 0 | χn z ∈ K μ} := by
    ext z; constructor
    · intro h
      have h1 := Mn.J_sub h
      have h2 := H.frame.E_sub h1
      exact ⟨h2, by rw [(lk z h2).2]; exact (C.K_iff _).1 h.2⟩
    · rintro ⟨h1, h2⟩
      rw [(lk z h1).2] at h2
      exact ⟨((U₁ z).1 h1).1, (C.K_iff _).2 h2⟩
  have eK' : {z ∈ (X'.comp G' hG').D 0 | (ω' ∘ χ') z ∈ K θ'} = {z ∈ H'.frame.D 0 | χn' z ∈ K μ'} := by
    ext z; constructor
    · intro h
      have h1 := Mn.J'_sub h
      have h2 := H'.frame.E_sub h1
      exact ⟨h2, by rw [(lk' z h2).2]; exact (C'.K_iff _).1 h.2⟩
    · rintro ⟨h1, h2⟩
      rw [(lk' z h1).2] at h2
      exact ⟨((U₂ z).1 h1).1, (C'.K_iff _).2 h2⟩
  have hη2 : 0 < 2 * (c₀ / 2 ^ n) := by positivity
  have all₂ : H.frame.all {z ∈ H.frame.D 0 | χn z ∈ K μ} = (X.comp G hG).all {z ∈ (X.comp G hG).D 0 | (ω ∘ χ) z ∈ K θ} := by
    rw [← eK]
    exact LevelFrame.restrict_all _ H.isOpen_U H.U_sub H.val_mem (fun _ => H.E_mem) fun z hz => (U₁ z).1 (H.frame.E_sub (Mn.J_sub hz))
  have J₂D : {z ∈ (X.comp G hG).D 0 | (ω ∘ χ) z ∈ K θ} ⊆ (X.comp G hG).D 0 := fun _ h => h.1
  have cl₂ : IsClosed ((X.comp G hG).all {z ∈ (X.comp G hG).D 0 | (ω ∘ χ) z ∈ K θ}) := (X.comp G hG).isClosed_all M₂.J_comp fun _ h => h.1
  -- where the two maps agree
  have T₂T : ∀ z, (∀ b < q, z ∈ F.D b → cS < green_function η (χ ((fc x)^[b] z))) → T₂ z = T z := fun z hz => by
    by_cases h : ∃ b < q, z ∈ F.D b
    · obtain ⟨b, hb, h⟩ := h
      have h1 := hz b hb h
      have h2 : χ ((fc x)^[b] z) ∉ K η := fun e => by rw [(green_function_eq_zero_iff_mem_K η _).2 e] at h1; linarith
      have h3 : z ∉ F.all {z ∈ F.D 0 | χ z ∈ K η} := fun e => h2 ((F.mem_all_iff JD hb h).1 e).2
      rw [hT₂, subst_on hb h, σfar _ h1.le, ← TD _ (F.iter_map hb h) h2, ← M.iter_conj hb h h3, F'.g_iter b hb _ (M.D_maps b hb z h h3)]
    · push Not at h; exact subst_off h
  rw [eK, eK'] at Mn
  refine ⟨H.frame, H'.frame, (χi ∘ ωi) ∘ Ψi, (χi' ∘ ωi') ∘ Ψi', Tn, Thn, Sn, fun z hz => (lk z hz).1, fun z hz => (lk' z hz).1, Xn, Xn', Mn, fun z hz => ?_, fun z hz hzK => ?_, fun z hz => ?_⟩
  · rw [n6 z fun j hj h => absurd h (disjoint_left.1 (M₂.far_disj j hj) hz), T₂T z fun b hb h => absurd h (disjoint_left.1 (M.far_disj b hb) hz), Tfar z hz]
  · rw [n1 z hz fun h => hzK (by rw [(lk z hz).2]; exact (C.K_iff _).1 h.2), (lk z hz).2]; rfl
  · rw [all₂] at hz
    by_cases hj : ∃ j < q * m, z ∈ (X.comp G hG).D j
    · -- in the discs of the new level
      obtain ⟨j, hj, hzj⟩ := hj
      have hu := (X.comp G hG).iter_map hj hzj
      set u := (fc x)^[j] z with hu'
      have huJ : u ∉ {z ∈ (X.comp G hG).D 0 | (ω ∘ χ) z ∈ K θ} := fun h => hz (((X.comp G hG).mem_all_iff J₂D hj hzj).2 h)
      obtain ⟨h1, h2⟩ := (D₂ u).1 hu
      have h3 : ω (χ u) ∉ K θ := fun h => huJ ⟨hu, h⟩
      have h4 := n4 _ (Z.maps h2) h3
      have h5 := GD' 0 G'.pos (Z'.imaps h4.1)
      have p1 := QcAt.comp (S := ω) (T := χ) (z := u) a0 a1 a0 a1 (qω _ (GY h2)) (qχ u (FW h1))
      have p2 := QcAt.comp (S := σr) (T := ω ∘ χ) (z := u) v10 v11 r0 r1 (n3 _ h3) p1
      have p3 := QcAt.comp (S := ωi') (T := σr ∘ (ω ∘ χ)) (z := u) v20 v21 a0 a1 (Z'.qcAt_inv (fun w hw => qω' w (GY' hw)) h4.1) p2
      have p4 := QcAt.comp (S := χi') (T := ωi' ∘ (σr ∘ (ω ∘ χ))) (z := u) v30 v31 a0 a1 (X'.qcAt_inv (fun w hw => qχ' w (FW' hw)) (by have h6 : green_function η' (ωi' (σr (ω (χ u)))) < cS := h5; show green_function η' (ωi' (σr (ω (χ u)))) < t; linarith)) p3
      refine (qcAt_of_transport (F := X.comp G hG) (F' := X'.comp G' hG') v40 v41 hj hzj p4 ?_).mono ((le_max_right _ _).trans (le_max_right _ _))
      filter_upwards [((X.comp G hG).isOpen j hj).mem_nhds hzj, cl₂.isOpen_compl.mem_nhds hz] with w hw hwJ
      obtain ⟨g1, g2⟩ := n5 j hj w hw hwJ
      refine ⟨g2, ?_⟩
      rw [g1, n2 _ ((X.comp G hG).iter_map hj hw) fun h => hwJ (((X.comp G hG).mem_all_iff J₂D hj hw).2 h)]
      rfl
    · push Not at hj
      -- outside the new map is the marking of the next level
      have q1 : QcAt (max κ (max (transBound A₁) (transBound A₂))) T₂ z := by
        by_cases hb : ∃ b < q, z ∈ F.D b
        · obtain ⟨b, hb, hzb⟩ := hb
          have h1 := F.iter_map hb hzb
          have h2 : χ ((fc x)^[b] z) ∉ G.all {z ∈ G.D 0 | ω z ∈ K θ} := fun h => by
            obtain ⟨a, ha, h3, -⟩ := G.mem_all.1 h
            have e1 : (q * a + b) % q = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
            have e2 : (q * a + b) / q = a := by rw [Nat.mul_add_div F.pos, Nat.div_eq_of_lt hb, add_zero]
            refine hj (q * a + b) ?_ ?_
            · calc q * a + b < q * a + q := by omega
                _ = q * (a + 1) := by ring
                _ ≤ q * m := Nat.mul_le_mul_left _ ha
            · show z ∈ F.D ((q * a + b) % q) ∧ χ ((fc x)^[(q * a + b) % q] z) ∈ G.D ((q * a + b) / q)
              rw [e1, e2]; exact ⟨hzb, h3⟩
          have h3 : green_function η' (σ (χ ((fc x)^[b] z))) < t := (N.level hη hη' hcS σfar (by linarith) h2).2 (X.maps h1)
          have p1 := QcAt.comp (S := σ) (T := χ) (z := (fc x)^[b] z) a0 a1 b0 b1 (σq _ h2) (qχ _ (FW h1))
          have p2 := QcAt.comp (S := χi') (T := σ ∘ χ) (z := (fc x)^[b] z) u10 u11 a0 a1 (X'.qcAt_inv (fun w hw => qχ' w (FW' hw)) h3) p1
          exact (qcAt_subst (F' := F') (T := T) u20 u21 hb hzb p2 (X'.imaps h3)).mono ((le_max_left _ _).trans (le_max_right _ _))
        · push Not at hb
          have h1 : z ∉ F.all {z ∈ F.D 0 | green_function η (χ z) ≤ cS} := fun h => by obtain ⟨b, hb', h⟩ := F.mem_all.1 h; exact hb b hb' h.1
          refine ((Tq z fun h => by obtain ⟨b, hb', h⟩ := F.mem_all.1 h; exact hb b hb' h.1).congr ?_).mono (le_max_left _ _)
          filter_upwards [(F.isClosed_all (X.compact_level (by linarith)) fun _ h => h.1).isOpen_compl.mem_nhds h1] with w hw
          exact T₂T w fun b hb' h => not_le.1 fun h' => hw (F.mem_all.2 ⟨b, hb', h, F.iter_map hb' h, h'⟩)
      have h1 : z ∉ (X.comp G hG).all {z ∈ (X.comp G hG).D 0 | green_function θ ((ω ∘ χ) z) ≤ c₀ / 2 ^ n} := fun h => by obtain ⟨j, hj', h⟩ := (X.comp G hG).mem_all.1 h; exact hj j hj' h.1
      refine q1.congr ?_
      filter_upwards [((X.comp G hG).isClosed_all (X₂.compact_level (by linarith)) fun _ h => h.1).isOpen_compl.mem_nhds h1] with w hw
      exact n6 w fun j hj' h => not_le.1 fun h' => hw ((X.comp G hG).mem_all.2 ⟨j, hj', h, (X.comp G hG).iter_map hj' h, h'⟩)

end

end MLC.Qc

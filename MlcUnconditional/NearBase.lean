import MlcUnconditional.NearFrames
import MlcUnconditional.NearSum
import MlcUnconditional.LevelStep

/-!
# The map near the identity for a near parameter

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the map `Θ` in the lemma on markings near a parameter. No code of Kurik, no result of Jaswal.

* `NearBase`: a frame for the parameter `y` with the disc `{G ∘ χ < a}` of the parameter `y₀`, and a quasiconformal diffeomorphism `Θ` near the identity that is the conjugacy of the basins far out, transports the identity of the disc to the other discs, conjugates the return maps near the boundary of the pull back, and takes the critical value of the return map to that of `y`.
* **`exists_near_base`**: it exists for all near parameters.
-/

open Set Filter Topology Metric Complex NoWanderingDomains
open scoped Real

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

variable {y₀ y η : ℂ} {p : ℕ} {χ χi : ℂ → ℂ} {t : ℝ}

lemma LevelFrame.g_diff (F : LevelFrame y p) {j : ℕ} (hj : j < p) : DifferentiableOn ℂ (F.g j) (F.D 0) := fun u hu => by
  have o := F.isOpen 0 F.pos
  have h1 : HasDerivAt (F.g j) (deriv (fc y)^[j] (F.g j u))⁻¹ u :=
    HasDerivAt.of_local_left_inverse ((F.g_cont j hj).continuousAt (o.mem_nhds hu)) ((differentiable_iter y j).differentiableAt.hasDerivAt) (F.deriv_iter_ne hj (F.g_map j hj hu)) (by filter_upwards [o.mem_nhds hu] with v hv using F.iter_g j hj v hv)
  exact h1.differentiableAt.differentiableWithinAt

/-- The part of the disc below a level. -/
def lowD (F : LevelFrame y₀ p) (η : ℂ) (χ : ℂ → ℂ) (a : ℝ) : Set ℂ := {z ∈ F.D 0 | green_function η (χ z) < a}

/-- **The map near the identity.** -/
structure NearBase (F : LevelFrame y₀ p) (η : ℂ) (χ : ℂ → ℂ) (a b s e : ℝ) (y : ℂ) (G : LevelFrame y p) (Θ : ℂ → ℂ) : Prop where
  D_zero : G.D 0 = lowD F η χ a
  diffeo : IsDiffeo Θ (1 / 3)
  near : ∀ z, ‖Θ z - z‖ ≤ e
  far : ∀ z, s ≤ green_function y₀ z → Θ z = bconj y₀ y z
  discs : ∀ j, j + 1 < p → ∀ z ∈ F.part (lowD F η χ a) (j + 1), Θ z = G.g (j + 1) ((fc y₀)^[j + 1] z)
  id_near : ∀ z ∈ F.D 0, green_function η (χ z) < a → b ≤ green_function η (χ z) → Θ z = z
  conj : ∀ z ∈ F.E, b ≤ 2 * green_function η (χ z) → 2 * green_function η (χ z) < a → Θ z ∈ G.E ∧ (fc y)^[p] (Θ z) = (fc y₀)^[p] z
  val : Θ ((fc y₀)^[p - 1] y₀) = (fc y)^[p - 1] y
  E_low : ∀ z ∈ G.E, z ∈ lowD F η χ b
  deep : ∀ z ∈ G.E, (fc y)^[p] z ∈ G.E → z ∈ lowD F η χ (b / 2)
  gap : ∀ z ∈ F.D 0, a / 2 ≤ green_function η (χ z) → green_function η (χ z) ≤ b → Θ z ∈ F.D 0 ∧ b / 2 < green_function η (χ (Θ z)) ∧ green_function η (χ (Θ z)) < a
  core : ∀ z ∈ F.D 0, green_function η (χ z) ≤ (a + b) / 4 → Θ z ∈ G.E
  core' : ∀ z, Θ z ∈ lowD F η χ (b / 2) → z ∈ lowD F η χ ((a + b) / 4)

/-- **It exists for all near parameters.** -/
theorem exists_near_base (hy₀ : y₀ ∈ MandelbrotSet) (F : LevelFrame y₀ p) (X : Tube F η χ χi {w | green_function η w < t}) {a b s s' : ℝ} (hb : 0 < b) (hba : b < a) (hab : a < 2 * b) (hat : a < t) (hs' : 0 < s') (hss : s' < s) (hD : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s') {e : ℝ} (he : 0 < e) :
    ∀ᶠ y in 𝓝 y₀, y ∈ MandelbrotSet → ∃ (G : LevelFrame y p) (Θ : ℂ → ℂ), NearBase F η χ a b s e y G Θ := by
  have hp := F.two_le
  have hη := X.mem
  -- a larger disc
  obtain ⟨a', h1, h2, h3⟩ : ∃ a', a < a' ∧ a' < t ∧ a' < 2 * b := ⟨(a + min t (2 * b)) / 2, by have := lt_min hat hab; linarith, by have := min_le_left t (2 * b); linarith [lt_min hat hab], by have := min_le_right t (2 * b); linarith [lt_min hat hab]⟩
  have lowO : ∀ c, IsOpen (lowD F η χ c) := fun c => ((continuous_green_function η).comp_continuousOn X.cont).isOpen_inter_preimage (F.isOpen 0 F.pos) isOpen_Iio
  have lowC : ∀ c < t, IsCompact {z ∈ F.D 0 | green_function η (χ z) ≤ c} := fun c hc => X.compact_level hc
  have lsub : ∀ c, {z ∈ F.D 0 | green_function η (χ z) ≤ c} ⊆ F.D 0 := fun _ _ h => h.1
  set V := lowD F η χ a' with hV
  have hVs : closure V ⊆ {z ∈ F.D 0 | green_function η (χ z) ≤ a'} := closure_minimal (fun z hz => ⟨hz.1, (le_of_lt hz.2)⟩) (lowC a' h2).isClosed
  have hVF : closure V ⊆ F.D 0 := fun z hz => (hVs hz).1
  have hVc : IsCompact (closure V) := (lowC a' h2).of_isClosed_subset isClosed_closure hVs
  have v0 : (fc y₀)^[p - 1] y₀ ∈ F.D 0 := F.iter_map (by omega) F.val_mem
  have g0 : green_function η (χ ((fc y₀)^[p - 1] y₀)) = 0 := by rw [X.val, green_self hη]
  have ret : ∀ z ∈ F.E, green_function η (χ ((fc y₀)^[p] z)) = 2 * green_function η (χ z) := fun z hz => by rw [X.conj z hz, green_function_functional_eq]
  have hE : ∀ z, fc y₀ z ∈ F.g (p - 1) '' closure V → z ∈ V := fun z ⟨w, hw, h⟩ => by
    have h4 : z ∈ F.E := by show fc y₀ z ∈ F.D (p - 1); rw [← h]; exact F.g_map _ (by omega) (hVF hw)
    have h5 : (fc y₀)^[p] z = w := by rw [← F.return_eq, ← h, F.iter_g _ (by omega) w (hVF hw)]
    have h6 := ret z h4
    rw [h5] at h6
    exact ⟨F.E_sub h4, by show green_function η (χ z) < a'; linarith [(hVs hw).2, green_function_nonneg η (χ z)]⟩
  have hframes := exists_near_frames F (lowO a') hVc hVF ⟨v0, by rw [g0]; linarith⟩ hE
  -- the frame with the disc itself
  have hVs₁ : closure (lowD F η χ a) ⊆ {z ∈ F.D 0 | green_function η (χ z) ≤ a} := closure_minimal (fun z hz => ⟨hz.1, (le_of_lt hz.2)⟩) (lowC a hat).isClosed
  have hE₁ : ∀ z, fc y₀ z ∈ F.g (p - 1) '' closure (lowD F η χ a) → z ∈ lowD F η χ a := fun z ⟨w, hw, h⟩ => by
    have hw' := (hVs₁ hw).1
    have h4 : z ∈ F.E := by show fc y₀ z ∈ F.D (p - 1); rw [← h]; exact F.g_map _ (by omega) hw'
    have h5 : (fc y₀)^[p] z = w := by rw [← F.return_eq, ← h, F.iter_g _ (by omega) w hw']
    have h6 := ret z h4
    rw [h5] at h6
    exact ⟨F.E_sub h4, by linarith [(hVs₁ hw).2, green_function_nonneg η (χ z)]⟩
  have hframes₁ := exists_near_frames F (lowO a) ((lowC a hat).of_isClosed_subset isClosed_closure hVs₁) (fun z hz => (hVs₁ hz).1) ⟨v0, by rw [g0]; linarith⟩ hE₁
  -- the sets
  have hG₀ := continuous_green_function y₀
  let A : Option (Option (Fin p)) → Set ℂ := fun i => match i with
    | none => {z | s ≤ green_function y₀ z}
    | some none => {(fc y₀)^[p - 1] y₀}
    | some (some j) => if j.1 = 0 then {z ∈ F.E | b ≤ 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) ≤ a} else F.part {z ∈ F.D 0 | green_function η (χ z) ≤ a} j.1
  let W : Option (Option (Fin p)) → Set ℂ := fun i => match i with
    | none => {z | s' < green_function y₀ z}
    | some none => lowD F η χ (b / 4)
    | some (some j) => if j.1 = 0 then {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'} else F.part V j.1
  have cχ : ContinuousOn (fun z => green_function η (χ z)) (F.D 0) := (continuous_green_function η).comp_continuousOn X.cont
  have WEo : IsOpen {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'} :=
    (continuousOn_const.mul (cχ.mono F.E_sub)).isOpen_inter_preimage F.isOpen_E isOpen_Ioo
  have hcut : ∀ i, ∃ l : ℂ → ℝ, Cutoff (A i) (W i) l := fun i => by
    rcases i with - | (- | j)
    · refine exists_cutoff_of (isClosed_le continuous_const hG₀) (isOpen_lt continuous_const hG₀) (fun z (hz : s ≤ _) => hss.trans_le hz) (.inr ⟨?_, ?_⟩)
      · refine Metric.isCompact_of_isClosed_isBounded (isOpen_lt continuous_const hG₀).isClosed_compl ((MLC.Waves.isBounded_sublevel (c := y₀) s).subset fun z hz => ?_)
        have h4 : green_function y₀ z ≤ s' := not_lt.1 hz
        exact lt_of_le_of_lt h4 hss
      · exact (MLC.Waves.isBounded_sublevel (c := y₀) s).subset fun z hz => (not_le.1 hz : green_function y₀ z < s)
    · exact exists_cutoff_of isClosed_singleton (lowO _) (singleton_subset_iff.2 ⟨v0, by rw [g0]; positivity⟩) (.inl isCompact_singleton)
    · by_cases hj : j.1 = 0
      · have eA : A (some (some j)) = {z ∈ F.E | b ≤ 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) ≤ a} := ite_eq_left hj
        have eW : W (some (some j)) = {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'} := ite_eq_left hj
        rw [eA, eW]
        have hcomp : IsCompact {z ∈ F.E | b ≤ 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) ≤ a} := by
          have e : {z ∈ F.E | b ≤ 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) ≤ a} = {z ∈ {z ∈ F.D 0 | green_function η (χ z) ≤ a / 2} | b / 2 ≤ green_function η (χ z)} := by
            ext z; constructor
            · exact fun hz => ⟨⟨F.E_sub hz.1, by linarith [hz.2.2]⟩, by linarith [hz.2.1]⟩
            · refine fun hz => ⟨X.mem_E z hz.1.1 ?_, by linarith [hz.2], by linarith [hz.1.2]⟩
              show green_function η _ < t; rw [green_function_functional_eq]; linarith [hz.1.2]
          rw [e]
          have hc := lowC (a / 2) (by linarith)
          exact hc.of_isClosed_subset ((cχ.mono (lsub _)).preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici) fun z hz => hz.1
        exact exists_cutoff_of hcomp.isClosed WEo (fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩) (.inl hcomp)
      · have eA : A (some (some j)) = F.part {z ∈ F.D 0 | green_function η (χ z) ≤ a} j.1 := ite_eq_right hj
        have eW : W (some (some j)) = F.part V j.1 := ite_eq_right hj
        rw [eA, eW]
        have hcomp : IsCompact (F.part {z ∈ F.D 0 | green_function η (χ z) ≤ a} j.1) := by
          have e : F.part {z ∈ F.D 0 | green_function η (χ z) ≤ a} j.1 = F.g j.1 '' {z ∈ F.D 0 | green_function η (χ z) ≤ a} := by
            ext z; constructor
            · exact fun h => ⟨_, h.2, F.g_iter _ j.2 z h.1⟩
            · rintro ⟨w, hw, rfl⟩; exact (F.g_mem_part j.2 hw.1).2 hw
          rw [e]; exact (lowC a hat).image_of_continuousOn ((F.g_cont _ j.2).mono (lsub _))
        refine exists_cutoff_of hcomp.isClosed ?_ (fun z hz => ⟨hz.1, hz.2.1, lt_of_le_of_lt hz.2.2 h1⟩) (.inl hcomp)
        exact (F.isOpen _ j.2).inter ((continuous_iter_fc y₀ _).isOpen_preimage V (lowO a'))
  choose l hl using hcut
  -- the terms
  let u : Option (Option (Fin p)) → ℂ → ℂ → ℂ := fun i y z => match i with
    | none => bconj y₀ y z - z
    | some none => (fc y)^[p - 1] y - (fc y₀)^[p - 1] y₀
    | some (some j) => if j.1 = 0 then z * rt ((branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2) - z else branch F j.1 y ((fc y₀)^[j.1] z) - z
  have citer : ∀ i : ℕ, Continuous fun y : ℂ => (fc y)^[i] y := fun i => by
    induction i with
    | zero => exact continuous_id
    | succ i ih =>
      have e : (fun y : ℂ => (fc y)^[i + 1] y) = fun y => ((fc y)^[i] y) ^ 2 + y := funext fun y => by rw [Function.iterate_succ_apply', fc_eq]
      rw [e]; exact (ih.pow 2).add continuous_id
  have cu : ∀ j < p, ∀ e > 0, ∀ᶠ y in 𝓝 y₀, ∀ w ∈ closure V, ‖branch F j y w - F.g j w‖ < e := fun j hj e he => by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendsto_branch F hVc hVF hj) e he] with y h w hw
    have := h w hw; rwa [dist_comm, dist_eq_norm] at this
  -- near the boundary of the pull back
  have WE : ∀ z ∈ {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'}, (fc y₀)^[p] z ∈ V ∧ F.g (p - 1) ((fc y₀)^[p] z) = z ^ 2 + y₀ ∧ z ≠ 0 := fun z hz => by
    refine ⟨⟨F.return_E hz.1, by rw [ret z hz.1]; exact hz.2.2⟩, ?_, fun h => ?_⟩
    · rw [← F.return_eq, F.g_iter _ (by omega) _ (show fc y₀ z ∈ F.D (p - 1) from hz.1), fc_eq]
    · have h4 := hz.2.1
      rw [h, X.zero, (green_function_eq_zero_iff_mem_K η 0).2 (zero_mem_K hη)] at h4; linarith
  obtain ⟨m, M, hm, hmM⟩ : ∃ m M : ℝ, 0 < m ∧ ∀ z ∈ {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'}, m ≤ ‖z‖ ∧ ‖z‖ ≤ M := by
    have hc := lowC (a' / 2) (by linarith)
    have hc' : IsCompact {z ∈ {z ∈ F.D 0 | green_function η (χ z) ≤ a' / 2} | b / 4 ≤ green_function η (χ z)} :=
      hc.of_isClosed_subset ((cχ.mono (lsub _)).preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici) fun z hz => hz.1
    obtain ⟨M, hM⟩ := hc'.isBounded.exists_norm_le
    have hsub : ∀ z ∈ {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'}, z ∈ {z ∈ {z ∈ F.D 0 | green_function η (χ z) ≤ a' / 2} | b / 4 ≤ green_function η (χ z)} := fun z hz => ⟨⟨F.E_sub hz.1, by linarith [hz.2.2]⟩, by linarith [hz.2.1]⟩
    rcases {z ∈ {z ∈ F.D 0 | green_function η (χ z) ≤ a' / 2} | b / 4 ≤ green_function η (χ z)}.eq_empty_or_nonempty with h | h
    · exact ⟨1, M, one_pos, fun z hz => absurd (hsub z hz) (by rw [h]; exact notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hc'.exists_isMinOn h continuous_norm.continuousOn
      refine ⟨‖z₀‖, M, norm_pos_iff.2 fun h0 => ?_, fun z hz => ⟨hmin (hsub z hz), hM z (hsub z hz)⟩⟩
      have h4 := hz₀.2
      rw [h0, X.zero, (green_function_eq_zero_iff_mem_K η 0).2 (zero_mem_K hη)] at h4; linarith
  have ratio : ∀ d > 0, ∀ᶠ y in 𝓝 y₀, ∀ z ∈ {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'}, ‖(branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2 - 1‖ < d := fun d hd => by
    have hd2 : 0 < d * m ^ 2 / 2 := by positivity
    filter_upwards [cu (p - 1) (by omega) _ hd2, ball_mem_nhds y₀ hd2] with y h4 h5 z hz
    obtain ⟨g1, g2, g3⟩ := WE z hz
    have h6 := h4 _ (subset_closure g1)
    rw [mem_ball, dist_eq_norm] at h5
    have hzm : 0 < ‖z‖ := norm_pos_iff.2 g3
    rw [div_sub_one (pow_ne_zero 2 g3), norm_div, norm_pow, div_lt_iff₀ (by positivity)]
    calc ‖branch F (p - 1) y ((fc y₀)^[p] z) - y - z ^ 2‖ = ‖(branch F (p - 1) y ((fc y₀)^[p] z) - F.g (p - 1) ((fc y₀)^[p] z)) - (y - y₀)‖ := by rw [g2]; congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < d * m ^ 2 / 2 + d * m ^ 2 / 2 := add_lt_add h6 h5
      _ = d * m ^ 2 := by ring
      _ ≤ d * ‖z‖ ^ 2 := by gcongr; exact (hmM z hz).1
  have hu1 : ∀ i, ∀ᶠ y in 𝓝[MandelbrotSet] y₀, DifferentiableOn ℂ (u i y) (W i) := fun i => by
    rcases i with - | (- | j)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hsub : {z | s' < green_function y₀ z} ⊆ (K y₀)ᶜ := fun z (hz : s' < green_function y₀ z) h => by
        rw [(green_function_eq_zero_iff_mem_K y₀ z).2 h] at hz; linarith
      exact ((differentiableOn_bconj hy₀ hy).mono hsub).sub differentiableOn_id
    · exact .of_forall fun y => differentiableOn_const _
    · by_cases hj : j.1 = 0
      · have eW : W (some (some j)) = {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'} := ite_eq_left hj
        filter_upwards [mem_nhdsWithin_of_mem_nhds hframes, mem_nhdsWithin_of_mem_nhds (ratio 1 one_pos)] with y h4 h5
        obtain ⟨-, G, G1, G2⟩ := h4
        have eu : u (some (some j)) y = fun z => z * rt ((branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2) - z := funext fun z => ite_eq_left hj
        rw [eu, eW]
        have dG := G.g_diff (j := p - 1) (by omega)
        rw [G1, G2] at dG
        intro z hz
        obtain ⟨g1, g2, g3⟩ := WE z hz
        have d1 : DifferentiableAt ℂ (fun z => branch F (p - 1) y ((fc y₀)^[p] z)) z := (dG.differentiableAt ((lowO a').mem_nhds g1)).comp z (differentiable_iter y₀ p).differentiableAt
        have d2 : DifferentiableAt ℂ (fun z => (branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2) z := (d1.sub_const y).div (differentiableAt_id.pow 2) (pow_ne_zero 2 g3)
        have h6 := mem_slitPlane_of_norm_lt_one (h5 z hz)
        rw [add_sub_cancel] at h6
        exact ((differentiableAt_id.mul (d2.cpow_const h6)).sub differentiableAt_id).differentiableWithinAt
      · have eW : W (some (some j)) = F.part V j.1 := ite_eq_right hj
        filter_upwards [mem_nhdsWithin_of_mem_nhds hframes] with y h4
        obtain ⟨-, G, G1, G2⟩ := h4
        have eu : u (some (some j)) y = fun z => branch F j.1 y ((fc y₀)^[j.1] z) - z := funext fun z => ite_eq_right hj
        rw [eu, eW]
        have dG := G.g_diff j.2
        rw [G1, G2] at dG
        exact (dG.comp (differentiable_iter y₀ _).differentiableOn fun z (hz : z ∈ F.part V j.1) => hz.2).sub differentiableOn_id
  have hu0 : ∀ i, ∀ e > 0, ∀ᶠ y in 𝓝[MandelbrotSet] y₀, ∀ z ∈ W i, ‖u i y z‖ ≤ e := fun i e he => by
    rcases i with - | (- | j)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (bconj_near hy₀ hs' he), self_mem_nhdsWithin] with y h4 hy z hz
      exact h4 hy z (le_of_lt hz)
    · have h4 := (citer (p - 1)).continuousAt (x := y₀)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h4 (ball_mem_nhds _ he))] with y h5 z _
      have h6 : dist ((fc y)^[p - 1] y) ((fc y₀)^[p - 1] y₀) < e := h5
      rw [dist_eq_norm] at h6; exact h6.le
    · by_cases hj : j.1 = 0
      · have eW : W (some (some j)) = {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'} := ite_eq_left hj
        have hM1 : 0 < |M| + 1 := by positivity
        obtain ⟨d, hd, hdr⟩ := Metric.continuousAt_iff.1 (rt_cont (w := 1) one_mem_slitPlane) (e / (|M| + 1)) (by positivity)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ratio d hd)] with y h4 z hz
        rw [eW] at hz
        have eu : u (some (some j)) y z = z * rt ((branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2) - z := ite_eq_left hj
        have h5 := hdr (by rw [dist_eq_norm]; exact h4 z hz)
        rw [rt_one, dist_eq_norm] at h5
        rw [eu, show z * rt ((branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2) - z = z * (rt ((branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2) - 1) by ring, norm_mul]
        calc ‖z‖ * ‖rt ((branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2) - 1‖ ≤ (|M| + 1) * (e / (|M| + 1)) := by
              gcongr; exact (hmM z hz).2.trans ((le_abs_self M).trans (by linarith))
          _ = e := by field_simp
      · have eW : W (some (some j)) = F.part V j.1 := ite_eq_right hj
        filter_upwards [mem_nhdsWithin_of_mem_nhds (cu j.1 j.2 e he)] with y h4 z hz
        rw [eW] at hz
        have eu : u (some (some j)) y z = branch F j.1 y ((fc y₀)^[j.1] z) - z := ite_eq_right hj
        have h5 := h4 _ (subset_closure hz.2)
        rw [F.g_iter _ j.2 z hz.1] at h5
        rw [eu]; exact h5.le
  -- the pull backs
  have pull : ∀ c c' : ℝ, 0 < c → c < t → c / 2 < c' → ∀ᶠ y in 𝓝 y₀, ∀ z, fc y z ∈ branch F (p - 1) y '' lowD F η χ c → z ∈ lowD F η χ c' := fun c c' h0 hc hcc => by
    have hs1 : closure (lowD F η χ c) ⊆ {z ∈ F.D 0 | green_function η (χ z) ≤ c} := closure_minimal (fun z hz => ⟨hz.1, (le_of_lt hz.2)⟩) (lowC c hc).isClosed
    refine near_pull F ((lowC c hc).of_isClosed_subset isClosed_closure hs1) (fun z hz => (hs1 hz).1) (lowO c') fun z ⟨w, hw, h⟩ => ?_
    have h4 : z ∈ F.E := by show fc y₀ z ∈ F.D (p - 1); rw [← h]; exact F.g_map _ (by omega) (hs1 hw).1
    have h5 : (fc y₀)^[p] z = w := by rw [← F.return_eq, ← h, F.iter_g _ (by omega) w (hs1 hw).1]
    have h6 := ret z h4
    rw [h5] at h6
    exact ⟨F.E_sub h4, by linarith [(hs1 hw).2]⟩
  have h2a : a / 2 < b := by linarith
  -- the sizes
  obtain ⟨d₁, hd₁, hD₁⟩ : ∃ d > 0, thickening d {z ∈ F.D 0 | a / 2 ≤ green_function η (χ z) ∧ green_function η (χ z) ≤ b} ⊆ {z ∈ F.D 0 | b / 2 < green_function η (χ z) ∧ green_function η (χ z) < a} := by
    have hc := lowC b (by linarith)
    have hc' : IsCompact {z ∈ F.D 0 | a / 2 ≤ green_function η (χ z) ∧ green_function η (χ z) ≤ b} := by
      have e : {z ∈ F.D 0 | a / 2 ≤ green_function η (χ z) ∧ green_function η (χ z) ≤ b} = {z ∈ {z ∈ F.D 0 | green_function η (χ z) ≤ b} | a / 2 ≤ green_function η (χ z)} := by
        ext z; exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
      rw [e]; exact hc.of_isClosed_subset ((cχ.mono (lsub _)).preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici) fun z hz => hz.1
    exact hc'.exists_thickening_subset_open (cχ.isOpen_inter_preimage (F.isOpen 0 F.pos) isOpen_Ioo) fun z hz => ⟨hz.1, by show b / 2 < _; linarith [hz.2.1], by show _ < a; linarith [hz.2.2]⟩
  obtain ⟨d₂, hd₂, hD₂⟩ := (lowC (b / 2) (by linarith)).exists_thickening_subset_open (lowO ((a + b) / 4)) fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have partC : IsCompact (F.part {z ∈ F.D 0 | green_function η (χ z) ≤ (a + b) / 2} (p - 1)) := by
    have e : F.part {z ∈ F.D 0 | green_function η (χ z) ≤ (a + b) / 2} (p - 1) = F.g (p - 1) '' {z ∈ F.D 0 | green_function η (χ z) ≤ (a + b) / 2} := by
      ext z; constructor
      · exact fun h => ⟨_, h.2, F.g_iter _ (by omega) z h.1⟩
      · rintro ⟨w, hw, rfl⟩; exact (F.g_mem_part (by omega) hw.1).2 hw
    rw [e]; exact (lowC _ (by linarith)).image_of_continuousOn ((F.g_cont _ (by omega)).mono (lsub _))
  obtain ⟨d₃, hd₃, hD₃⟩ := partC.exists_thickening_subset_open (t := F.part (lowD F η χ a) (p - 1)) ((F.isOpen _ (by omega)).inter ((continuous_iter_fc y₀ _).isOpen_preimage _ (lowO a))) fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  obtain ⟨R, hR⟩ := (lowC ((a + b) / 4) (by linarith)).isBounded.exists_norm_le
  set e₁ : ℝ := min e (min (d₁ / 2) (min (d₂ / 2) (min 1 (d₃ / (2 * (2 * |R| + 3)))))) with he₁
  have he₁0 : 0 < e₁ := by have := abs_nonneg R; positivity
  have e₁e : e₁ ≤ e := min_le_left _ _
  have e₁1 : e₁ ≤ d₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e₁2 : e₁ ≤ d₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₁3 : e₁ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e₁4 : e₁ ≤ d₃ / (2 * (2 * |R| + 3)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have main := eventually_near_identity hl hu1 hu0 he₁0
  -- the sets are disjoint
  have W0 : ∀ z ∈ W none, ∀ j < p, z ∉ F.D j := fun z (hz : s' < green_function y₀ z) j hj h => lt_asymm hz (hD j hj z h)
  have Wj : ∀ (j : Fin p), ∀ z ∈ W (some (some j)), z ∈ F.D j.1 ∧ (j.1 = 0 → b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a') := fun j z hz => by
    by_cases hj : j.1 = 0
    · have eW : W (some (some j)) = {z ∈ F.E | b / 2 < 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) < a'} := ite_eq_left hj
      rw [eW] at hz
      exact ⟨by rw [hj]; exact F.E_sub hz.1, fun _ => hz.2⟩
    · have eW : W (some (some j)) = F.part V j.1 := ite_eq_right hj
      rw [eW] at hz; exact ⟨hz.1, fun h => absurd h hj⟩
  have DD : ∀ {i j : ℕ}, i < p → j < p → ∀ {z}, z ∈ F.D i → z ∈ F.D j → i = j := fun {i j} hi hj {z} h h' => by
    by_contra hne; exact disjoint_left.1 (F.disj i hi j hj hne) h h'
  have dis : ∀ i k, i ≠ k → ∀ z ∈ W i, z ∉ W k := fun i k hik z hi hk => by
    rcases i with - | (- | i) <;> rcases k with - | (- | k)
    · exact hik rfl
    · exact W0 z hi 0 F.pos hk.1
    · exact W0 z hi _ k.2 (Wj k z hk).1
    · exact W0 z hk 0 F.pos hi.1
    · exact hik rfl
    · have h4 := DD F.pos k.2 hi.1 (Wj k z hk).1
      have h5 := ((Wj k z hk).2 h4.symm).1
      have h6 : green_function η (χ z) < b / 4 := hi.2
      linarith
    · exact W0 z hk _ i.2 (Wj i z hi).1
    · have h4 := DD F.pos i.2 hk.1 (Wj i z hi).1
      have h5 := ((Wj i z hi).2 h4.symm).1
      have h6 : green_function η (χ z) < b / 4 := hk.2
      linarith
    · exact hik (by rw [Fin.ext (DD i.2 k.2 (Wj i z hi).1 (Wj k z hk).1)])
  have AW : ∀ i, A i ⊆ W i := fun i z hz => by
    by_contra h
    have h4 := (hl i).zero h
    rw [(hl i).one z hz] at h4; exact one_ne_zero h4
  rw [← eventually_nhdsWithin_iff]
  filter_upwards [main, mem_nhdsWithin_of_mem_nhds hframes₁, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (pull a ((a / 2 + b) / 2) (by linarith) hat (by linarith)), mem_nhdsWithin_of_mem_nhds (pull ((a / 2 + b) / 2) (b / 2) (by linarith) (by linarith) (by linarith)),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y₀ (show 0 < d₃ / 2 by positivity))] with y hm12 hG12 hy pl1 pl2 hyd
  obtain ⟨m1, m2⟩ := hm12
  obtain ⟨-, G, G1, G2⟩ := hG12
  set Θ : ℂ → ℂ := fun z => z + ∑ i, (l i z : ℂ) * u i y z with hΘ
  have col : ∀ i, ∀ z ∈ A i, Θ z = z + u i y z := fun i z hz => by
    show z + ∑ i, (l i z : ℂ) * u i y z = _
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [(hl k).zero (dis i k (Ne.symm hk) z (AW i hz)), ofReal_zero, zero_mul]) (fun h => absurd (Finset.mem_univ i) h), (hl i).one z hz, ofReal_one, one_mul]
  have non : ∀ z, (∀ i, z ∉ W i) → Θ z = z := fun z hz => by
    show z + ∑ i, (l i z : ℂ) * u i y z = _
    rw [Finset.sum_eq_zero fun k _ => by rw [(hl k).zero (hz k), ofReal_zero, zero_mul], add_zero]
  have near₁ : ∀ z, ‖Θ z - z‖ ≤ e₁ := fun z => by show ‖z + _ - z‖ ≤ e₁; rw [add_sub_cancel_left]; exact m2 z
  have GEb : ∀ z ∈ G.E, fc y z ∈ branch F (p - 1) y '' lowD F η χ a := fun z hz => by
    have h4 : fc y z ∈ G.D (p - 1) := hz
    exact ⟨_, by rw [← G1]; exact G.iter_map (by omega) h4, by rw [← G2]; exact G.g_iter _ (by omega) _ h4⟩
  have discs : ∀ j, j + 1 < p → ∀ z ∈ F.part (lowD F η χ a) (j + 1), Θ z = G.g (j + 1) ((fc y₀)^[j + 1] z) := fun j hj z hz => by
    have hA : z ∈ A (some (some ⟨j + 1, hj⟩)) := by
      have eA : A (some (some ⟨j + 1, hj⟩)) = F.part {z ∈ F.D 0 | green_function η (χ z) ≤ a} (j + 1) := ite_eq_right (Nat.succ_ne_zero j)
      rw [eA]; exact ⟨hz.1, hz.2.1, le_of_lt hz.2.2⟩
    have eu : u (some (some ⟨j + 1, hj⟩)) y z = branch F (j + 1) y ((fc y₀)^[j + 1] z) - z := ite_eq_right (Nat.succ_ne_zero j)
    rw [col (some (some ⟨j + 1, hj⟩)) z hA, eu, G2]; ring
  refine ⟨G, Θ, G1, m1, fun z => by show ‖z + _ - z‖ ≤ e; rw [add_sub_cancel_left]; exact (m2 z).trans e₁e, fun z hz => ?_, fun j hj z hz => ?_, fun z hz hza hzb => ?_, fun z hz hzb hza => ?_, ?_, fun z hz => ?_, fun z hz hz' => ?_, fun z hz h4 h5 => ?_, fun z hz h4 => ?_, fun z hz => ?_⟩
  · rw [col none z hz]; show z + (bconj y₀ y z - z) = _; ring
  · exact discs j hj z hz
  · refine non z fun i h => ?_
    rcases i with - | (- | j)
    · exact W0 z h 0 F.pos hz
    · have h4 : green_function η (χ z) < b / 4 := h.2; linarith
    · obtain ⟨h4, h5⟩ := Wj j z h
      have h6 := h5 (DD F.pos j.2 hz h4).symm
      linarith [h6.2]
  · have hA : z ∈ A (some (some ⟨0, F.pos⟩)) := by
      have eA : A (some (some ⟨0, F.pos⟩)) = {z ∈ F.E | b ≤ 2 * green_function η (χ z) ∧ 2 * green_function η (χ z) ≤ a} := ite_eq_left rfl
      rw [eA]; exact ⟨hz, hzb, hza.le⟩
    have eu : u (some (some ⟨0, F.pos⟩)) y z = z * rt ((branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2) - z := ite_eq_left rfl
    have e1 : Θ z = z * rt ((branch F (p - 1) y ((fc y₀)^[p] z) - y) / z ^ 2) := by rw [col (some (some ⟨0, F.pos⟩)) z hA, eu]; ring
    have h0 : z ≠ 0 := (WE z ⟨hz, by linarith, by linarith⟩).2.2
    have e2 : fc y (Θ z) = G.g (p - 1) ((fc y₀)^[p] z) := by
      rw [e1, fc_eq, mul_pow, rt_sq, mul_div_cancel₀ _ (pow_ne_zero 2 h0), G2]; ring
    have h4 : (fc y₀)^[p] z ∈ G.D 0 := by rw [G1]; exact ⟨F.return_E hz, by rw [ret z hz]; exact hza⟩
    refine ⟨by show fc y (Θ z) ∈ G.D (p - 1); rw [e2]; exact G.g_map _ (by omega) h4, ?_⟩
    rw [← G.return_eq, e2, G.iter_g _ (by omega) _ h4]
  · rw [col (some none) _ rfl]
    show (fc y₀)^[p - 1] y₀ + ((fc y)^[p - 1] y - (fc y₀)^[p - 1] y₀) = _
    ring
  · obtain ⟨h4, h5⟩ := pl1 z (GEb z hz)
    exact ⟨h4, by linarith⟩
  · -- two steps
    have h4 := pl1 _ (GEb _ hz')
    refine pl2 z ⟨(fc y)^[p] z, h4, ?_⟩
    have h5 := G.g_iter (p - 1) (by omega) _ (show fc y z ∈ G.D (p - 1) from hz)
    rwa [G.return_eq, G2] at h5
  · exact hD₁ (mem_thickening_iff.2 ⟨z, ⟨hz, h4, h5⟩, by rw [dist_eq_norm]; linarith [near₁ z]⟩)
  · -- the critical value of `y` is near that of `y₀`
    obtain ⟨u, hu⟩ := m1.homeo.surjective (fc y (Θ z))
    have h5 : fc y₀ z ∈ F.part {z ∈ F.D 0 | green_function η (χ z) ≤ (a + b) / 2} (p - 1) := by
      have h6 : z ∈ F.E := X.mem_E z hz (by show green_function η _ < t; rw [green_function_functional_eq]; linarith)
      exact ⟨h6, by rw [F.return_eq]; exact F.return_E h6, by rw [F.return_eq, ret z h6]; linarith⟩
    have h6 : dist u (fc y₀ z) < d₃ := by
      have g1 := near₁ u
      have g2 := near₁ z
      have g3 : dist y y₀ < d₃ / 2 := hyd
      have g4 : ‖z‖ ≤ |R| := (hR z ⟨hz, h4⟩).trans (le_abs_self R)
      have g5 : ‖Θ z + z‖ ≤ 2 * |R| + 1 := by
        have : Θ z + z = (Θ z - z) + (z + z) := by ring
        rw [this]
        calc _ ≤ ‖Θ z - z‖ + (‖z‖ + ‖z‖) := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
          _ ≤ _ := by linarith
      rw [hu] at g1
      rw [dist_eq_norm] at g3 ⊢
      have g6 : u - fc y₀ z = -(fc y (Θ z) - u) + ((Θ z - z) * (Θ z + z) + (y - y₀)) := by rw [fc_eq, fc_eq]; ring
      have hR0 := abs_nonneg R
      rw [g6]
      calc _ ≤ ‖fc y (Θ z) - u‖ + (‖Θ z - z‖ * ‖Θ z + z‖ + ‖y - y₀‖) := (norm_add_le _ _).trans (by rw [norm_neg]; gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul]))
        _ < e₁ + (e₁ * (2 * |R| + 1) + d₃ / 2) := by
          have : ‖Θ z - z‖ * ‖Θ z + z‖ ≤ e₁ * (2 * |R| + 1) := mul_le_mul g2 g5 (norm_nonneg _) he₁0.le
          linarith
        _ ≤ e₁ * (2 * |R| + 3) + d₃ / 2 := by nlinarith
        _ ≤ d₃ / (2 * (2 * |R| + 3)) * (2 * |R| + 3) + d₃ / 2 := by gcongr
        _ = d₃ := by field_simp; ring
    have h7 := hD₃ (mem_thickening_iff.2 ⟨_, h5, h6⟩)
    show fc y (Θ z) ∈ G.D (p - 1)
    rw [← hu]
    obtain ⟨q, hq⟩ : ∃ q, p - 1 = q + 1 := ⟨p - 2, by omega⟩
    rw [hq] at h7 ⊢
    rw [discs q (by omega) u h7]
    exact G.g_map _ (by omega) (by rw [G1]; exact h7.2)
  · refine hD₂ (mem_thickening_iff.2 ⟨Θ z, ⟨hz.1, le_of_lt hz.2⟩, ?_⟩)
    rw [dist_comm, dist_eq_norm]; linarith [near₁ z]

end

end MLC.Qc

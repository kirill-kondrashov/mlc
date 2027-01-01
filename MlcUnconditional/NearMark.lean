import MlcUnconditional.NearMap

/-!
# The marking for a near parameter

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on markings near a parameter. No code of Kurik, no result of Jaswal.

* `lowFrame`: the frame of the disc `{G ∘ χ < a}`.
* `NearSmall`: the numbers for the nearness.
* `nearR`, `nearRh`: the map and its lift.
* **`near_mark`**: they are an invariant marking with an inverse.
-/

open Set Filter Topology Complex NoWanderingDomains
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Quadratic MLC.Research

noncomputable section

variable {y₀ y η η₁ : ℂ} {p : ℕ} {F : LevelFrame y₀ p} {G : LevelFrame y p} {χ χi χ₁ χ₁i Θ Φ : ℂ → ℂ} {t a b s e c : ℝ} {V₁ : Set ℂ}

lemma rt_re (w : ℂ) : 0 ≤ (rt w).re := by
  by_cases hw : w = 0
  · rw [rt, hw, Complex.zero_cpow (by norm_num)]; simp
  have h1 : rt w = Complex.exp (log w * (1 / 2 : ℂ)) := by rw [rt, Complex.cpow_def_of_ne_zero hw]
  rw [h1, Complex.exp_re]
  have h2 : (log w * (1 / 2 : ℂ)).im = arg w / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, log_im]; ring
  rw [h2]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · linarith [neg_pi_lt_arg w]
  · linarith [arg_le_pi w]

/-- The root of `1 + x` is within `|x|` of `1`. -/
lemma rt_sub_one (w : ℂ) : ‖rt w - 1‖ ≤ ‖w - 1‖ := by
  have h1 : (rt w - 1) * (rt w + 1) = w - 1 := by
    have := rt_sq w; linear_combination this
  have h2 : 1 ≤ ‖rt w + 1‖ := by
    have h3 := Complex.abs_re_le_norm (rt w + 1)
    have h4 := rt_re w
    rw [Complex.add_re, Complex.one_re, abs_of_nonneg (by linarith)] at h3; linarith
  rw [← h1, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h2

lemma lowD_open (X : Tube F η χ χi {w | green_function η w < t}) (a : ℝ) : IsOpen (lowD F η χ a) := ((continuous_green_function η).comp_continuousOn X.cont).isOpen_inter_preimage (F.isOpen 0 F.pos) isOpen_Iio

/-- **The frame of the disc** `{G ∘ χ < a}`. -/
def lowFrame (X : Tube F η χ χi {w | green_function η w < t}) (ha : 0 < a) : LevelFrame y₀ p :=
  F.restrict (lowD F η χ a) (lowD_open X a) (fun _ h => h.1) ⟨F.iter_map (by have := F.pos; omega) F.val_mem, by rw [X.val, green_self X.mem]; exact ha⟩
    fun z hz h => ⟨F.E_sub hz, by
      have h1 : green_function η (χ ((fc y₀)^[p] z)) < a := h.2
      rw [X.conj z hz, green_function_functional_eq] at h1
      linarith [green_function_nonneg η (χ z)]⟩

lemma lowFrame_zero (X : Tube F η χ χi {w | green_function η w < t}) (ha : 0 < a) : (lowFrame X ha).D 0 = lowD F η χ a := F.part_zero fun _ h => h.1

lemma mem_lowFrame_E (X : Tube F η χ χi {w | green_function η w < t}) (ha : 0 < a) {z : ℂ} : z ∈ (lowFrame X ha).E ↔ z ∈ F.E ∧ 2 * green_function η (χ z) < a := by
  have h1 : z ∈ (lowFrame X ha).E ↔ z ∈ F.E ∧ (fc y₀)^[p] z ∈ lowD F η χ a := F.restrict_E (lowD_open X a) (fun _ h => h.1) _ _
  rw [h1]
  refine and_congr_right fun hz => ?_
  have h2 : green_function η (χ ((fc y₀)^[p] z)) = 2 * green_function η (χ z) := by rw [X.conj z hz, green_function_functional_eq]
  exact ⟨fun h => by rw [← h2]; exact h.2, fun h => ⟨F.return_E hz, by rw [h2]; exact h⟩⟩

theorem lowTube (X : Tube F η χ χi {w | green_function η w < t}) (ha : 0 < a) (hat : a < t) : Tube (lowFrame X ha) η χ χi {w | green_function η w < a} := by
  have h0 := lowFrame_zero X ha
  have hsub : ∀ w, green_function η w < a → w ∈ {w | green_function η w < t} := fun w hw => hw.trans hat
  exact
  { mem := X.mem
    cont := by rw [h0]; exact X.cont.mono fun _ h => h.1
    maps := by rw [h0]; exact fun z hz => hz.2
    icont := X.icont.mono hsub
    imaps := by rw [h0]; exact fun w hw => ⟨X.imaps (hsub w hw), by rw [X.right w (hsub w hw)]; exact hw⟩
    left := by rw [h0]; exact fun z hz => X.left z hz.1
    right := fun w hw => X.right w (hsub w hw)
    conj := fun z hz => X.conj z ((mem_lowFrame_E X ha).1 hz).1
    mem_E := by
      rw [h0]
      intro z hz h
      have h1 : green_function η (fc η (χ z)) < a := h
      refine (mem_lowFrame_E X ha).2 ⟨X.mem_E z hz.1 (hsub _ h1), ?_⟩
      rwa [green_function_functional_eq] at h1 }

/-- The small Julia sets are forward invariant. -/
lemma Mark_fwd {y η : ℂ} {F : LevelFrame y p} {χ χi : ℂ → ℂ} {V : Set ℂ} (X : Tube F η χ χi V) (hK : K η ⊆ V) : ∀ z ∈ F.all {z ∈ F.D 0 | χ z ∈ K η}, fc y z ∈ F.all {z ∈ F.D 0 | χ z ∈ K η} := fun z hz => by
  have hp := F.two_le
  obtain ⟨j, hj, h1, h2, h3⟩ := F.mem_all.1 hz
  rcases j with - | j
  · have h3' : χ z ∈ K η := h3
    have hE : z ∈ F.E := X.mem_E z h1 (hK (fc_mem_K_iff.2 h3'))
    refine F.mem_all.2 ⟨p - 1, by omega, hE, ?_⟩
    rw [F.return_eq]; exact ⟨F.return_E hE, by rw [X.conj z hE]; exact fc_mem_K_iff.2 h3'⟩
  · exact F.mem_all.2 ⟨j, by omega, F.map j hj h1, by rw [← Function.iterate_succ_apply]; exact ⟨h2, h3⟩⟩

/-- The image of a straightened disc is open. -/
lemma Tube.isOpen_V {y η : ℂ} {F : LevelFrame y p} {χ χi : ℂ → ℂ} {V : Set ℂ} (X : Tube F η χ χi V) : IsOpen V := by
  have e : V = χ '' F.D 0 := Subset.antisymm (fun w hw => ⟨χi w, X.imaps hw, X.right w hw⟩) X.maps.image_subset
  rw [e]
  exact IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (M := ℂ) (N := ℂ) (F.isOpen 0 F.pos) X.cont (fun a ha b hb h => by rw [← X.left a ha, h, X.left b hb]) rfl

lemma lvl_sub (F : LevelFrame y₀ p) (η : ℂ) (χ : ℂ → ℂ) (r : ℝ) : {z ∈ F.D 0 | green_function η (χ z) ≤ r} ⊆ F.D 0 := fun _ h => h.1

/-- The parts of the discs up to a level. -/
def lowAll (F : LevelFrame y₀ p) (η : ℂ) (χ : ℂ → ℂ) (r : ℝ) : Set ℂ := F.all {z ∈ F.D 0 | green_function η (χ z) ≤ r}

/-- **The numbers for the nearness**: `m` bounds the points from below whose image is off the levels up to `b`, and `d` is the size of the homotopies. -/
structure NearSmall (F : LevelFrame y₀ p) (η : ℂ) (χ : ℂ → ℂ) (a b e : ℝ) (y : ℂ) (m d : ℝ) : Prop where
  hm : 0 < m
  hd : 0 < d
  low : ∀ w, fc y₀ w ∉ lowAll F η χ b → m ≤ ‖w‖
  sq : e + ‖y - y₀‖ < m ^ 2
  he : 0 ≤ e
  hed : e ≤ d
  hqd : (e + ‖y - y₀‖) / m ≤ d
  hdm : 2 * d < m
  apart : ∀ z, z ∉ lowD F η χ (a / 2) → (∀ j, j + 1 < p → z ∉ F.part (lowD F η χ a) (j + 1)) → ∀ u ∈ lowAll F η χ (b / 2), 3 * d ≤ ‖z - u‖

/-- The root near `z`. -/
def nearRoot (y₀ y : ℂ) (Θ : ℂ → ℂ) (z : ℂ) : ℂ := z * rt ((Θ (fc y₀ z) - y) / z ^ 2)

namespace NearDisc

variable (H : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c) {m d : ℝ} (Q : NearSmall F η χ a b e y m d)

include H

lemma ha : 0 < a := H.hb.trans H.hba

/-- **The map** of the plane without the small Julia sets. -/
def R (H : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c) : ℂ → ℂ := (lowFrame H.X H.ha).subst G Θ (nearψ η η₁ χ χ₁i Θ Φ c)

/-- **Its lift.** -/
def Rh (H : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c) : ℂ → ℂ := (lowFrame H.X H.ha).substLift G Θ (nearRoot y₀ y Θ) (nearψ η η₁ χ χ₁i Θ Φ c) (nearψ η η₁ χ χ₁i Θ Φ c)

lemma D0 : (lowFrame H.X H.ha).D 0 = lowD F η χ a := lowFrame_zero H.X H.ha

lemma lowAll_iff {r : ℝ} (hr : r < a) {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ (lowFrame H.X H.ha).D j) : z ∈ lowAll F η χ r ↔ green_function η (χ ((fc y₀)^[j] z)) ≤ r := by
  have h1 : z ∈ F.D j ∧ (fc y₀)^[j] z ∈ lowD F η χ a := hz
  rw [lowAll, F.mem_all_iff (lvl_sub F η χ r) hj h1.1]
  exact ⟨fun h => h.2, fun h => ⟨h1.2.1, h⟩⟩

lemma isClosed_lowAll {r : ℝ} (hr : r < t) : IsClosed (lowAll F η χ r) := F.isClosed_all (H.X.compact_level hr) (lvl_sub F η χ r)

lemma lowAll_D {r : ℝ} (hr : r < a) {z : ℂ} (hz : z ∈ lowAll F η χ r) : ∃ j < p, z ∈ (lowFrame H.X H.ha).D j := by
  obtain ⟨j, hj, h1, h2, h3⟩ := F.mem_all.1 hz
  exact ⟨j, hj, h1, h2, by linarith⟩

lemma R_on {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ (lowFrame H.X H.ha).D j) : H.R z = G.g j (nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[j] z)) := subst_on hj hz

/-- Off the levels up to `b` the map is `Θ`. -/
lemma R_eq {z : ℂ} (hz : z ∉ lowAll F η χ b) : H.R z = Θ z := by
  by_cases h : ∃ j < p, z ∈ (lowFrame H.X H.ha).D j
  · obtain ⟨j, hj, h⟩ := h
    have h1 := not_le.1 ((not_congr (H.lowAll_iff H.hba hj h)).1 hz)
    have h2 : z ∈ F.D j ∧ (fc y₀)^[j] z ∈ lowD F η χ a := h
    rw [H.R_on hj h, H.eq_Θ h2.2.1 (by linarith [H.hb]) h2.2.2]
    rcases j with - | j
    · have h3 : Θ z = z := H.N.id_near z h2.2.1 h2.2.2 h1.le
      show G.g 0 (Θ z) = Θ z
      rw [h3]; exact G.g_zero (by rw [H.N.D_zero]; exact h2.2)
    · rw [H.N.id_near _ h2.2.1 h2.2.2 h1.le]
      exact (H.N.discs j hj z h2).symm
  · push Not at h; exact subst_off h

/-- On the disc `D 0` above the level `b / 2` the map is `Θ`. -/
lemma R_zero {z : ℂ} (hz : z ∈ lowD F η χ a) (h : b / 2 ≤ green_function η (χ z)) : H.R z = Θ z := by
  rw [H.R_on F.pos (by rw [H.D0]; exact hz)]
  show G.g 0 (nearψ η η₁ χ χ₁i Θ Φ c z) = _
  rw [H.eq_Θ hz.1 h hz.2]
  exact G.g_zero (H.N.off H.X H.X₁ H.hK₁ H.hb H.hba H.hab H.hat hz.1 h hz.2).1

/-- `Θ` takes only points of the discs into the discs. -/
lemma Θ_off {j : ℕ} (hj : j < p) {z : ℂ} (hz : Θ z ∈ G.D j) : z ∈ (lowFrame H.X H.ha).D j := by
  rcases j with - | j
  · rw [H.D0]; exact H.away z (by rw [← H.N.D_zero]; exact hz)
  · have h1 := G.iter_map hj hz
    rw [H.N.D_zero] at h1
    have h2 : F.g (j + 1) ((fc y)^[j + 1] (Θ z)) ∈ F.part (lowD F η χ a) (j + 1) := (F.g_mem_part hj h1.1).2 h1
    have h3 := H.N.discs j hj _ h2
    rw [F.iter_g _ hj _ h1.1, G.g_iter _ hj _ hz] at h3
    rw [← H.N.diffeo.homeo.injective h3]; exact h2

/-- The map of the disc is continuous. -/
lemma ψ_cont {z : ℂ} (hz : z ∈ lowD F η χ a) (hK : χ z ∉ K η) : ContinuousAt (nearψ η η₁ χ χ₁i Θ Φ c) z := by
  have hbc := H.hbc
  have hb := H.hb
  have o := lowD_open H.X a
  have cG : ContinuousAt (fun z => green_function η (χ z)) z := ((continuous_green_function η).comp_continuousOn H.X.cont).continuousAt ((F.isOpen 0 F.pos).mem_nhds hz.1)
  by_cases h : b / 2 < green_function η (χ z)
  · refine H.N.diffeo.homeo.continuous.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [o.mem_nhds hz, cG.eventually (lt_mem_nhds h)] with w h1 h2 using H.eq_Θ h1.1 (le_of_lt h2) h1.2
  · obtain ⟨v, hv, e1, e2, -⟩ := H.coord hz.1 hK
    have hvc : v.im < c := by linarith
    have c1 : ContinuousAt (ringMap η η₁ Φ) (χ z) := (continuousOn_ringMap H.X.mem H.X₁.mem H.P.ringCover).continuousAt ((isOpen_compl_K η).mem_nhds hK)
    have h2 := H.mem_V hv hvc.le
    have hVo : IsOpen V₁ := H.X₁.isOpen_V
    have c2 : ContinuousAt χ₁i (ringMap η η₁ Φ (χ z)) := H.X₁.icont.continuousAt (hVo.mem_nhds (by rw [← e1, ringMap_pt H.X.mem H.P.ringCover hv]; exact h2))
    have c3 : ContinuousAt χ z := H.X.cont.continuousAt ((F.isOpen 0 F.pos).mem_nhds hz.1)
    have c4 : ContinuousAt (fun z => χ₁i (ringMap η η₁ Φ (χ z))) z := ContinuousAt.comp (g := χ₁i) (f := fun z => ringMap η η₁ Φ (χ z)) c2 (ContinuousAt.comp (g := ringMap η η₁ Φ) (f := χ) c1 c3)
    refine c4.congr_of_eventuallyEq ?_
    filter_upwards [cG.eventually (gt_mem_nhds (show green_function η (χ z) < c by rw [e2]; exact hvc))] with w hw using ite_eq_left (le_of_lt hw)

/-- The small Julia sets. -/
def J₀ (_ : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c) : Set ℂ := {z ∈ lowD F η χ a | χ z ∈ K η}

def J₁ (_ : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c) : Set ℂ := {z ∈ G.D 0 | χ₁ z ∈ K η₁}

lemma J₀_D : H.J₀ ⊆ (lowFrame H.X H.ha).D 0 := by rw [H.D0]; exact fun _ h => h.1

lemma J₁_D : H.J₁ ⊆ G.D 0 := fun _ h => h.1

lemma J₀_iff {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ (lowFrame H.X H.ha).D j) : z ∈ (lowFrame H.X H.ha).all H.J₀ ↔ χ ((fc y₀)^[j] z) ∈ K η := by
  rw [LevelFrame.mem_all_iff _ H.J₀_D hj hz]
  have h1 : z ∈ F.D j ∧ (fc y₀)^[j] z ∈ lowD F η χ a := hz
  exact ⟨fun h => h.2, fun h => ⟨h1.2, h⟩⟩

lemma J₁_iff {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ G.D j) : z ∈ G.all H.J₁ ↔ χ₁ ((fc y)^[j] z) ∈ K η₁ := by
  rw [LevelFrame.mem_all_iff _ H.J₁_D hj hz]
  exact ⟨fun h => h.2, fun h => ⟨G.iter_map hj hz, h⟩⟩

lemma J₀_low {r : ℝ} (hr : 0 ≤ r) (hra : r < a) : (lowFrame H.X H.ha).all H.J₀ ⊆ lowAll F η χ r := fun z hz => by
  obtain ⟨j, hj, h1, -⟩ := (lowFrame H.X H.ha).mem_all.1 hz
  rw [H.lowAll_iff hra hj h1, (green_function_eq_zero_iff_mem_K η _).2 ((H.J₀_iff hj h1).1 hz)]; exact hr

/-- The value of the map in a disc. -/
lemma R_disc {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ (lowFrame H.X H.ha).D j) (hJ : z ∉ (lowFrame H.X H.ha).all H.J₀) :
    H.R z = G.g j (nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[j] z)) ∧ nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[j] z) ∈ G.D 0 ∧ χ₁ (nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[j] z)) ∉ K η₁ ∧ H.R z ∈ G.D j ∧ H.R z ∉ G.all H.J₁ := by
  have h1 : z ∈ F.D j ∧ (fc y₀)^[j] z ∈ lowD F η χ a := hz
  obtain ⟨h2, h3⟩ := H.maps h1.2 fun h => hJ ((H.J₀_iff hj hz).2 h)
  have h4 := H.R_on hj hz
  have h5 : H.R z ∈ G.D j := by rw [h4]; exact G.g_map j hj h2
  exact ⟨h4, h2, h3, h5, fun h => h3 (by have := (H.J₁_iff hj h5).1 h; rwa [h4, G.iter_g j hj _ h2] at this)⟩

lemma R_maps {z : ℂ} (hJ : z ∉ (lowFrame H.X H.ha).all H.J₀) : H.R z ∉ G.all H.J₁ := by
  by_cases h : ∃ j < p, z ∈ (lowFrame H.X H.ha).D j
  · obtain ⟨j, hj, h⟩ := h; exact (H.R_disc hj h hJ).2.2.2.2
  · push Not at h
    intro h1
    have h2 : H.R z = Θ z := subst_off h
    obtain ⟨j, hj, h3, -⟩ := G.mem_all.1 h1
    rw [h2] at h3; exact h j hj (H.Θ_off hj h3)

lemma R_cont {z : ℂ} (hJ : z ∉ (lowFrame H.X H.ha).all H.J₀) : ContinuousAt H.R z := by
  by_cases h : ∃ j < p, z ∈ (lowFrame H.X H.ha).D j
  · obtain ⟨j, hj, h⟩ := h
    have h1 : z ∈ F.D j ∧ (fc y₀)^[j] z ∈ lowD F η χ a := h
    have c1 := H.ψ_cont h1.2 fun h' => hJ ((H.J₀_iff hj h).2 h')
    have c2 : ContinuousAt (G.g j) (nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[j] z)) := (G.g_cont j hj).continuousAt ((G.isOpen 0 G.pos).mem_nhds (H.R_disc hj h hJ).2.1)
    have c3 : ContinuousAt (fun w => G.g j (nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[j] w))) z := ContinuousAt.comp (g := G.g j) (f := fun w => nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[j] w)) c2 (ContinuousAt.comp (g := nearψ η η₁ χ χ₁i Θ Φ c) (f := (fc y₀)^[j]) c1 (continuous_iter_fc y₀ j).continuousAt)
    refine c3.congr_of_eventuallyEq ?_
    filter_upwards [((lowFrame H.X H.ha).isOpen j hj).mem_nhds h] with w hw using H.R_on hj hw
  · have h1 : z ∉ lowAll F η χ b := fun h' => h (H.lowAll_D H.hba h')
    refine H.N.diffeo.homeo.continuous.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [(H.isClosed_lowAll (H.hba.trans H.hat)).isOpen_compl.mem_nhds h1] with w hw using H.R_eq hw

/-! ### The lift -/

lemma Rh_E {z : ℂ} (hz : z ∈ (lowFrame H.X H.ha).E) : H.Rh z = nearψ η η₁ χ χ₁i Θ Φ c z := ite_eq_left hz

lemma Rh_D {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : z ∈ (lowFrame H.X H.ha).D (j + 1)) : H.Rh z = H.R z := by
  show (lowFrame H.X H.ha).substLift G Θ _ _ _ z = _
  rw [LevelFrame.substLift, ite_eq_right ((lowFrame H.X H.ha).notMem_E hj hz), ite_eq_left ⟨j, hj, hz⟩]; rfl

lemma Rh_neg {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : -z ∈ (lowFrame H.X H.ha).D (j + 1)) : H.Rh z = -H.R (-z) := by
  show (lowFrame H.X H.ha).substLift G Θ _ _ _ z = _
  rw [LevelFrame.substLift, ite_eq_right ((lowFrame H.X H.ha).neg_notMem_E hj hz), ite_eq_right, ite_eq_left ⟨j, hj, hz⟩]
  · rfl
  · rintro ⟨i, hi, h⟩; exact (lowFrame H.X H.ha).neg_notMem_D hj hi hz h

lemma Rh_off {z : ℂ} (h1 : z ∉ (lowFrame H.X H.ha).E) (h2 : ∀ j, j + 1 < p → z ∉ (lowFrame H.X H.ha).D (j + 1)) (h3 : ∀ j, j + 1 < p → -z ∉ (lowFrame H.X H.ha).D (j + 1)) : H.Rh z = nearRoot y₀ y Θ z := by
  show (lowFrame H.X H.ha).substLift G Θ _ _ _ z = _
  rw [LevelFrame.substLift, ite_eq_right h1, ite_eq_right (by rintro ⟨j, hj, h⟩; exact h2 j hj h), ite_eq_right (by rintro ⟨j, hj, h⟩; exact h3 j hj h)]

lemma cases_z (z : ℂ) : z ∈ (lowFrame H.X H.ha).E ∨ (∃ j, j + 1 < p ∧ z ∈ (lowFrame H.X H.ha).D (j + 1)) ∨ (∃ j, j + 1 < p ∧ -z ∈ (lowFrame H.X H.ha).D (j + 1)) ∨
    (z ∉ (lowFrame H.X H.ha).E ∧ (∀ j, j + 1 < p → z ∉ (lowFrame H.X H.ha).D (j + 1)) ∧ ∀ j, j + 1 < p → -z ∉ (lowFrame H.X H.ha).D (j + 1)) := by
  by_cases h1 : z ∈ (lowFrame H.X H.ha).E
  · exact .inl h1
  by_cases h2 : ∃ j, j + 1 < p ∧ z ∈ (lowFrame H.X H.ha).D (j + 1)
  · exact .inr (.inl h2)
  by_cases h3 : ∃ j, j + 1 < p ∧ -z ∈ (lowFrame H.X H.ha).D (j + 1)
  · exact .inr (.inr (.inl h3))
  · push Not at h2 h3; exact .inr (.inr (.inr ⟨h1, h2, h3⟩))

lemma fwd : ∀ z ∈ (lowFrame H.X H.ha).all H.J₀, fc y₀ z ∈ (lowFrame H.X H.ha).all H.J₀ := fun z hz => by
  have hp := F.two_le
  obtain ⟨j, hj, h1, -⟩ := (lowFrame H.X H.ha).mem_all.1 hz
  have h2 := (H.J₀_iff hj h1).1 hz
  rcases j with - | j
  · have h2' : χ z ∈ K η := h2
    have hE : z ∈ (lowFrame H.X H.ha).E := (lowTube H.X H.ha H.hat).mem_E z h1 (by show green_function η _ < a; rw [(green_function_eq_zero_iff_mem_K η _).2 (fc_mem_K_iff.2 h2')]; exact H.ha)
    refine (H.J₀_iff (j := p - 1) (by omega) hE).2 ?_
    rw [F.return_eq, (lowTube H.X H.ha H.hat).conj z hE, fc_mem_K_iff]; exact h2
  · exact (H.J₀_iff (by omega) ((lowFrame H.X H.ha).map j hj h1)).2 h2

lemma E_J {z : ℂ} (hz : z ∈ (lowFrame H.X H.ha).E) : fc y₀ z ∈ (lowFrame H.X H.ha).all H.J₀ ↔ χ z ∈ K η := by
  have hp := F.two_le
  rw [H.J₀_iff (j := p - 1) (by omega) hz, F.return_eq, (lowTube H.X H.ha H.hat).conj z hz, fc_mem_K_iff]

lemma ne_zero {z : ℂ} (hz : z ∉ (lowFrame H.X H.ha).E) : z ≠ 0 := fun h => hz (h ▸ (lowFrame H.X H.ha).zero_mem_E)

lemma fc_root {z : ℂ} (hz : z ≠ 0) : fc y (nearRoot y₀ y Θ z) = Θ (fc y₀ z) := by
  rw [nearRoot, fc_eq, mul_pow, rt_sq, mul_div_cancel₀ _ (pow_ne_zero 2 hz)]; ring

/-- **The lift relation.** -/
lemma semi {z : ℂ} (hJ : fc y₀ z ∉ (lowFrame H.X H.ha).all H.J₀) : fc y (H.Rh z) = H.R (fc y₀ z) := by
  have hp := F.two_le
  have disc : ∀ j, j + 1 < p → ∀ w ∈ (lowFrame H.X H.ha).D (j + 1), fc y₀ w ∉ (lowFrame H.X H.ha).all H.J₀ → fc y (H.R w) = H.R (fc y₀ w) := fun j hj w hw hwJ => by
    have h1 := (lowFrame H.X H.ha).map j hj hw
    obtain ⟨g1, g2, -⟩ := H.R_disc (by omega) h1 hwJ
    rw [H.R_on hj hw, Function.iterate_succ_apply, G.fc_g hj g2, g1]
  rcases H.cases_z z with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨h1, h2, h3⟩
  · have hK : χ z ∉ K η := fun e => hJ ((H.E_J h).2 e)
    obtain ⟨g1, g2⟩ := (mem_lowFrame_E H.X H.ha).1 h
    obtain ⟨g3, g4⟩ := H.conj g1 g2 hK
    rw [H.Rh_E h, ← G.g_iter (p - 1) (by omega) _ (show fc y (nearψ η η₁ χ χ₁i Θ Φ c z) ∈ G.D (p - 1) from g3), G.return_eq, g4, H.R_on (j := p - 1) (by omega) h, F.return_eq]
  · rw [H.Rh_D hj h, disc j hj z h hJ]
  · rw [H.Rh_neg hj h, fc_neg, disc j hj _ h (by rw [fc_neg]; exact hJ), fc_neg]
  · rw [H.Rh_off h1 h2 h3, H.fc_root (H.ne_zero h1)]
    refine (subst_off fun j hj h => ?_).symm
    by_cases e : j = p - 1
    · subst e; exact h1 h
    · have h4 : fc y₀ z ∈ (lowFrame H.X H.ha).part univ j := ⟨h, mem_univ _⟩
      rcases ((lowFrame H.X H.ha).preimage_part (by omega)).1 h4 with h5 | h5
      · exact h2 j (by omega) h5.1
      · exact h3 j (by omega) h5.1

lemma Rh_odd {z : ℂ} (hJ : fc y₀ z ∉ (lowFrame H.X H.ha).all H.J₀) : H.Rh (-z) = -H.Rh z := by
  have hnE : ∀ w, w ∈ (lowFrame H.X H.ha).E → -w ∈ (lowFrame H.X H.ha).E := fun w hw => by
    show fc y₀ (-w) ∈ (lowFrame H.X H.ha).D (p - 1); rw [fc_neg]; exact hw
  rcases H.cases_z z with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨g1, g2⟩ := (mem_lowFrame_E H.X H.ha).1 h
    rw [H.Rh_E h, H.Rh_E (hnE z h), H.odd g1 g2 fun e => hJ ((H.E_J h).2 e)]
  · rw [H.Rh_D hj h, H.Rh_neg hj (z := -z) (by rw [neg_neg]; exact h), neg_neg]
  · rw [H.Rh_neg hj h, H.Rh_D hj h, neg_neg]
  · rw [H.Rh_off h1 h2 h3, H.Rh_off (fun h => h1 (by have := hnE _ h; rwa [neg_neg] at this)) h3 (fun j hj => by rw [neg_neg]; exact h2 j hj), nearRoot, nearRoot, fc_neg, neg_sq, neg_mul]

/-! ### Near the identity -/

include Q

/-- The root is near the point, and it is the only root near it. -/
lemma root_near {w : ℂ} (hw : fc y₀ w ∉ lowAll F η χ b) : ‖(Θ (fc y₀ w) - y) / w ^ 2 - 1‖ < 1 ∧ ‖nearRoot y₀ y Θ w - w‖ ≤ d ∧ ∀ u, fc y u = Θ (fc y₀ w) → ‖u - w‖ ≤ d → u = nearRoot y₀ y Θ w := by
  have h1 := Q.low w hw
  have hm := Q.hm
  have hw0 : 0 < ‖w‖ := hm.trans_le h1
  have hw1 : w ≠ 0 := norm_pos_iff.1 hw0
  have h2 : ‖Θ (fc y₀ w) - y - w ^ 2‖ ≤ e + ‖y - y₀‖ := by
    have e1 : Θ (fc y₀ w) - y - w ^ 2 = (Θ (fc y₀ w) - fc y₀ w) - (y - y₀) := by rw [fc_eq]; ring
    rw [e1]; exact (norm_sub_le _ _).trans (by gcongr; exact H.N.near _)
  have h3 : ‖(Θ (fc y₀ w) - y) / w ^ 2 - 1‖ = ‖Θ (fc y₀ w) - y - w ^ 2‖ / ‖w‖ ^ 2 := by rw [div_sub_one (pow_ne_zero 2 hw1), norm_div, norm_pow]
  have h4 : ‖nearRoot y₀ y Θ w - w‖ ≤ d := by
    have e1 : nearRoot y₀ y Θ w - w = w * (rt ((Θ (fc y₀ w) - y) / w ^ 2) - 1) := by rw [nearRoot]; ring
    rw [e1, norm_mul]
    calc ‖w‖ * ‖rt ((Θ (fc y₀ w) - y) / w ^ 2) - 1‖ ≤ ‖w‖ * (‖Θ (fc y₀ w) - y - w ^ 2‖ / ‖w‖ ^ 2) := by rw [← h3]; gcongr; exact rt_sub_one _
      _ = ‖Θ (fc y₀ w) - y - w ^ 2‖ / ‖w‖ := by field_simp
      _ ≤ (e + ‖y - y₀‖) / m := by have := Q.he; gcongr
      _ ≤ d := Q.hqd
  refine ⟨?_, h4, fun u hu hud => ?_⟩
  · rw [h3, div_lt_one (by positivity)]
    calc _ ≤ e + ‖y - y₀‖ := h2
      _ < m ^ 2 := Q.sq
      _ ≤ ‖w‖ ^ 2 := by gcongr
  · rw [← H.fc_root hw1] at hu
    rcases fc_eq_iff.1 hu with h | h
    · exact h
    · exfalso
      have h5 : 2 * w = -(u - w) - (nearRoot y₀ y Θ w - w) + 0 := by rw [h]; ring
      have h6 : 2 * ‖w‖ ≤ d + d := by
        rw [show (2 : ℝ) * ‖w‖ = ‖2 * w‖ by rw [norm_mul, Complex.norm_two], h5, add_zero]
        exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hud h4)
      linarith [Q.hdm, Q.hd]

/-- Off the preimage of the levels up to `b` the lift is the root near the point. -/
lemma Rh_root {w : ℂ} (hw : fc y₀ w ∉ lowAll F η χ b) : H.Rh w = nearRoot y₀ y Θ w := by
  have hJ : fc y₀ w ∉ (lowFrame H.X H.ha).all H.J₀ := fun h => hw (H.J₀_low H.hb.le H.hba h)
  have hp := F.two_le
  have h1 : fc y (H.Rh w) = Θ (fc y₀ w) := by rw [H.semi hJ, H.R_eq hw]
  have key : ∀ j, j + 1 < p → ∀ w ∈ (lowFrame H.X H.ha).D (j + 1), fc y₀ w ∉ lowAll F η χ b → H.R w = Θ w := fun j hj w h hw => H.R_eq fun h2 => hw (by
    have h3 := (H.lowAll_iff H.hba hj h).1 h2
    exact (H.lowAll_iff H.hba (by omega) ((lowFrame H.X H.ha).map j hj h)).2 h3)
  rcases H.cases_z w with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨g1, g2, g3⟩
  · refine (H.root_near Q hw).2.2 _ h1 ?_
    obtain ⟨g1, g2⟩ := (mem_lowFrame_E H.X H.ha).1 h
    have g3 := not_le.1 ((not_congr (H.lowAll_iff H.hba (j := p - 1) (by omega) h)).1 hw)
    rw [F.return_eq, H.ret g1] at g3
    rw [H.Rh_E h, H.eq_Θ (F.E_sub g1) (by linarith) (by linarith [green_function_nonneg η (χ w)])]
    exact (H.N.near w).trans Q.hed
  · refine (H.root_near Q hw).2.2 _ h1 ?_
    rw [H.Rh_D hj h, key j hj w h hw]; exact (H.N.near w).trans Q.hed
  · refine (H.root_near Q hw).2.2 _ h1 ?_
    rw [H.Rh_neg hj h, key j hj _ h (by rw [fc_neg]; exact hw)]
    rw [show -Θ (-w) - w = -(Θ (-w) - -w) by ring, norm_neg]; exact (H.N.near _).trans Q.hed
  · exact H.Rh_off g1 g2 g3

lemma root_cont {z : ℂ} (hw : fc y₀ z ∉ lowAll F η χ b) : ContinuousAt (nearRoot y₀ y Θ) z := by
  have h1 := (H.root_near Q hw).1
  have h2 := mem_slitPlane_of_norm_lt_one h1
  rw [add_sub_cancel] at h2
  have h3 : z ≠ 0 := norm_pos_iff.1 (Q.hm.trans_le (Q.low z hw))
  have ca : Continuous fun w => Θ (fc y₀ w) - y := (H.N.diffeo.homeo.continuous.comp (continuous_fc' y₀)).sub continuous_const
  have c0 : ContinuousAt (fun w => (Θ (fc y₀ w) - y) / w ^ 2) z := ca.continuousAt.div (continuous_pow 2).continuousAt (pow_ne_zero 2 h3)
  have c2 : ContinuousAt (fun w => rt ((Θ (fc y₀ w) - y) / w ^ 2)) z := ContinuousAt.comp (g := rt) (f := fun w => (Θ (fc y₀ w) - y) / w ^ 2) (rt_cont h2) c0
  exact continuousAt_id.mul c2

lemma Rh_cont {z : ℂ} (hJ : fc y₀ z ∉ (lowFrame H.X H.ha).all H.J₀) : ContinuousAt H.Rh z := by
  have hnJ : z ∉ (lowFrame H.X H.ha).all H.J₀ := fun h => hJ (H.fwd z h)
  by_cases hw : fc y₀ z ∈ lowAll F η χ b
  · rcases H.cases_z z with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨g1, g2, g3⟩
    · obtain ⟨g1, g2⟩ := (mem_lowFrame_E H.X H.ha).1 h
      refine (H.ψ_cont ⟨F.E_sub g1, by linarith [green_function_nonneg η (χ z)]⟩ fun e => hJ ((H.E_J h).2 e)).congr_of_eventuallyEq ?_
      filter_upwards [(lowFrame H.X H.ha).isOpen_E.mem_nhds h] with w hw using H.Rh_E hw
    · refine (H.R_cont hnJ).congr_of_eventuallyEq ?_
      filter_upwards [((lowFrame H.X H.ha).isOpen _ hj).mem_nhds h] with w hw using H.Rh_D hj hw
    · have h1 : -z ∉ (lowFrame H.X H.ha).all H.J₀ := fun h' => hJ (by rw [← fc_neg]; exact H.fwd _ h')
      have c1 : ContinuousAt (fun w => -H.R (-w)) z := (ContinuousAt.comp (g := H.R) (f := fun w => -w) (H.R_cont h1) continuous_neg.continuousAt).neg
      refine c1.congr_of_eventuallyEq ?_
      filter_upwards [(((lowFrame H.X H.ha).isOpen _ hj).preimage continuous_neg).mem_nhds h] with w hw using H.Rh_neg hj hw
    · -- the image is in no disc
      exfalso
      obtain ⟨j, hj, h⟩ := H.lowAll_D H.hba hw
      by_cases e : j = p - 1
      · subst e; exact g1 h
      · have h4 : fc y₀ z ∈ (lowFrame H.X H.ha).part univ j := ⟨h, mem_univ _⟩
        rcases ((lowFrame H.X H.ha).preimage_part (by omega)).1 h4 with h5 | h5
        · exact g2 j (by omega) h5.1
        · exact g3 j (by omega) h5.1
  · have c1 := H.root_cont Q hw
    refine c1.congr_of_eventuallyEq ?_
    filter_upwards [((H.isClosed_lowAll (H.hba.trans H.hat)).preimage (continuous_fc' y₀)).isOpen_compl.mem_nhds hw] with w hw using H.Rh_root Q hw

omit Q in
lemma deep_J {j : ℕ} (hj : j < p) {x : ℂ} (h3 : x ∈ G.D j) (h4 : χ₁ ((fc y)^[j] x) ∈ K η₁) : (fc y)^[j] x ∈ lowD F η χ (b / 2) := by
  have h5 := G.iter_map hj h3
  have h6 : (fc y)^[j] x ∈ G.E := H.X₁.mem_E _ h5 (H.hK₁ (fc_mem_K_iff.2 h4))
  have h7 : (fc y)^[p] ((fc y)^[j] x) ∈ G.E := H.X₁.mem_E _ (G.return_E h6) (H.hK₁ (by rw [H.X₁.conj _ h6]; exact fc_mem_K_iff.2 (fc_mem_K_iff.2 h4)))
  exact H.N.deep _ h6 h7

omit Q in
/-- A point of a disc with a deep image is the image of a point of the levels up to `b / 2`. -/
lemma exists_low {j : ℕ} (hj : j + 1 < p) {x : ℂ} (h3 : x ∈ G.D (j + 1)) (h8 : (fc y)^[j + 1] x ∈ lowD F η χ (b / 2)) : ∃ u ∈ lowAll F η χ (b / 2), Θ u = x := by
  have hb := H.hb
  have h9 : F.g (j + 1) ((fc y)^[j + 1] x) ∈ F.part (lowD F η χ (b / 2)) (j + 1) := (F.g_mem_part hj h8.1).2 h8
  have g1 : F.g (j + 1) ((fc y)^[j + 1] x) ∈ F.part (lowD F η χ a) (j + 1) := ⟨h9.1, h9.2.1, by linarith [h9.2.2, H.hba]⟩
  have g2 := H.N.discs j hj _ g1
  rw [F.iter_g _ hj _ h8.1] at g2
  have g3 := G.g_iter _ hj _ h3
  exact ⟨_, F.mem_all.2 ⟨j + 1, hj, h9.1, h9.2.1, le_of_lt h9.2.2⟩, g2.trans g3⟩

/-- Points off the pull back and the discs are far from the small Julia sets of `y`. -/
lemma apart {z : ℂ} (h1 : z ∉ (lowFrame H.X H.ha).E) (h2 : ∀ j, j + 1 < p → z ∉ (lowFrame H.X H.ha).D (j + 1)) {x : ℂ} (hx : x ∈ G.all H.J₁) : 2 * d ≤ ‖z - x‖ := by
  obtain ⟨j, hj, h3, -⟩ := G.mem_all.1 hx
  have h8 := H.deep_J hj h3 ((H.J₁_iff hj h3).1 hx)
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ lowAll F η χ (b / 2), ‖u - x‖ ≤ d := by
    rcases j with - | j
    · exact ⟨x, F.mem_all.2 ⟨0, F.pos, h8.1, h8.1, le_of_lt h8.2⟩, by rw [sub_self, norm_zero]; exact Q.hd.le⟩
    · obtain ⟨u, hu, e⟩ := H.exists_low hj h3 h8
      refine ⟨u, hu, ?_⟩
      have h5 := (H.N.near u).trans Q.hed
      rwa [e, norm_sub_rev] at h5
  have h9 := Q.apart z (fun h => h1 ((mem_lowFrame_E H.X H.ha).2 ⟨H.mem_E h.1 (by linarith [h.2]), by linarith [h.2]⟩)) h2 u hu
  have g1 : ‖z - u‖ ≤ ‖z - x‖ + ‖u - x‖ := by
    rw [show z - u = (z - x) - (u - x) by ring]; exact norm_sub_le _ _
  linarith

omit Q in
lemma neg_low {r : ℝ} (hr : 2 * r < a) {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : -z ∈ (lowFrame H.X H.ha).D (j + 1)) : z ∉ lowAll F η χ r := fun h => by
  obtain ⟨i, hi, h1, h2, h3⟩ := F.mem_all.1 h
  have ha := H.ha
  by_cases hr0 : r < a
  · rcases i with - | i
    · exact (lowFrame H.X H.ha).neg_notMem_E hj hz ((mem_lowFrame_E H.X H.ha).2 ⟨H.mem_E h1 (by linarith [show green_function η (χ z) ≤ r from h3]), by linarith [show green_function η (χ z) ≤ r from h3]⟩)
    · exact (lowFrame H.X H.ha).neg_notMem_D hj hi hz ⟨h1, h2, by linarith⟩
  · linarith

omit Q in
/-- The map is `Θ` off the levels up to `r ≥ b / 2`, `r < a / 2`, unless the point is in another disc. -/
lemma R_Θ {r : ℝ} (hr : b / 2 ≤ r) {z : ℂ} (hz : z ∉ lowAll F η χ r) (h : ∀ j, j + 1 < p → z ∉ (lowFrame H.X H.ha).D (j + 1)) : H.R z = Θ z := by
  by_cases h0 : z ∈ lowD F η χ a
  · refine H.R_zero h0 ?_
    by_contra hno
    exact hz (F.mem_all.2 ⟨0, F.pos, h0.1, h0.1, by show green_function η (χ z) ≤ r; linarith⟩)
  · refine subst_off fun j hj h' => ?_
    rcases j with - | j
    · rw [H.D0] at h'; exact h0 h'
    · exact h j hj h'

omit Q in
/-- The zone of the marking. -/
lemma zone_neg {s' : ℝ} (hs' : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s') {z : ℂ} (hz : z ∈ (lowFrame H.X H.ha).zone H.J₀ {z | s' ≤ green_function y₀ z}) {j : ℕ} (hj : j + 1 < p) : -z ∉ (lowFrame H.X H.ha).D (j + 1) := fun h => by
  rcases hz with (hz | hz) | hz
  · have h1 : green_function y₀ (-z) = green_function y₀ z := by
      have g1 := green_function_functional_eq y₀ z
      have g2 := green_function_functional_eq y₀ (-z)
      rw [fc_neg] at g2; linarith
    have h2 := hs' _ hj _ h.1
    rw [h1] at h2; exact not_le.2 h2 hz
  · exact (lowFrame H.X H.ha).neg_notMem_E hj h hz.1
  · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
    exact (lowFrame H.X H.ha).neg_notMem_D hj hi h hz.1

/-- **On the zone the lift is the map.** -/
lemma eq_zone (hy₀ : y₀ ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hs : 0 < s) (hD : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s) {z : ℂ} (hz : z ∈ (lowFrame H.X H.ha).zone H.J₀ {z | s ≤ green_function y₀ z}) : H.Rh z = H.R z := by
  rcases hz with (hz | hz) | hz
  · have hz' : s ≤ green_function y₀ z := hz
    have offl : ∀ w, s ≤ green_function y₀ w → w ∉ lowAll F η χ b := fun w hw h => by
      obtain ⟨j, hj, h1, -⟩ := F.mem_all.1 h; exact not_le.2 (hD j hj w h1) hw
    have h1 : s ≤ green_function y₀ (fc y₀ z) := by rw [green_function_functional_eq]; linarith
    have hK : z ∉ K y₀ := fun h => by rw [(green_function_eq_zero_iff_mem_K y₀ z).2 h] at hz'; linarith
    rw [H.Rh_root Q (offl _ h1), H.R_eq (offl z hz')]
    refine ((H.root_near Q (offl _ h1)).2.2 _ ?_ ((H.N.near z).trans Q.hed)).symm
    rw [H.N.far z hz', H.N.far _ h1, bconj_fc hy₀ hy hK]
  · have h1 : z ∈ (lowFrame H.X H.ha).D 0 := (lowFrame H.X H.ha).E_sub hz.1
    have h2 : z ∉ (lowFrame H.X H.ha).all H.J₀ := fun h => hz.2 (((lowFrame H.X H.ha).mem_all_zero H.J₀_D h1).1 h)
    obtain ⟨g1, g2, -⟩ := H.R_disc F.pos h1 h2
    rw [H.Rh_E hz.1, g1]; exact (G.g_zero g2).symm
  · obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
    exact H.Rh_D hj hz.1

omit Q in
lemma J₁_neg {j : ℕ} (hj : j + 1 < p) {x : ℂ} (hx : -x ∈ G.D (j + 1)) : x ∉ G.all H.J₁ := fun h => by
  obtain ⟨i, hi, h1, h2, h3⟩ := G.mem_all.1 h
  rcases i with - | i
  · exact G.neg_notMem_E hj hx (H.X₁.mem_E x h1 (H.hK₁ (fc_mem_K_iff.2 h3)))
  · exact G.neg_notMem_D hj hi hx h1

/-- **The straight homotopy.** -/
lemma straight (hy₀ : y₀ ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hs : 0 < s) (hD : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s) {r : ℝ} (hr : b / 2 ≤ r) (hr2 : 2 * r < a) {δ : 𝕀 → ℂ} (hδ : Continuous δ) (h1 : ∀ t, δ t ∉ lowAll F η χ r)
    (h2 : ∀ t j, j + 1 < p → -δ t ∉ (lowFrame H.X H.ha).part {z ∈ F.D 0 | green_function η (χ z) ≤ b} (j + 1)) (h3 : ∀ t, fc y₀ (δ t) ∉ (lowFrame H.X H.ha).all H.J₀)
    (e0 : δ 0 ∈ (lowFrame H.X H.ha).zone H.J₀ {z | s ≤ green_function y₀ z}) (e1 : δ 1 ∈ (lowFrame H.X H.ha).zone H.J₀ {z | s ≤ green_function y₀ z}) : Htpy (G.all H.J₁) (H.Rh ∘ δ) (H.R ∘ δ) := by
  have hra : r < a := by linarith [H.hb]
  have hJ : ∀ t, δ t ∉ (lowFrame H.X H.ha).all H.J₀ := fun t h => h3 t (H.fwd _ h)
  have c1 : Continuous (H.Rh ∘ δ) := continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := H.Rh) (f := δ) (H.Rh_cont Q (h3 t)) hδ.continuousAt
  have c2 : Continuous (H.R ∘ δ) := continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := H.R) (f := δ) (H.R_cont (hJ t)) hδ.continuousAt
  have cu : Continuous fun q : 𝕀 × 𝕀 => ((q.1 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  -- the points
  have key : ∀ t, H.Rh (δ t) = H.R (δ t) ∨ ∀ x ∈ G.all H.J₁, ‖H.Rh (δ t) - δ t‖ ≤ d ∧ ‖H.R (δ t) - δ t‖ ≤ d ∧ 2 * d ≤ ‖δ t - x‖ := fun t => by
    set z := δ t with hz
    have hE : z ∈ (lowFrame H.X H.ha).E → H.Rh z = H.R z := fun h => by
      refine H.eq_zone Q hy₀ hy hs hD (.inl (.inr ⟨h, fun h' => hJ t ?_⟩))
      exact ((lowFrame H.X H.ha).mem_all_zero H.J₀_D ((lowFrame H.X H.ha).E_sub h)).2 h'
    by_cases g1 : z ∈ (lowFrame H.X H.ha).E
    · exact .inl (hE g1)
    by_cases g2 : ∃ j, j + 1 < p ∧ z ∈ (lowFrame H.X H.ha).D (j + 1)
    · obtain ⟨j, hj, g2⟩ := g2; exact .inl (H.Rh_D hj g2)
    push Not at g2
    have g3 : fc y₀ z ∉ lowAll F η χ b := fun h => by
      obtain ⟨i, hi, k1⟩ := H.lowAll_D H.hba h
      have k2 := (H.lowAll_iff H.hba hi k1).1 h
      have k3 : (fc y₀)^[i] (fc y₀ z) ∈ lowD F η χ a := k1.2
      have k4 : fc y₀ z ∈ (lowFrame H.X H.ha).part {z ∈ F.D 0 | green_function η (χ z) ≤ b} i := ⟨k1, k3.1, k2⟩
      by_cases e : i = p - 1
      · subst e; exact g1 k1
      · have := F.two_le
        rcases ((lowFrame H.X H.ha).preimage_part (by omega)).1 k4 with k5 | k5
        · exact g2 i (by omega) k5.1
        · exact h2 t i (by omega) k5
    refine .inr fun x hx => ⟨?_, ?_, H.apart Q g1 g2 hx⟩
    · rw [H.Rh_root Q g3]; exact (H.root_near Q g3).2.1
    · rw [H.R_Θ hr (h1 t) g2]; exact (H.N.near z).trans Q.hed
  refine ⟨⟨fun q => (1 - ((q.1 : ℝ) : ℂ)) * (H.Rh ∘ δ) q.2 + ((q.1 : ℝ) : ℂ) * (H.R ∘ δ) q.2, ((continuous_const.sub cu).mul (c1.comp continuous_snd)).add (cu.mul (c2.comp continuous_snd))⟩, fun t => ?_, fun t => ?_, fun u => ?_, fun u => ?_, fun u t _ _ h => ?_⟩
  · simp
  · simp
  · show (1 - ((u : ℝ) : ℂ)) * H.Rh (δ 0) + ((u : ℝ) : ℂ) * H.R (δ 0) = H.Rh (δ 0)
    rw [H.eq_zone Q hy₀ hy hs hD e0]; ring
  · show (1 - ((u : ℝ) : ℂ)) * H.Rh (δ 1) + ((u : ℝ) : ℂ) * H.R (δ 1) = H.Rh (δ 1)
    rw [H.eq_zone Q hy₀ hy hs hD e1]; ring
  · have h' : (1 - ((u : ℝ) : ℂ)) * H.Rh (δ t) + ((u : ℝ) : ℂ) * H.R (δ t) ∈ G.all H.J₁ := h
    rcases key t with k1 | k1
    · rw [k1, ← add_mul, sub_add_cancel, one_mul] at h'; exact H.R_maps (hJ t) h'
    · obtain ⟨k2, k3, k4⟩ := k1 _ h'
      have e2 : δ t - ((1 - ((u : ℝ) : ℂ)) * H.Rh (δ t) + ((u : ℝ) : ℂ) * H.R (δ t)) = -(((1 - (u : ℝ) : ℝ) : ℂ) * (H.Rh (δ t) - δ t) + ((u : ℝ) : ℂ) * (H.R (δ t) - δ t)) := by push_cast; ring
      have u0 := u.2.1
      have u1 := u.2.2
      have k5 : ‖δ t - ((1 - ((u : ℝ) : ℂ)) * H.Rh (δ t) + ((u : ℝ) : ℂ) * H.R (δ t))‖ ≤ d := by
        rw [e2, norm_neg]
        calc _ ≤ ‖((1 - (u : ℝ) : ℝ) : ℂ) * (H.Rh (δ t) - δ t)‖ + ‖((u : ℝ) : ℂ) * (H.R (δ t) - δ t)‖ := norm_add_le _ _
          _ = (1 - (u : ℝ)) * ‖H.Rh (δ t) - δ t‖ + (u : ℝ) * ‖H.R (δ t) - δ t‖ := by rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg u0]
          _ ≤ (1 - (u : ℝ)) * d + (u : ℝ) * d := add_le_add (mul_le_mul_of_nonneg_left k2 (by linarith)) (mul_le_mul_of_nonneg_left k3 u0)
          _ = d := by ring
      linarith [Q.hd]

omit Q in
lemma cell₀ : Cell ((lowFrame H.X H.ha).D 0) := by
  have X := lowTube H.X H.ha H.hat
  exact (cell_green H.X.mem H.ha).image X.icont X.imaps X.cont X.maps X.left

/-- **The paths outside** of the levels up to `r`. -/
lemma paths_out (cG : Cell (G.D 0)) (hy₀ : y₀ ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hs : 0 < s) (hD : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s) {r : ℝ} (hr : b / 2 ≤ r) (hr2 : 2 * r < a) {γ : ℝ → ℂ} (hγ : Continuous γ)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ lowAll F η χ r ∧ fc y₀ (γ t) ∉ (lowFrame H.X H.ha).all H.J₀) (e0 : γ 0 ∈ (lowFrame H.X H.ha).zone H.J₀ {z | s ≤ green_function y₀ z}) (e1 : γ 1 ∈ (lowFrame H.X H.ha).zone H.J₀ {z | s ≤ green_function y₀ z}) :
    Htpy (G.all H.J₁) (piece (H.Rh ∘ γ) 0 1) (piece (H.R ∘ γ) 0 1) := by
  have hb := H.hb
  have hba := H.hba
  have hp := F.two_le
  have hra : r < a := by linarith
  have X₀ := lowTube H.X H.ha H.hat
  set C : Set ℂ := {z ∈ F.D 0 | green_function η (χ z) ≤ b} with hC
  have CD : C ⊆ (lowFrame H.X H.ha).D 0 := by rw [H.D0]; exact fun z hz => ⟨hz.1, by linarith [show green_function η (χ z) ≤ b from hz.2]⟩
  have Cc : IsCompact C := H.X.compact_level (by linarith [H.hat])
  have ann : IsPathConnected ((lowFrame H.X H.ha).D 0 \ C) := by
    have e : (lowFrame H.X H.ha).D 0 \ C = χi '' ({w | green_function η w < a} \ {w | green_function η w ≤ b}) := by
      rw [H.D0]
      ext z; constructor
      · exact fun hz => ⟨χ z, ⟨hz.1.2, fun h => hz.2 ⟨hz.1.1, h⟩⟩, H.X.left z hz.1.1⟩
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        have g1 : w ∈ {w | green_function η w < t} := (show green_function η w < a from hw).trans H.hat
        have g2 := H.X.right w g1
        exact ⟨⟨H.X.imaps g1, by rw [g2]; exact hw⟩, fun h => hw' (by have := h.2; rwa [g2] at this)⟩
    rw [e]
    exact (pathConnected_ring H.X.mem hb.le hba).image' (X₀.icont.mono sdiff_subset)
  let X : {j // j + 1 < p} → Set ℂ := fun j => {z | -z ∈ (lowFrame H.X H.ha).D (j.1 + 1)}
  let X₁ : {j // j + 1 < p} → Set ℂ := fun j => {z | -z ∈ (lowFrame H.X H.ha).part C (j.1 + 1)}
  have fin : Finite {j // j + 1 < p} := Finite.of_injective (fun j => (⟨j.1, by omega⟩ : Fin p)) fun a b h => Subtype.ext (Fin.mk.inj_iff.1 h)
  have hZ : ∀ z ∈ (lowFrame H.X H.ha).zone H.J₀ {z | s ≤ green_function y₀ z}, z ∉ ⋃ j, X₁ j := fun z hz h => by
    obtain ⟨j, h⟩ := mem_iUnion.1 h; exact H.zone_neg hD hz j.2 h.1
  obtain ⟨δ, δc, δ0, δ1, δm, δΦ⟩ := exists_push hγ (X := X) (X₁ := X₁) (fun j => ((lowFrame H.X H.ha).isOpen _ j.2).preimage continuous_neg)
    (fun i j hij => disjoint_left.2 fun z hi hj => disjoint_left.1 ((lowFrame H.X H.ha).disj _ i.2 _ j.2 fun e => hij (Subtype.ext (by omega))) hi hj)
    (isClosed_iUnion_of_finite fun j => ((lowFrame H.X H.ha).isClosed_part Cc CD j.2).preimage continuous_neg) (fun j z hz => hz.1)
    (fun j => by
      have h2 := ((lowFrame H.X H.ha).pathConnected_part ann j.2).image (f := fun z => -z) continuous_neg
      have e : (fun z : ℂ => -z) '' ((lowFrame H.X H.ha).D (j.1 + 1) \ (lowFrame H.X H.ha).part C (j.1 + 1)) = X j \ X₁ j := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨by show - -w ∈ (lowFrame H.X H.ha).D (j.1 + 1); rw [neg_neg]; exact hw.1, by show - -w ∉ (lowFrame H.X H.ha).part C (j.1 + 1); rw [neg_neg]; exact hw.2⟩
        · exact fun hz => ⟨-z, ⟨hz.1, hz.2⟩, neg_neg z⟩
      rwa [e] at h2)
    (hZ _ e0) (hZ _ e1)
  have JC : H.J₀ ⊆ C := fun z hz => ⟨hz.1.1, by show green_function η (χ z) ≤ b; rw [(green_function_eq_zero_iff_mem_K η _).2 hz.2]; exact hb.le⟩
  have im : ∀ {z}, z ∈ γ '' Icc (0 : ℝ) 1 → z ∉ lowAll F η χ r ∧ fc y₀ z ∉ (lowFrame H.X H.ha).all H.J₀ := fun {z} ⟨t, ht, e⟩ => e ▸ h1 t ht
  have nJ : ∀ {z}, fc y₀ z ∉ (lowFrame H.X H.ha).all H.J₀ → z ∉ (lowFrame H.X H.ha).all H.J₀ := fun hz h => hz (H.fwd _ h)
  have JX : ∀ j : {j // j + 1 < p}, ∀ z ∈ X j \ X₁ j, fc y₀ z ∉ (lowFrame H.X H.ha).all H.J₀ := fun j z hz h => by
    have h2 : -z ∈ (lowFrame H.X H.ha).D (j.1 + 1) := hz.1
    have h3 := (lowFrame H.X H.ha).map _ j.2 h2
    rw [fc_neg] at h3
    have h4 := (H.J₀_iff (by omega) h3).1 h
    refine hz.2 ⟨h2, JC ⟨(show (fc y₀)^[j.1 + 1] (-z) ∈ lowD F η χ a from h2.2), ?_⟩⟩
    rw [Function.iterate_succ_apply, fc_neg]; exact h4
  have I0 : ∀ t : 𝕀, (0 : ℝ) + t * (1 - 0) ∈ Icc (0 : ℝ) 1 := piece_time zero_le_one
  have cRh : ∀ {z}, fc y₀ z ∉ (lowFrame H.X H.ha).all H.J₀ → ContinuousAt H.Rh z := fun hz => H.Rh_cont Q hz
  -- the images under the lift
  have s1 := δΦ H.Rh (G.all H.J₁) (fun z hz => (cRh (im hz).2).continuousWithinAt) (fun t ht h => (nJ (h1 t ht).2) (by
      have h2 := H.semi (h1 t ht).2
      exact absurd (h2 ▸ (Mark_fwd H.X₁ H.hK₁ _ h)) (H.R_maps (h1 t ht).2))) fun j α β hα hβ mα mβ q0 q1 => by
    have hm : ∀ z ∈ X j, fc y₀ z ∉ (lowFrame H.X H.ha).all H.J₀ → H.Rh z ∈ {w | -w ∈ G.D (j.1 + 1)} := fun z hz hzJ => by
      show -H.Rh z ∈ G.D (j.1 + 1)
      rw [H.Rh_neg j.2 hz, neg_neg]
      exact (H.R_disc j.2 hz (nJ (by rw [fc_neg]; exact hzJ))).2.2.2.1
    exact (G.cell_D cG j.2).neg.htpy (disjoint_left.2 fun w hw => H.J₁_neg j.2 hw)
      (continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := H.Rh) (f := α) (cRh (im (mα t).2).2) hα.continuousAt)
      (continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := H.Rh) (f := β) (cRh (JX j _ (mβ t))) hβ.continuousAt)
      (fun t => hm _ (mα t).1 (im (mα t).2).2) (fun t => hm _ (mβ t).1 (JX j _ (mβ t))) (congrArg H.Rh q0) (congrArg H.Rh q1)
  -- the images under the map
  have s2 := δΦ H.R (G.all H.J₁) (fun z hz => (H.R_cont (nJ (im hz).2)).continuousWithinAt) (fun t ht => H.R_maps (nJ (h1 t ht).2)) fun j α β hα hβ mα mβ q0 q1 => by
    have hX : ∀ z ∈ X j, z ∉ (lowFrame H.X H.ha).all H.J₀ ∧ H.R z = Θ z := fun z hz => by
      have g1 := H.neg_low hr2 j.2 hz
      exact ⟨fun h => g1 (H.J₀_low (by linarith) hra h), H.R_Θ hr g1 fun i hi => (lowFrame H.X H.ha).neg_notMem_D j.2 hi hz⟩
    have h2 : Htpy (X j)ᶜ α β := ((lowFrame H.X H.ha).cell_D H.cell₀ j.2).neg.htpy (disjoint_left.2 fun z hz (h : z ∈ (X j)ᶜ) => h hz) hα hβ (fun t => (mα t).1) (fun t => (mβ t).1) q0 q1
    refine h2.map (not_not_intro (mα 0).1) (not_not_intro (mα 1).1) (G := H.R) (fun z hz => (H.R_cont (hX z (not_not.1 hz)).1).continuousWithinAt) fun z hz => H.R_maps (hX z (not_not.1 hz)).1
  -- the new path
  have δlow : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∉ lowAll F η χ r := fun t ht => by
    rcases (δm t ht).2 with h | ⟨j, hj⟩
    · exact (im h).1
    · exact H.neg_low hr2 j.2 hj
  have δX : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, j + 1 < p → -δ t ∉ (lowFrame H.X H.ha).part C (j + 1) := fun t ht j hj h => (δm t ht).1 (mem_iUnion.2 ⟨⟨j, hj⟩, h⟩)
  have δJ : ∀ t ∈ Icc (0 : ℝ) 1, fc y₀ (δ t) ∉ (lowFrame H.X H.ha).all H.J₀ := fun t ht => by
    rcases (δm t ht).2 with h | ⟨j, hj⟩
    · exact (im h).2
    · exact JX j _ ⟨hj, fun h => (δm t ht).1 (mem_iUnion.2 ⟨j, h⟩)⟩
  have s3 := H.straight Q hy₀ hy hs hD hr hr2 (δ := piece δ 0 1) (by unfold piece; fun_prop) (fun t => δlow _ (I0 t)) (fun t => δX _ (I0 t)) (fun t => δJ _ (I0 t)) (by rw [piece_zero, δ0]; exact e0) (by rw [piece_one, δ1]; exact e1)
  exact (s1.trans s3).trans s2.symm

/-- **The comparison of all paths.** -/
lemma paths (cG : Cell (G.D 0)) (hy₀ : y₀ ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hs : 0 < s) (hD : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s) {γ : 𝕀 → ℂ} (hγ : Continuous γ) (h1 : ∀ t, fc y₀ (γ t) ∉ (lowFrame H.X H.ha).all H.J₀)
    (e0 : γ 0 ∈ (lowFrame H.X H.ha).zone H.J₀ {z | s ≤ green_function y₀ z}) (e1 : γ 1 ∈ (lowFrame H.X H.ha).zone H.J₀ {z | s ≤ green_function y₀ z}) : Htpy (G.all H.J₁) (H.Rh ∘ γ) (H.R ∘ γ) := by
  have hb := H.hb
  have hba := H.hba
  have hp := F.two_le
  set r : ℝ := (a + b) / 4 with hrd
  have hr : b / 2 ≤ r := by rw [hrd]; linarith
  have hr2 : 2 * r < a := by rw [hrd]; linarith
  have hra : r < a := by linarith
  let g : ℝ → ℂ := fun t => γ (projIcc 0 1 zero_le_one t)
  have gc : Continuous g := hγ.comp continuous_projIcc
  have ge : ∀ Φ : ℂ → ℂ, piece (Φ ∘ g) 0 1 = Φ ∘ γ := fun Φ => funext fun t => by
    show Φ (γ (projIcc 0 1 zero_le_one (0 + (t : ℝ) * (1 - 0)))) = Φ (γ t)
    rw [show (0 : ℝ) + t * (1 - 0) = t by ring, projIcc_val]
  have g0 : g 0 = γ 0 := by show γ _ = _; rw [projIcc_left]; rfl
  have g1 : g 1 = γ 1 := by show γ _ = _; rw [projIcc_right]; rfl
  have gJ : ∀ t, fc y₀ (g t) ∉ (lowFrame H.X H.ha).all H.J₀ := fun t => h1 _
  have gJ' : ∀ t, g t ∉ (lowFrame H.X H.ha).all H.J₀ := fun t h => gJ t (H.fwd _ h)
  set Z := (lowFrame H.X H.ha).zone H.J₀ {z | s ≤ green_function y₀ z} with hZ
  -- the cover
  let U : ℕ → Set ℂ := fun j => if j = 0 then (lowFrame H.X H.ha).E else if j < p then (lowFrame H.X H.ha).D j else if j = p then (lowAll F η χ r)ᶜ else ∅
  have U0 : U 0 = (lowFrame H.X H.ha).E := ite_eq_left rfl
  have UD : ∀ j, j + 1 < p → U (j + 1) = (lowFrame H.X H.ha).D (j + 1) := fun j hj => by
    show (if j + 1 = 0 then (lowFrame H.X H.ha).E else if j + 1 < p then (lowFrame H.X H.ha).D (j + 1) else if j + 1 = p then (lowAll F η χ r)ᶜ else ∅) = _
    rw [ite_eq_right (by omega), ite_eq_left hj]
  have Uout : U p = (lowAll F η χ r)ᶜ := by
    show (if p = 0 then (lowFrame H.X H.ha).E else if p < p then (lowFrame H.X H.ha).D p else if p = p then (lowAll F η χ r)ᶜ else ∅) = _
    rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl p), ite_eq_left rfl]
  have cases_U : ∀ j, (j = 0) ∨ (∃ i, j = i + 1 ∧ i + 1 < p) ∨ j = p ∨ U j = ∅ := fun j => by
    rcases j with - | i
    · exact .inl rfl
    · by_cases h : i + 1 < p
      · exact .inr (.inl ⟨i, rfl, h⟩)
      · by_cases h' : i + 1 = p
        · exact .inr (.inr (.inl h'))
        · refine .inr (.inr (.inr ?_))
          show (if i + 1 = 0 then (lowFrame H.X H.ha).E else if i + 1 < p then (lowFrame H.X H.ha).D (i + 1) else if i + 1 = p then (lowAll F η χ r)ᶜ else ∅) = _
          rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right h']
  have ZE : ∀ t, g t ∈ (lowFrame H.X H.ha).E → g t ∈ Z := fun t h => .inl (.inr ⟨h, fun h' => gJ' t (((lowFrame H.X H.ha).mem_all_zero H.J₀_D ((lowFrame H.X H.ha).E_sub h)).2 h')⟩)
  have ZD : ∀ t j, j + 1 < p → g t ∈ (lowFrame H.X H.ha).D (j + 1) → g t ∈ Z := fun t j hj h => .inr (mem_iUnion₂.2 ⟨j, hj, h, fun h' => gJ' t ((lowFrame H.X H.ha).mem_all.2 ⟨j + 1, hj, h'⟩)⟩)
  rw [← ge, ← ge]
  refine pieces gc (U := U) (fun j => ?_) (fun t _ => ?_) (E := Z) (fun i j hij t _ hi hj => ?_) (R := fun a b => Htpy (G.all H.J₁) (piece (H.Rh ∘ g) a b) (piece (H.R ∘ g) a b)) (fun a b c _ hab hbc _ _ hbZ q q' => Htpy.concat hab hbc (fun h => ?_) q q') (fun j a' b' _ hab _ hGa hGb hU => ?_) (by rw [g0]; exact e0) (by rw [g1]; exact e1)
  · rcases cases_U j with rfl | ⟨i, rfl, hi⟩ | rfl | h
    · rw [U0]; exact (lowFrame H.X H.ha).isOpen_E
    · rw [UD i hi]; exact (lowFrame H.X H.ha).isOpen _ hi
    · rw [Uout]; exact (H.isClosed_lowAll (hra.trans H.hat)).isOpen_compl
    · rw [h]; exact isOpen_empty
  · by_cases h : g t ∈ lowAll F η χ r
    · obtain ⟨j, hj, h2⟩ := H.lowAll_D hra h
      have h3 := (H.lowAll_iff hra hj h2).1 h
      rcases j with - | i
      · have h4 : g t ∈ F.D 0 := by rw [H.D0] at h2; exact h2.1
        have h3' : green_function η (χ (g t)) ≤ r := h3
        exact ⟨0, by rw [U0]; exact (mem_lowFrame_E H.X H.ha).2 ⟨H.mem_E h4 (by linarith), by linarith⟩⟩
      · exact ⟨i + 1, by rw [UD i hj]; exact h2⟩
    · exact ⟨p, by rw [Uout]; exact h⟩
  · rcases cases_U i with ei | ⟨i, rfl, hi'⟩ | ei | ei
    · rw [ei, U0] at hi; exact ZE t hi
    · rw [UD i hi'] at hi; exact ZD t i hi' hi
    · rcases cases_U j with ej | ⟨j, rfl, hj'⟩ | ej | ej
      · rw [ej, U0] at hj; exact ZE t hj
      · rw [UD j hj'] at hj; exact ZD t j hj' hj
      · exact absurd (ei.trans ej.symm) hij
      · rw [ej] at hj; exact absurd hj (notMem_empty _)
    · rw [ei] at hi; exact absurd hi (notMem_empty _)
  · have h2 : H.Rh (g b) ∈ G.all H.J₁ := h
    rw [H.eq_zone Q hy₀ hy hs hD hbZ] at h2; exact H.R_maps (gJ' b) h2
  · have tm : ∀ t : 𝕀, a' + t * (b' - a') ∈ Icc a' b' := piece_time hab.le
    have cR : Continuous fun t : 𝕀 => H.R (g (a' + t * (b' - a'))) := continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := H.R) (f := fun t : 𝕀 => g (a' + t * (b' - a'))) (H.R_cont (gJ' _)) (by fun_prop)
    have same : (∀ t ∈ Icc a' b', g t ∈ Z) → Htpy (G.all H.J₁) (piece (H.Rh ∘ g) a' b') (piece (H.R ∘ g) a' b') := fun h => by
      have e : piece (H.Rh ∘ g) a' b' = piece (H.R ∘ g) a' b' := funext fun t => H.eq_zone Q hy₀ hy hs hD (h _ (tm t))
      rw [e]; exact Htpy.refl cR fun t _ _ => H.R_maps (gJ' _)
    rcases cases_U j with rfl | ⟨i, rfl, hi⟩ | rfl | h
    · rw [U0] at hU; exact same fun t ht => ZE t (hU t ht)
    · rw [UD i hi] at hU; exact same fun t ht => ZD t i hi (hU t ht)
    · rw [Uout] at hU
      have e : ∀ Φ : ℂ → ℂ, piece (Φ ∘ g) a' b' = piece (Φ ∘ fun t => g (a' + t * (b' - a'))) 0 1 := fun Φ => funext fun t => by simp [piece]
      rw [e, e]
      exact H.paths_out Q cG hy₀ hy hs hD hr hr2 (γ := fun t => g (a' + t * (b' - a'))) (by fun_prop) (fun t ht => ⟨hU _ (tm ⟨t, ht⟩), gJ _⟩) (by simpa using hGa) (by simpa using hGb)
    · rw [h] at hU; exact absurd (hU a' ⟨le_rfl, hab.le⟩) (notMem_empty _)

omit Q in
/-- The map is onto. -/
lemma R_surj {x : ℂ} (hx : x ∉ G.all H.J₁) : ∃ z ∉ (lowFrame H.X H.ha).all H.J₀, H.R z = x := by
  by_cases h : ∃ j < p, x ∈ G.D j
  · obtain ⟨j, hj, h⟩ := h
    obtain ⟨z, hz, hzK, e⟩ := H.surj (G.iter_map hj h) fun h' => hx ((H.J₁_iff hj h).2 h')
    have h1 : z ∈ (lowFrame H.X H.ha).D 0 := by rw [H.D0]; exact hz
    have h2 := (lowFrame H.X H.ha).g_map j hj h1
    have h3 := (lowFrame H.X H.ha).iter_g j hj z h1
    refine ⟨(lowFrame H.X H.ha).g j z, fun h' => hzK (by have := (H.J₀_iff hj h2).1 h'; rwa [h3] at this), ?_⟩
    rw [H.R_on hj h2, h3, e, G.g_iter j hj x h]
  · push Not at h
    obtain ⟨z, rfl⟩ := H.N.diffeo.homeo.surjective x
    -- `Θ` takes the disc to the disc
    have h1 : ∀ j < p, z ∉ (lowFrame H.X H.ha).D j := fun j hj hz => by
      have hb := H.hb
      have hba := H.hba
      rcases j with - | j
      · rw [H.D0] at hz
        by_cases h2 : b / 2 ≤ green_function η (χ z)
        · exact h 0 hj (H.N.off H.X H.X₁ H.hK₁ hb hba H.hab H.hat hz.1 h2 hz.2).1
        · exact h 0 hj (G.E_sub (H.N.core z hz.1 (by linarith)))
      · have hz' : z ∈ F.part (lowD F η χ a) (j + 1) := hz
        refine h (j + 1) hj ?_
        rw [H.N.discs j hj z hz']
        exact G.g_map _ hj (by rw [H.N.D_zero]; exact hz'.2)
    exact ⟨z, fun h' => by obtain ⟨j, hj, h2, -⟩ := (lowFrame H.X H.ha).mem_all.1 h'; exact h1 j hj h2, subst_off h1⟩

omit Q in
/-- The discs correspond. -/
lemma R_mem {j : ℕ} (hj : j < p) {z : ℂ} (hJ : z ∉ (lowFrame H.X H.ha).all H.J₀) : H.R z ∈ G.D j ↔ z ∈ (lowFrame H.X H.ha).D j := by
  refine ⟨fun h => ?_, fun h => (H.R_disc hj h hJ).2.2.2.1⟩
  by_cases h1 : ∃ i < p, z ∈ (lowFrame H.X H.ha).D i
  · obtain ⟨i, hi, h1⟩ := h1
    have h2 := (H.R_disc hi h1 hJ).2.2.2.1
    have hij : i = j := by by_contra hne; exact disjoint_left.1 (G.disj i hi j hj hne) h2 h
    rwa [hij] at h1
  · push Not at h1
    have h2 : H.R z = Θ z := subst_off h1
    rw [h2] at h; exact H.Θ_off hj h

omit Q in
lemma R_inj {z z' : ℂ} (hz : z ∉ (lowFrame H.X H.ha).all H.J₀) (hz' : z' ∉ (lowFrame H.X H.ha).all H.J₀) (h : H.R z = H.R z') : z = z' := by
  by_cases h1 : ∃ j < p, z ∈ (lowFrame H.X H.ha).D j
  · obtain ⟨j, hj, h1⟩ := h1
    have h2 := (H.R_mem hj hz').1 (by rw [← h]; exact (H.R_mem hj hz).2 h1)
    obtain ⟨g1, g2, -⟩ := H.R_disc hj h1 hz
    obtain ⟨g1', g2', -⟩ := H.R_disc hj h2 hz'
    have h3 : nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[j] z) = nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[j] z') := by
      rw [← G.iter_g j hj _ g2, ← G.iter_g j hj _ g2', ← g1, ← g1', h]
    have k1 : (fc y₀)^[j] z ∈ lowD F η χ a := h1.2
    have k2 : (fc y₀)^[j] z' ∈ lowD F η χ a := h2.2
    have h4 := H.inj k1 (fun h' => hz ((H.J₀_iff hj h1).2 h')) k2 (fun h' => hz' ((H.J₀_iff hj h2).2 h')) h3
    exact (lowFrame H.X H.ha).injOn_iter hj h1 h2 h4
  · push Not at h1
    have h2 : ∀ j < p, z' ∉ (lowFrame H.X H.ha).D j := fun j hj h' => h1 j hj ((H.R_mem hj hz).1 (by rw [h]; exact (H.R_mem hj hz').2 h'))
    have e1 : H.R z = Θ z := subst_off h1
    have e2 : H.R z' = Θ z' := subst_off h2
    rw [e1, e2] at h; exact H.N.diffeo.homeo.injective h

/-- **The marking for a near parameter.** -/
theorem near_mark (cG : Cell (G.D 0)) (hy₀ : y₀ ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hs : 0 < s) (hD : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s) :
    ∃ S : ℂ → ℂ, Mark (lowFrame H.X H.ha) G H.J₀ H.J₁ {z | s ≤ green_function y₀ z} H.R H.Rh S := by
  have hp := F.two_le
  have X₀ := lowTube H.X H.ha H.hat
  classical
  let S : ℂ → ℂ := fun x => if h : ∃ z ∉ (lowFrame H.X H.ha).all H.J₀, H.R z = x then h.choose else 0
  have Ss : ∀ x ∉ G.all H.J₁, S x ∉ (lowFrame H.X H.ha).all H.J₀ ∧ H.R (S x) = x := fun x hx => by
    have h := H.R_surj hx
    have e : S x = h.choose := dite_eq_left h
    rw [e]; exact h.choose_spec
  have ST : ∀ z ∉ (lowFrame H.X H.ha).all H.J₀, S (H.R z) = z := fun z hz => by
    obtain ⟨h1, h2⟩ := Ss _ (H.R_maps hz)
    exact H.R_inj h1 hz h2
  have JE : ∀ z ∈ H.J₀, z ∈ (lowFrame H.X H.ha).E := fun z hz => X₀.mem_E z (H.J₀_D hz) (by show green_function η _ < a; rw [(green_function_eq_zero_iff_mem_K η _).2 (fc_mem_K_iff.2 hz.2)]; exact H.ha)
  have Jc : IsCompact H.J₀ := by
    have hsub : K η ⊆ {w | green_function η w < a} := fun w hw => by show green_function η w < a; rw [(green_function_eq_zero_iff_mem_K η _).2 hw]; exact H.ha
    have e : H.J₀ = χi '' K η := by
      ext z; constructor
      · exact fun h => ⟨χ z, h.2, H.X.left z h.1.1⟩
      · rintro ⟨w, hw, rfl⟩
        have g1 := X₀.imaps (hsub hw)
        rw [H.D0] at g1
        exact ⟨g1, by rw [X₀.right w (hsub hw)]; exact hw⟩
    rw [e]; exact (filled_julia_set_compact η).image_of_continuousOn (X₀.icont.mono hsub)
  have hzc : ∀ z ∈ {z | s ≤ green_function y₀ z}, s ≤ green_function y₀ (-z) := fun z hz => by
    have g1 := green_function_functional_eq y₀ z
    have g2 := green_function_functional_eq y₀ (-z)
    rw [fc_neg] at g2
    have hz' : s ≤ green_function y₀ z := hz
    linarith
  exact ⟨S,
  { J_comp := Jc
    J_sub := JE
    J'_sub := fun z hz => H.X₁.mem_E z hz.1 (H.hK₁ (fc_mem_K_iff.2 hz.2))
    fwd := H.fwd
    fwd' := Mark_fwd H.X₁ H.hK₁
    inv := ⟨fun z hz => (H.R_cont hz).continuousWithinAt, fun z hz => H.R_maps hz, fun z hz => (H.Rh_cont Q hz).continuousWithinAt, fun z hz => H.semi hz, fun z hz => H.Rh_odd hz, fun z hz => H.eq_zone Q hy₀ hy hs hD hz, fun γ hγ h1 e0 e1 => H.paths Q cG hy₀ hy hs hD hγ h1 e0 e1⟩
    far_neg := hzc
    far_disj := fun j hj => disjoint_left.2 fun z hz h => not_le.2 (hD j hj z h.1) hz
    D_maps := fun j hj z hz hJ => (H.R_mem hj hJ).2 hz
    S_cont := continuousOn_inverse ((lowFrame H.X H.ha).isClosed_all Jc H.J₀_D).isOpen_compl (fun z hz => (H.R_cont hz).continuousWithinAt) (fun z hz => H.R_maps hz) (fun x hx => (Ss x hx).1) (fun z hz => ST z hz) fun x hx => (Ss x hx).2
    S_maps := fun x hx => (Ss x hx).1
    ST := ST
    TS := fun x hx => (Ss x hx).2
    S_D := fun j hj x hx hJ => (H.R_mem hj (Ss x hJ).1).1 (by rw [(Ss x hJ).2]; exact hx) }⟩

end NearDisc

end

end MLC.Qc

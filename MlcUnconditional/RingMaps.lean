import MlcUnconditional.BottcherConj
import MlcUnconditional.PathPieces
import MlcUnconditional.JoinTurns

/-!
# Maps of the ring around a filled Julia set, in the logarithmic coordinate

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "Invariant markings". No code of Kurik, no result of Jaswal.

* `pt η v`: the point of the basin of infinity of `z² + η` with the logarithmic coordinate `v`, `Im v > 0`. The Green function is `Im v`, and the polynomial is `v ↦ 2 v`.
* `push F`: the map of the punctured plane that is covered by a periodic map `F`; `ringMap η η' F`: the corresponding map of the basins.
* `half F`: the lift `v ↦ F (2 v) / 2`; `ringMap_half`.
* **`ringMap_htpy`**: the images of a path under two such maps are homotopic, if the coverings agree at the ends.
-/

open Set Filter Topology Complex
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Quadratic MLC.Research

noncomputable section

lemma continuous_ex : Continuous ex := by unfold ex; fun_prop

lemma ex_two_mul (v : ℂ) : ex (2 * v) = ex v ^ 2 := by rw [two_mul, ex_add, sq]

lemma ex_eq_iff {v w : ℂ} : ex v = ex w ↔ ∃ n : ℤ, v = w + n * (2 * π) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨-n, ?_⟩
    refine mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) ?_
    rw [hn]; push_cast; ring
  · rintro ⟨n, rfl⟩; exact ex_add_int w n

/-- The map of the punctured plane that is covered by `F`. -/
def push (F : ℂ → ℂ) (ζ : ℂ) : ℂ := ex (F (I * log ζ))

lemma push_ex {F : ℂ → ℂ} (hF : ∀ v, F (v + 2 * π) = F v + 2 * π) (v : ℂ) : push F (ex v) = ex (F v) := by
  obtain ⟨n, hn⟩ := ex_eq_iff.1 (ex_surj (ex_ne_zero v))
  rw [push, hn, add_int_two_pi hF, ex_add_int]

lemma push_cont {F : ℂ → ℂ} (hF : ∀ v, F (v + 2 * π) = F v + 2 * π) (hc : ContinuousOn F {v | 0 < v.im}) : ContinuousOn (push F) {ζ | 1 < ‖ζ‖} := by
  intro ζ hζ
  have hζ' : 1 < ‖ζ‖ := hζ
  have h0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
  -- a local lift
  set l : ℂ → ℂ := fun ξ => I * log ζ + I * log (ξ / ζ) with hl
  have hlc : ContinuousAt l ζ := by
    have h1 : ζ / ζ ∈ slitPlane := by rw [div_self h0]; exact one_mem_slitPlane
    have h2 : ContinuousAt (fun ξ => log (ξ / ζ)) ζ := ContinuousAt.comp (g := log) (f := fun ξ => ξ / ζ) (continuousAt_clog h1) (by fun_prop)
    exact continuousAt_const.add (continuousAt_const.mul h2)
  have hle : ∀ ξ, ξ ≠ 0 → ex (l ξ) = ξ := fun ξ hξ => by
    rw [hl]; simp only
    rw [ex_add, ex_surj h0, ex_surj (div_ne_zero hξ h0), mul_div_cancel₀ _ h0]
  have hlz : 0 < (l ζ).im := by
    have := norm_ex (l ζ)
    rw [hle ζ h0] at this
    rw [this] at hζ'
    exact Real.one_lt_exp_iff.1 hζ'
  have o : {v : ℂ | 0 < v.im} ∈ 𝓝 (l ζ) := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hlz
  have c1 : ContinuousAt (fun ξ => ex (F (l ξ))) ζ := ContinuousAt.comp (g := ex) (f := fun ξ => F (l ξ)) continuous_ex.continuousAt (ContinuousAt.comp (g := F) (f := l) (hc.continuousAt o) hlc)
  refine (c1.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [isOpen_ne.mem_nhds h0] with ξ hξ
  conv_lhs => rw [← hle ξ hξ]
  exact push_ex hF _

/-- **The point with a given logarithmic coordinate.** -/
def pt (η v : ℂ) : ℂ := psiU η (ex v)

variable {η η' : ℂ}

lemma ex_mem_Omc (hη : η ∈ MandelbrotSet) {v : ℂ} (hv : 0 < v.im) : ex v ∈ Omc η := by
  rw [Omc_eq_of_mem hη]; show 1 < ‖ex v‖
  rw [norm_ex]; exact Real.one_lt_exp_iff.2 hv

lemma phiU_pt (hη : η ∈ MandelbrotSet) {v : ℂ} (hv : 0 < v.im) : phiU (η, pt η v) = ex v := (psiU_mem (ex_mem_Omc hη hv)).2

lemma pt_notMem (hη : η ∈ MandelbrotSet) {v : ℂ} (hv : 0 < v.im) : pt η v ∉ K η := Uc_notMem_K (psiU_mem (ex_mem_Omc hη hv)).1

lemma green_pt (hη : η ∈ MandelbrotSet) {v : ℂ} (hv : 0 < v.im) : green_function η (pt η v) = v.im := by
  have h1 := norm_phiU (q := (η, pt η v)) (psiU_mem (ex_mem_Omc hη hv)).1
  rw [phiU_pt hη hv, norm_ex] at h1
  exact (Real.exp_injective h1).symm

lemma fc_pt (hη : η ∈ MandelbrotSet) {v : ℂ} (hv : 0 < v.im) : fc η (pt η v) = pt η (2 * v) := by
  rw [pt, pt, ex_two_mul, psiU_sq (ex_mem_Omc hη hv)]

lemma continuousOn_pt (hη : η ∈ MandelbrotSet) : ContinuousOn (pt η) {v | 0 < v.im} :=
  (differentiableOn_psiU η).continuousOn.comp continuous_ex.continuousOn fun _ hv => ex_mem_Omc hη hv

lemma exists_pt (hη : η ∈ MandelbrotSet) {z : ℂ} (hz : z ∉ K η) : ∃ v : ℂ, 0 < v.im ∧ pt η v = z := by
  have h1 := phiU_mem hη hη hz
  rw [Omc_eq_of_mem hη] at h1
  have h2 : 1 < ‖phiU (η, z)‖ := h1
  have h0 : phiU (η, z) ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨I * log (phiU (η, z)), ?_, ?_⟩
  · have h3 := norm_ex (I * log (phiU (η, z)))
    rw [ex_surj h0] at h3
    rw [h3] at h2
    exact Real.one_lt_exp_iff.1 h2
  · rw [pt, ex_surj h0]; exact bconj_self hη hz

lemma pt_eq_iff (hη : η ∈ MandelbrotSet) {v w : ℂ} (hv : 0 < v.im) (hw : 0 < w.im) : pt η v = pt η w ↔ ∃ n : ℤ, v = w + n * (2 * π) := by
  rw [← ex_eq_iff]
  exact ⟨fun h => psiU_injOn (ex_mem_Omc hη hv) (ex_mem_Omc hη hw) h, fun h => congrArg (psiU η) h⟩

lemma im_two_mul (v : ℂ) : (2 * v).im = 2 * v.im := by simp

lemma pt_neg (hη : η ∈ MandelbrotSet) {v : ℂ} (hv : 0 < v.im) : pt η (v + π) = -pt η v := by
  have hv' : 0 < (v + π).im := by simpa using hv
  have h1 : fc η (pt η (v + π)) = fc η (pt η v) := by
    rw [fc_pt hη hv', fc_pt hη hv, pt_eq_iff hη (by rw [im_two_mul]; positivity) (by rw [im_two_mul]; positivity)]
    exact ⟨1, by push_cast; ring⟩
  have h2 : (pt η (v + π)) ^ 2 = (pt η v) ^ 2 := by rwa [fc_eq, fc_eq, add_left_inj] at h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exfalso
    obtain ⟨n, hn⟩ := (pt_eq_iff hη hv' hv).1 h
    have h3 : (π : ℂ) = n * (2 * π) := by linear_combination hn
    have h4 : (1 : ℂ) = ((n * 2 : ℤ) : ℂ) := by
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      refine mul_right_cancel₀ hpi ?_
      rw [one_mul]; push_cast; linear_combination h3
    have h5 : (1 : ℤ) = n * 2 := by exact_mod_cast h4
    omega
  · exact h

/-- **The map of the basins that is covered by `F`.** -/
def ringMap (η η' : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ := psiU η' (push F (phiU (η, z)))

/-- A covering map: periodic, continuous, and the upper half plane is kept. -/
structure RingCover (F : ℂ → ℂ) : Prop where
  period : ∀ v, F (v + 2 * π) = F v + 2 * π
  cont : ContinuousOn F {v | 0 < v.im}
  pos : ∀ v : ℂ, 0 < v.im → 0 < (F v).im

lemma ringMap_pt (hη : η ∈ MandelbrotSet) {F : ℂ → ℂ} (hF : RingCover F) {v : ℂ} (hv : 0 < v.im) : ringMap η η' F (pt η v) = pt η' (F v) := by
  rw [ringMap, phiU_pt hη hv, push_ex hF.period]; rfl

lemma continuousOn_ringMap (hη : η ∈ MandelbrotSet) (hη' : η' ∈ MandelbrotSet) {F : ℂ → ℂ} (hF : RingCover F) : ContinuousOn (ringMap η η' F) (K η)ᶜ := by
  have h1 : ContinuousOn (fun z => phiU (η, z)) (K η)ᶜ := fun z hz => (ContinuousAt.comp (g := phiU) (f := fun z => (η, z)) (continuousAt_phiU (q := (η, z)) (show z ∈ Uc η by rw [Uc_eq_compl_K hη]; exact hz)) (by fun_prop)).continuousWithinAt
  have h2 : MapsTo (fun z => phiU (η, z)) (K η)ᶜ {ζ | 1 < ‖ζ‖} := fun z hz => by
    have := phiU_mem hη hη hz; rwa [Omc_eq_of_mem hη] at this
  refine (differentiableOn_psiU η').continuousOn.comp ((push_cont hF.period hF.cont).comp h1 h2) fun z hz => ?_
  obtain ⟨v, hv, rfl⟩ := exists_pt hη hz
  show push F (phiU (η, pt η v)) ∈ _
  rw [phiU_pt hη hv, push_ex hF.period]; exact ex_mem_Omc hη' (hF.pos v hv)

/-- The covering of the lift. -/
def half (F : ℂ → ℂ) (v : ℂ) : ℂ := F (2 * v) / 2

lemma RingCover.half {F : ℂ → ℂ} (hF : RingCover F) : RingCover (half F) where
  period := fun v => by
    have h1 := add_int_two_pi hF.period 2 (2 * v)
    show F (2 * (v + 2 * π)) / 2 = F (2 * v) / 2 + 2 * π
    rw [show 2 * (v + 2 * (π : ℂ)) = 2 * v + ((2 : ℤ) : ℂ) * (2 * π) by push_cast; ring, h1]; push_cast; ring
  cont := by
    have h1 : MapsTo (fun v : ℂ => 2 * v) {v : ℂ | 0 < v.im} {v : ℂ | 0 < v.im} := by
      intro v hv
      have hv' : 0 < v.im := hv
      show 0 < (2 * v).im
      rw [im_two_mul]; positivity
    exact (hF.cont.comp (by fun_prop) h1).div_const _
  pos := fun v hv => by
    have h1 := hF.pos (2 * v) (by rw [im_two_mul]; positivity)
    show 0 < (F (2 * v) / 2).im
    rw [Complex.div_ofNat_im]; positivity

/-- **The lift** of the map that is covered by `F` is covered by `half F`. -/
lemma ringMap_half (hη : η ∈ MandelbrotSet) (hη' : η' ∈ MandelbrotSet) {F : ℂ → ℂ} (hF : RingCover F) {z : ℂ} (hz : z ∉ K η) : fc η' (ringMap η η' (half F) z) = ringMap η η' F (fc η z) := by
  obtain ⟨v, hv, rfl⟩ := exists_pt hη hz
  rw [ringMap_pt hη hF.half hv, fc_pt hη' (hF.half.pos v hv), fc_pt hη hv, ringMap_pt hη hF (by rw [im_two_mul]; positivity)]
  congr 1; unfold half; ring

lemma ringMap_half_neg (hη : η ∈ MandelbrotSet) (hη' : η' ∈ MandelbrotSet) {F : ℂ → ℂ} (hF : RingCover F) {z : ℂ} (hz : z ∉ K η) : ringMap η η' (half F) (-z) = -ringMap η η' (half F) z := by
  obtain ⟨v, hv, rfl⟩ := exists_pt hη hz
  rw [← pt_neg hη hv, ringMap_pt hη hF.half (by simpa using hv), ringMap_pt hη hF.half hv, ← pt_neg hη' (hF.half.pos v hv)]
  congr 1
  show F (2 * (v + π)) / 2 = F (2 * v) / 2 + π
  rw [show 2 * (v + (π : ℂ)) = 2 * v + 2 * π by ring, hF.period]; ring

/-- **The images of a path under two maps are homotopic**, if the coverings agree over the ends. The homotopy stays in the set of the points that are not moved and the disc `{G < c}`. -/
theorem ringMap_htpy (hη : η ∈ MandelbrotSet) (hη' : η' ∈ MandelbrotSet) {F F₁ : ℂ → ℂ} (hF : RingCover F) (hF₁ : RingCover F₁) {c : ℝ} {δ : 𝕀 → ℂ} (hc : ∀ (t : 𝕀) (v : ℂ), 0 < v.im → pt η v = δ t → F v = F₁ v ∨ (F v).im < c ∧ (F₁ v).im < c) (hδ : Continuous δ) (hK : ∀ t, δ t ∉ K η)
    (h0 : ∀ v : ℂ, 0 < v.im → pt η v = δ 0 → F v = F₁ v) (h1 : ∀ v : ℂ, 0 < v.im → pt η v = δ 1 → F v = F₁ v) {O : Set ℂ} (hO : ∀ z ∈ O, z ∈ K η' ∨ c ≤ green_function η' z) (hOF : ∀ t, ringMap η η' F (δ t) ∉ O) :
    Htpy O (ringMap η η' F ∘ δ) (ringMap η η' F₁ ∘ δ) := by
  have hφ : ∀ t, phiU (η, δ t) ≠ 0 ∧ 1 < ‖phiU (η, δ t)‖ := fun t => by
    have h := phiU_mem hη hη (hK t)
    rw [Omc_eq_of_mem hη] at h
    exact ⟨norm_pos_iff.1 (lt_trans one_pos h), h⟩
  have cφ : Continuous fun t => phiU (η, δ t) := continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := phiU) (f := fun t => (η, δ t)) (continuousAt_phiU (q := (η, δ t)) (show δ t ∈ Uc η by rw [Uc_eq_compl_K hη]; exact hK t)) (by fun_prop)
  obtain ⟨L, hL⟩ := MLC.Foundations.Wind.exists_continuous_log ⟨_, cφ⟩ fun t => (hφ t).1
  obtain ⟨v, cv, ev⟩ : ∃ v : 𝕀 → ℂ, Continuous v ∧ ∀ t, ex (v t) = phiU (η, δ t) := by
    refine ⟨fun t => I * L t, by fun_prop, fun t => ?_⟩
    rw [ex, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]; exact hL t
  have pv : ∀ t, 0 < (v t).im := fun t => by
    have h := (hφ t).2
    rw [← ev, norm_ex] at h; exact Real.one_lt_exp_iff.1 h
  have dv : ∀ t, pt η (v t) = δ t := fun t => by rw [pt, ev]; exact bconj_self hη (hK t)
  -- the straight homotopy in the logarithmic coordinate
  have c1 : Continuous fun t => F (v t) := hF.cont.comp_continuous cv pv
  have c2 : Continuous fun t => F₁ (v t) := hF₁.cont.comp_continuous cv pv
  have cu : Continuous fun q : 𝕀 × 𝕀 => ((q.1 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  obtain ⟨W, cW, hW⟩ : ∃ W : 𝕀 × 𝕀 → ℂ, Continuous W ∧ ∀ q, W q = (1 - ((q.1 : ℝ) : ℂ)) * F (v q.2) + ((q.1 : ℝ) : ℂ) * F₁ (v q.2) :=
    ⟨_, ((continuous_const.sub cu).mul (c1.comp continuous_snd)).add (cu.mul (c2.comp continuous_snd)), fun _ => rfl⟩
  have iW : ∀ q, (W q).im = (1 - (q.1 : ℝ)) * (F (v q.2)).im + (q.1 : ℝ) * (F₁ (v q.2)).im := fun q => by
    rw [hW]; simp [Complex.add_im, Complex.mul_im]
  have pW : ∀ q, 0 < (W q).im := fun q => by
    rw [iW]
    have a1 := hF.pos _ (pv q.2)
    have a2 := hF₁.pos _ (pv q.2)
    have a3 := q.1.2.1
    have a4 := q.1.2.2
    rcases a3.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos h a2
      have := mul_nonneg (sub_nonneg.2 a4) a1.le
      linarith
  have sW : ∀ q, F (v q.2) = F₁ (v q.2) → W q = F (v q.2) := fun q h => by rw [hW, ← h]; ring
  have p0 : ∀ q : 𝕀 × 𝕀, pt η' (W q) ∈ O → False := fun q h' => by
    rcases hc q.2 _ (pv q.2) (dv q.2) with e | ⟨e1, e2⟩
    · rw [sW q e, ← ringMap_pt hη hF (pv q.2), dv] at h'; exact hOF q.2 h'
    · rcases hO _ h' with h2 | h2
      · exact pt_notMem hη' (pW q) h2
      · rw [green_pt hη' (pW q), iW] at h2
        have a3 := q.1.2.1
        have a4 := q.1.2.2
        rcases a3.eq_or_lt with h | h
        · rw [← h] at h2; linarith
        · have b1 := mul_lt_mul_of_pos_left e2 h
          have b2 := mul_le_mul_of_nonneg_left e1.le (sub_nonneg.2 a4)
          linarith
  have q0 : ∀ t, pt η' (F (v t)) = ringMap η η' F (δ t) := fun t => by rw [← dv, ringMap_pt hη hF (pv t)]
  have q1 : ∀ t, pt η' (F₁ (v t)) = ringMap η η' F₁ (δ t) := fun t => by rw [← dv, ringMap_pt hη hF₁ (pv t)]
  have w0 : ∀ t, W (0, t) = F (v t) := fun t => by rw [hW]; simp
  have w1 : ∀ t, W (1, t) = F₁ (v t) := fun t => by rw [hW]; simp
  have w2 : ∀ u, W (u, 0) = F (v 0) := fun u => sW (u, 0) (h0 _ (pv 0) (dv 0))
  have w3 : ∀ u, W (u, 1) = F (v 1) := fun u => sW (u, 1) (h1 _ (pv 1) (dv 1))
  have cG : Continuous fun q => pt η' (W q) := (continuousOn_pt hη').comp_continuous cW pW
  exact ⟨⟨_, cG⟩, fun t => (congrArg (pt η') (w0 t)).trans (q0 t), fun t => (congrArg (pt η') (w1 t)).trans (q1 t), fun u => (congrArg (pt η') (w2 u)).trans (q0 0), fun u => (congrArg (pt η') (w3 u)).trans (q0 1), fun u t _ _ h => p0 (u, t) h⟩

end

end MLC.Qc

import MlcUnconditional.JoinCover

/-!
# The change of the straightening for a marking

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "All levels", the step from `R` to `T_{n+1}`. No code of Kurik, no result of Jaswal.

* `Tube.recoord`: the coordinate `Ψ ∘ χ` straightens a smaller disc.
* **`exists_recoord`**: a marking that is `χ'⁻¹ ∘ B ∘ χ` near the small Julia set can be replaced by one that is this conjugacy for the coordinates `Ψ ∘ χ`, `Ψ' ∘ χ'`, in a disc of a size that is proportional to that of the region where the marking is changed, and with one constant.
-/

open Set Filter Topology Complex NoWanderingDomains
open scoped Real

namespace MLC.Qc

open MLC.Quadratic MLC.Research

noncomputable section

variable {y y' : ℂ} {p : ℕ} {F : LevelFrame y p} {F' : LevelFrame y' p} {η η' θ θ' : ℂ} {χ χi χ' χi' Ψ Ψ' Ψi Ψi' : ℂ → ℂ} {k s c t ρ : ℝ}

/-- The new disc. -/
def recU (F : LevelFrame y p) (η θ : ℂ) (χ Ψ : ℂ → ℂ) (c ρ : ℝ) : Set ℂ := {z ∈ F.D 0 | green_function η (χ z) < c ∧ green_function θ (Ψ (χ z)) < 2 * ρ}

/-- The numbers and the maps for a change of the coordinate. -/
structure RecData (F : LevelFrame y p) (η θ : ℂ) (χ χi Ψ Ψi : ℂ → ℂ) (k s c t ρ : ℝ) : Prop where
  X : Tube F η χ χi {w | green_function η w < t}
  C : Coord k s η θ Ψ
  left : ∀ z, Ψi (Ψ z) = z
  right : ∀ z, Ψ (Ψi z) = z
  hc : 0 < c
  hcs : 4 * c ≤ s
  hct : 2 * c < t
  hρ : 0 < ρ
  far : ∀ v : ℂ, c ≤ v.im → 2 * v.im ≤ s → 2 * ρ ≤ green_function θ (Ψ (pt η v))

namespace RecData

variable (H : RecData F η θ χ χi Ψ Ψi k s c t ρ)

include H

lemma Ψ_homeo : IsHomeomorph Ψ := by obtain ⟨β, h, -⟩ := H.C.qc; exact h.1.1

lemma isOpen_U : IsOpen (recU F η θ χ Ψ c ρ) := by
  have h1 : ContinuousOn (fun z => (green_function η (χ z), green_function θ (Ψ (χ z)))) (F.D 0) :=
    ((continuous_green_function η).comp_continuousOn H.X.cont).prodMk ((continuous_green_function θ).comp_continuousOn (H.Ψ_homeo.continuous.comp_continuousOn H.X.cont))
  exact h1.isOpen_inter_preimage (F.isOpen 0 F.pos) (isOpen_Iio.prod isOpen_Iio)

lemma U_sub : recU F η θ χ Ψ c ρ ⊆ F.D 0 := fun _ h => h.1

lemma lev {z : ℂ} (hz : green_function η z < s) : green_function θ (Ψ (fc η z)) = 2 * green_function θ (Ψ z) := by
  rw [H.C.conj z hz, green_function_functional_eq]

lemma val_mem : (fc y)^[p - 1] y ∈ recU F η θ χ Ψ c ρ := by
  refine ⟨F.iter_map (by have := F.pos; omega) F.val_mem, ?_, ?_⟩
  · rw [H.X.val, green_self H.X.mem]; exact H.hc
  · rw [H.X.val, H.C.val, green_self H.C.mem']; linarith [H.hρ]

/-- A point at a level of at most `s / 2` that `Ψ` takes below `2 ρ` is below `c`. -/
lemma lt_c {w : ℂ} (h1 : 2 * green_function η w ≤ s) (h2 : green_function θ (Ψ w) < 2 * ρ) : green_function η w < c := by
  by_contra hno
  have h3 : w ∉ K η := fun h => by
    rw [(green_function_eq_zero_iff_mem_K η w).2 h] at hno; exact hno H.hc
  obtain ⟨v, hv, rfl⟩ := exists_pt H.X.mem h3
  rw [green_pt H.X.mem hv] at h1 hno
  linarith [H.far v (not_lt.1 hno) h1]

lemma sub_E {z : ℂ} (hz : z ∈ F.E) (h : (fc y)^[p] z ∈ recU F η θ χ Ψ c ρ) : 2 * green_function η (χ z) < c ∧ green_function θ (Ψ (χ z)) < ρ := by
  obtain ⟨-, h1, h2⟩ := h
  rw [H.X.conj z hz] at h1 h2
  rw [green_function_functional_eq] at h1
  have h3 := green_function_nonneg η (χ z)
  rw [H.lev (by linarith [H.hcs, H.hc])] at h2
  exact ⟨h1, by linarith⟩

lemma E_mem {z : ℂ} (hz : z ∈ F.E) (h : (fc y)^[p] z ∈ recU F η θ χ Ψ c ρ) : z ∈ recU F η θ χ Ψ c ρ := by
  obtain ⟨h1, h2⟩ := H.sub_E hz h
  exact ⟨F.E_sub hz, by linarith [green_function_nonneg η (χ z)], by linarith [H.hρ]⟩

/-- The frame of the new disc. -/
def frame : LevelFrame y p := F.restrict (recU F η θ χ Ψ c ρ) H.isOpen_U H.U_sub H.val_mem fun _ => H.E_mem

/-- The level set of `θ` is in the image of the level set of `η`. -/
lemma exists_preimage {w : ℂ} (hw : green_function θ w < 2 * ρ) : ∃ u, Ψ u = w ∧ green_function η u < c := by
  have hh := H.Ψ_homeo
  have hG := continuous_green_function η
  have o1 : IsOpen (Ψ '' {u | green_function η u < c}) := hh.isOpenMap _ (isOpen_lt hG continuous_const)
  have o2 : IsOpen (Ψ '' {u | c < green_function η u}) := hh.isOpenMap _ (isOpen_lt continuous_const hG)
  have hsub : {w | green_function θ w < 2 * ρ} ⊆ Ψ '' {u | green_function η u < c} ∪ Ψ '' {u | c < green_function η u} := fun w hw => by
    obtain ⟨u, rfl⟩ := hh.surjective w
    rcases lt_trichotomy (green_function η u) c with h | h | h
    · exact .inl ⟨u, h, rfl⟩
    · exact absurd (H.lt_c (by rw [h]; linarith [H.hcs, H.hc]) hw) (by rw [h]; exact lt_irrefl c)
    · exact .inr ⟨u, h, rfl⟩
  have h0 : green_function θ 0 < 2 * ρ := by rw [(green_function_eq_zero_iff_mem_K θ 0).2 (zero_mem_K H.C.mem')]; linarith [H.hρ]
  have hconn : IsPreconnected {w | green_function θ w < 2 * ρ} := isPreconnected_sublevel_green h0
  have hval : (({w | green_function θ w < 2 * ρ} : Set ℂ) ∩ Ψ '' {u | green_function η u < c}).Nonempty :=
    ⟨θ, by show green_function θ θ < 2 * ρ; rw [green_self H.C.mem']; linarith [H.hρ], η, by show green_function η η < c; rw [green_self H.C.mem]; exact H.hc, H.C.val⟩
  have hdis : Disjoint (Ψ '' {u | green_function η u < c}) (Ψ '' {u | c < green_function η u}) := by
    rw [disjoint_image_iff hh.injective]; exact disjoint_left.2 fun u (h : green_function η u < c) (h' : c < green_function η u) => lt_asymm h h'
  obtain ⟨u, hu, e⟩ := hconn.subset_left_of_subset_union o1 o2 hdis hsub hval hw
  exact ⟨u, e, hu⟩

lemma inv_lt {w : ℂ} (hw : green_function θ w < 2 * ρ) : green_function η (Ψi w) < c := by
  obtain ⟨u, e, hu⟩ := H.exists_preimage hw
  rwa [← e, H.left]

/-- **The new straightening.** -/
theorem tube : Tube H.frame θ (Ψ ∘ χ) (χi ∘ Ψi) {w | green_function θ w < 2 * ρ} := by
  have hD : ∀ z, z ∈ H.frame.D 0 ↔ z ∈ recU F η θ χ Ψ c ρ := fun z => by
    show z ∈ F.part (recU F η θ χ Ψ c ρ) 0 ↔ _
    rw [F.part_zero H.U_sub]
  have hE : ∀ z, z ∈ H.frame.E ↔ z ∈ F.E ∧ (fc y)^[p] z ∈ recU F η θ χ Ψ c ρ := fun z => F.restrict_E H.isOpen_U H.U_sub H.val_mem fun _ => H.E_mem
  have hV : ∀ w, green_function θ w < 2 * ρ → Ψi w ∈ {w | green_function η w < t} := fun w hw => by
    show green_function η (Ψi w) < t
    linarith [H.inv_lt hw, H.hct, H.hc]
  have hic : Continuous Ψi := by
    have e : Ψi = ⇑(H.Ψ_homeo.homeomorph Ψ).symm := funext fun w => H.Ψ_homeo.injective (by rw [H.right]; exact ((H.Ψ_homeo.homeomorph Ψ).apply_symm_apply w).symm)
    rw [e]; exact (H.Ψ_homeo.homeomorph Ψ).symm.continuous
  exact
  { mem := H.C.mem'
    cont := H.Ψ_homeo.continuous.comp_continuousOn (H.X.cont.mono fun z hz => ((hD z).1 hz).1)
    maps := fun z hz => ((hD z).1 hz).2.2
    icont := H.X.icont.comp hic.continuousOn hV
    imaps := fun w hw => (hD _).2 ⟨H.X.imaps (hV w hw), by
      show green_function η (χ (χi (Ψi w))) < c ∧ green_function θ (Ψ (χ (χi (Ψi w)))) < 2 * ρ
      rw [H.X.right _ (hV w hw), H.right]; exact ⟨H.inv_lt hw, hw⟩⟩
    left := fun z hz => by
      show χi (Ψi (Ψ (χ z))) = z
      rw [H.left, H.X.left z ((hD z).1 hz).1]
    right := fun w hw => by
      show Ψ (χ (χi (Ψi w))) = w
      rw [H.X.right _ (hV w hw), H.right]
    conj := fun z hz => by
      obtain ⟨h1, h2⟩ := (hE z).1 hz
      have h3 := (H.sub_E h1 h2).1
      show Ψ (χ ((fc y)^[p] z)) = fc θ (Ψ (χ z))
      rw [H.X.conj z h1, H.C.conj _ (by linarith [H.hcs, H.hc, green_function_nonneg η (χ z)])]
    mem_E := fun z hz h => by
      obtain ⟨h1, h2, h3⟩ := (hD z).1 hz
      have h4 : green_function θ (fc θ (Ψ (χ z))) < 2 * ρ := h
      rw [← H.C.conj _ (by linarith [H.hcs, H.hc])] at h4
      have h5 : green_function η (fc η (χ z)) = 2 * green_function η (χ z) := green_function_functional_eq _ _
      have h6 : z ∈ F.E := H.X.mem_E z h1 (by show green_function η _ < t; rw [h5]; linarith [H.hct])
      refine (hE z).2 ⟨h6, F.return_E h6, ?_, ?_⟩
      · rw [H.X.conj z h6]; exact H.lt_c (by rw [h5]; linarith [H.hcs]) h4
      · rw [H.X.conj z h6]; exact h4 }

end RecData

/-- **The change of the straightening for a marking.** -/
theorem exists_recoord {k s c₀ : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hc₀ : 0 < c₀) (hcs₀ : 4 * c₀ ≤ s) : ∃ ρ₀ κ : ℝ, 0 < ρ₀ ∧ 0 ≤ κ ∧ κ < 1 ∧ ∀ (n : ℕ) {c ρ t : ℝ} (_ : c = c₀ / 2 ^ n) (_ : ρ = ρ₀ / 2 ^ n) (_ : 2 * c < t) {y y' : ℂ} {p : ℕ} {F : LevelFrame y p} {F' : LevelFrame y' p} {η η' θ θ' : ℂ} {χ χi χ' χi' Ψ Ψ' Ψi Ψi' : ℂ → ℂ}
    (X : Tube F η χ χi {w | green_function η w < t}) (X' : Tube F' η' χ' χi' {w | green_function η' w < t}) {J J' Far : Set ℂ} {T Th S : ℂ → ℂ} (_ : Mark F F' J J' Far T Th S) (_ : J = {z ∈ F.D 0 | χ z ∈ K η}) (_ : J' = {z ∈ F'.D 0 | χ' z ∈ K η'})
    (_ : ∀ z ∈ F.D 0, z ∉ J → T z = χi' (bconj η η' (χ z))) (C : Coord k s η θ Ψ) (C' : Coord k s η' θ' Ψ') (l : ∀ z, Ψi (Ψ z) = z) (r : ∀ z, Ψ (Ψi z) = z) (l' : ∀ z, Ψi' (Ψ' z) = z) (r' : ∀ z, Ψ' (Ψi' z) = z),
    ∃ (H : RecData F η θ χ χi Ψ Ψi k s c t ρ) (H' : RecData F' η' θ' χ' χi' Ψ' Ψi' k s c t ρ) (Tn Thn Sn σ : ℂ → ℂ), Mark H.frame H'.frame J J' Far Tn Thn Sn ∧
      (∀ z ∈ H.frame.D 0, z ∉ J → Tn z = (χi' ∘ Ψi') (bconj θ θ' ((Ψ ∘ χ) z))) ∧ (∀ z ∈ F.D 0, z ∉ J → Tn z = χi' (σ (χ z))) ∧ (∀ w ∉ K η, QcAt κ σ w) ∧ (∀ w, green_function η w < t → w ∉ K η → green_function η' (σ w) < t ∧ σ w ∉ K η') ∧
      (∀ j < p, ∀ z ∈ F.D j, z ∉ F.all J → (fc y')^[j] (Tn z) = Tn ((fc y)^[j] z) ∧ Tn z ∈ F'.D j) ∧ ∀ z, (∀ j < p, z ∈ F.D j → c < green_function η (χ ((fc y)^[j] z))) → Tn z = T z := by
  obtain ⟨ρ₀, Q, hρ₀, hJC⟩ := exists_join_maps hk0 hk1 hc₀ hcs₀
  set Q' : ℝ := max Q 1 with hQ'
  have q1 : 1 ≤ Q' := le_max_right _ _
  set κ₀ : ℝ := (Q' - 1) / (Q' + 1) with hκ₀
  have a0 : 0 ≤ κ₀ := div_nonneg (by linarith) (by linarith)
  have a1 : κ₀ < 1 := by rw [hκ₀, div_lt_one (by linarith)]; linarith
  have b1 : compBound 0 κ₀ < 1 := compBound_lt le_rfl one_pos a0 a1
  have b0 : 0 ≤ compBound 0 κ₀ := Real.sqrt_nonneg _
  refine ⟨ρ₀, compBound (compBound 0 κ₀) 0, hρ₀, Real.sqrt_nonneg _, compBound_lt b0 b1 le_rfl one_pos, ?_⟩
  intro n c ρ t ec eρ hct y y' p F F' η η' θ θ' χ χi χ' χi' Ψ Ψ' Ψi Ψi' X X' J J' Far T Th S M hJ hJ' hT C C' l r l' r'
  have hc : 0 < c := by rw [ec]; positivity
  have hρ : 0 < ρ := by rw [eρ]; positivity
  have hcs : 4 * c ≤ s := by have h1 : c₀ / 2 ^ n ≤ c₀ := div_le_self hc₀.le (one_le_pow₀ one_le_two); rw [ec]; linarith
  obtain ⟨F₁, F₂, Φ, C₁, C₂, JM⟩ := hJC n η η' θ θ' Ψ Ψ' C C'
  rw [← ec, ← eρ] at JM
  have G₁ : ∀ v : ℂ, 0 < v.im → 2 * v.im ≤ s → green_function θ (Ψ (pt η v)) = (F₁ v).im := fun v h1 h2 => by rw [← C₁.pt_eq v h1 h2, green_pt C.mem' (C₁.plane.pos h1)]
  have G₂ : ∀ v : ℂ, 0 < v.im → 2 * v.im ≤ s → green_function θ' (Ψ' (pt η' v)) = (F₂ v).im := fun v h1 h2 => by rw [← C₂.pt_eq v h1 h2, green_pt C'.mem' (C₂.plane.pos h1)]
  have H : RecData F η θ χ χi Ψ Ψi k s c t ρ := ⟨X, C, l, r, hc, hcs, hct, hρ, fun v h1 h2 => by rw [G₁ v (hc.trans_le h1) h2]; exact (JM.far v h1).1⟩
  have H' : RecData F' η' θ' χ' χi' Ψ' Ψi' k s c t ρ := ⟨X', C', l', r', hc, hcs, hct, hρ, fun v h1 h2 => by rw [G₂ v (hc.trans_le h1) h2]; exact (JM.far v h1).2⟩
  have P := JM.plane
  have Φc := JM.high
  obtain ⟨m, qm, -, em⟩ := JM.qc
  obtain ⟨Φi, Pi, i1, i2⟩ := P.exists_inv
  have near : ∀ v : ℂ, 0 < v.im → v.im < c → ((green_function θ' (Ψ' (pt η' (Φ v))) < 2 * ρ ↔ green_function θ (Ψ (pt η v)) < 2 * ρ) ∧
      (green_function θ (Ψ (pt η v)) < 2 * ρ → Ψ' (pt η' (Φ v)) = bconj θ θ' (Ψ (pt η v)) ∧ (Φ v).im < c ∧ (2 * v.im < c → green_function θ (Ψ (pt η (2 * v))) < 2 * ρ → Φ (2 * v) = 2 * Φ v))) := fun v hv hvc => by
    have pΦ := P.pos hv
    have cΦ := (P.lt_iff Φc v).2 hvc
    rw [G₁ v hv (by linarith), G₂ (Φ v) pΦ (by linarith)]
    refine ⟨JM.iff v hv hvc, fun h1 => ⟨?_, cΦ, fun h2 h3 => ?_⟩⟩
    · rw [← C₂.pt_eq _ pΦ (by linarith), JM.near v hv hvc h1, ← C₁.pt_eq v hv (by linarith), bconj_pt C.mem' (C₁.plane.pos hv)]
    · have hv2 : 0 < (2 * v).im := by rw [im_two_mul]; positivity
      have hv2c : (2 * v).im < c := by rw [im_two_mul]; exact h2
      rw [G₁ _ hv2 (by linarith)] at h3
      refine C₂.plane.homeo.injective ?_
      rw [JM.near _ hv2 hv2c h3, C₁.two v hv.le (by linarith), C₂.two _ pΦ.le (by linarith), JM.near v hv hvc h1]
  have hη := X.mem
  have hη' := X'.mem
  have ht : 0 < t := by linarith
  have hid : RingCover id := ⟨fun _ => rfl, continuousOn_id, fun _ h => h⟩
  have gK : ∀ {η w : ℂ}, w ∈ K η → green_function η w = 0 := fun {η w} h => (green_function_eq_zero_iff_mem_K η w).2 h
  have JD : J ⊆ F.D 0 := M.J_sub.trans F.E_sub
  have JD' : J' ⊆ F'.D 0 := M.J'_sub.trans F'.E_sub
  have cell : Cell (F.D 0) := (cell_green hη ht).image X.icont X.imaps X.cont X.maps X.left
  have cell' : Cell (F'.D 0) := (cell_green hη' ht).image X'.icont X'.imaps X'.cont X'.maps X'.left
  have inV : ∀ {η : ℂ}, η ∈ MandelbrotSet → ∀ {v : ℂ}, 0 < v.im → (pt η v ∈ {w | green_function η w < t} ↔ v.im < t) := fun {η} hη {v} hv => by
    show green_function η (pt η v) < t ↔ _
    rw [green_pt hη hv]
  have Φlt : ∀ v : ℂ, v.im < t → (Φ v).im < t := fun v hv => by
    by_cases h : c ≤ v.im
    · rw [Φc v h]; exact hv
    · linarith [(P.lt_iff Φc v).2 (not_le.1 h)]
  have Φic : ∀ v : ℂ, c ≤ v.im → Φi v = v := fun v hv => by conv_lhs => rw [← Φc v hv, i1]
  have Φilt : ∀ v : ℂ, v.im < t → (Φi v).im < t := fun v hv => by
    by_cases h : c ≤ v.im
    · rw [Φic v h]; exact hv
    · linarith [(Pi.lt_iff Φic v).2 (not_le.1 h)]
  have θK : ∀ {η θ : ℂ} {Ψ : ℂ → ℂ}, Coord k s η θ Ψ → ∀ w ∈ K η, green_function θ (Ψ w) = 0 := fun {η θ Ψ} C w hw => gK ((C.K_iff w).1 hw)
  obtain ⟨Tn, Thn, Sn, N, n1, n2, n3⟩ := X.ring_mark_restrict X' M cell cell' hJ hJ' hid P.ringCover Pi.ringCover (fun v _ => i1 v) (fun v _ => i2 v) hc (c' := t) (fun w hw => by show green_function η w < t; linarith) (fun w hw => hw)
    (fun v hv h => (inV hη' hv).2 ((inV hη hv).1 h)) (fun v hv h => (inV hη' (P.pos hv)).2 (Φlt v ((inV hη hv).1 h))) (fun v hv h => (inV hη (Pi.pos hv)).2 (Φilt v ((inV hη' hv).1 h)))
    (fun z hz hzJ => by rw [hT z hz hzJ, ringMap_id hη fun h => hzJ (by rw [hJ]; exact ⟨hz, h⟩)]) (fun _ _ _ _ => rfl) (fun v hv => Φc v hv.le) (fun v _ hv => Φlt v (by linarith))
    H.isOpen_U H.U_sub H.val_mem (fun _ => H.E_mem) H'.isOpen_U H'.U_sub H'.val_mem (fun _ => H'.E_mem)
    (fun z hz => by
      have h1 := hz
      rw [hJ] at h1
      exact ⟨JD hz, by rw [gK h1.2]; exact hc, by rw [θK C _ h1.2]; positivity⟩)
    (fun z hz => by
      have h1 := hz
      rw [hJ'] at h1
      exact ⟨JD' hz, by rw [gK h1.2]; exact hc, by rw [θK C' _ h1.2]; positivity⟩)
    (fun z hz h => by linarith [(H.sub_E hz h).1, green_function_nonneg η (χ z)])
    (fun v hv hvV hE h => by
      obtain ⟨h1, h2⟩ := H.sub_E hE h
      rw [X.right _ hvV] at h1 h2
      rw [green_pt hη hv] at h1
      have h3 := h.2.2
      rw [X.conj _ hE, X.right _ hvV, fc_pt hη hv] at h3
      exact ((near v hv (by linarith)).2 (by linarith)).2.2 h1 h3)
    (fun v hv hvV => by
      have hv' := P.pos hv
      have hvV' : pt η' (Φ v) ∈ {w | green_function η' w < t} := (inV hη' hv').2 (Φlt v ((inV hη hv).1 hvV))
      have e1 : χi' (pt η' (Φ v)) ∈ recU F' η' θ' χ' Ψ' c ρ ↔ (Φ v).im < c ∧ green_function θ' (Ψ' (pt η' (Φ v))) < 2 * ρ := by
        show (_ ∧ _) ↔ _
        rw [X'.right _ hvV', green_pt hη' hv']; exact and_iff_right (X'.imaps hvV')
      have e2 : χi (pt η v) ∈ recU F η θ χ Ψ c ρ ↔ v.im < c ∧ green_function θ (Ψ (pt η v)) < 2 * ρ := by
        show (_ ∧ _) ↔ _
        rw [X.right _ hvV, green_pt hη hv]; exact and_iff_right (X.imaps hvV)
      rw [e1, e2, P.lt_iff Φc v]
      exact and_congr_right fun h => (near v hv h).1)
    (pathConnected_ring hη hc.le (by linarith))
  refine ⟨H, H', Tn, Thn, Sn, ringMap η η' Φ, N, fun z hz hzJ => ?_, n1, fun w hw => ?_, fun w hw hwK => ?_, n2, n3⟩
  · have hz' : z ∈ recU F η θ χ Ψ c ρ := by
      have h1 : z ∈ F.part (recU F η θ χ Ψ c ρ) 0 := hz
      rwa [F.part_zero H.U_sub] at h1
    obtain ⟨h1, h2, h3⟩ := hz'
    obtain ⟨v, hv, e⟩ := exists_pt hη fun h => hzJ (by rw [hJ]; exact ⟨h1, h⟩)
    rw [n1 z h1 hzJ]
    show χi' (ringMap η η' Φ (χ z)) = χi' (Ψi' (bconj θ θ' (Ψ (χ z))))
    rw [← e] at h2 h3 ⊢
    rw [green_pt hη hv] at h2
    rw [ringMap_pt hη P.ringCover hv, ← ((near v hv h2).2 h3).1, l']
  · have hφ : 1 < ‖phiU (η, w)‖ := by have := phiU_mem hη hη hw; rwa [Omc_eq_of_mem hη] at this
    have q2 := QcAt.comp le_rfl one_pos a0 a1 (T := fun z => phiU (η, z)) (S := m) ((qcAt_of_geometric qm _).mono (by
      have h1 := qm.1
      have h2 : Q ≤ Q' := le_max_left _ _
      rw [hκ₀, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)) (qcAt_phiU hη hw)
    have hm : ∀ ζ : ℂ, 1 < ‖ζ‖ → push Φ ζ = m ζ ∧ 1 < ‖m ζ‖ := fun ζ hζ => by
      obtain ⟨v, rfl⟩ : ∃ v, ex v = ζ := ⟨_, ex_surj (norm_pos_iff.1 (one_pos.trans hζ))⟩
      rw [norm_ex, Real.one_lt_exp_iff] at hζ
      rw [push_ex P.period, em]
      exact ⟨rfl, by rw [← em, norm_ex, Real.one_lt_exp_iff]; exact P.pos hζ⟩
    refine (QcAt.comp b0 b1 le_rfl one_pos (S := psiU η') (T := m ∘ fun z => phiU (η, z)) (qcAt_psiU hη' (hm _ hφ).2) q2).congr ?_
    filter_upwards [(isOpen_compl_K η).mem_nhds hw] with u hu
    have hφu : 1 < ‖phiU (η, u)‖ := by have := phiU_mem hη hη hu; rwa [Omc_eq_of_mem hη] at this
    show psiU η' (push Φ (phiU (η, u))) = psiU η' (m (phiU (η, u)))
    rw [(hm _ hφu).1]
  · obtain ⟨v, hv, rfl⟩ := exists_pt hη hwK
    rw [ringMap_pt hη P.ringCover hv, green_pt hη' (P.pos hv)]
    rw [green_pt hη hv] at hw
    exact ⟨Φlt v hw, pt_notMem hη' (P.pos hv)⟩

end

end MLC.Qc

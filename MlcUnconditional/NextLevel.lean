import MlcUnconditional.CapLifts

/-!
# From one level to the next

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "All levels", the part on the maps. No code of Kurik, no result of Jaswal.

* `Tube.comp`: a frame for the period `m` of the straightened polynomial gives a frame for the period `p m`.
* **`Mark.next`**: a marking for the period `p` that is the conjugacy `χ'⁻¹ ∘ B ∘ χ` in the disc `D 0`, and a marking for the period `m` of the straightened polynomials, give a marking for the period `p m`.
-/

open Set Filter Topology Complex
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

variable {y y' η η' : ℂ} {p m : ℕ} {F : LevelFrame y p} {F' : LevelFrame y' p} {χ χi χ' χi' : ℂ → ℂ} {V V' : Set ℂ}

lemma LevelFrame.D_disj_of_ne (F : LevelFrame y p) {i j : ℕ} (hi : i < p) (hj : j < p) (h : i ≠ j) {z : ℂ} (hz : z ∈ F.D i) : z ∉ F.D j := disjoint_left.1 (F.disj i hi j hj h) hz

/-- The next number in the division by `p`. -/
lemma div_mod_succ {p : ℕ} (hp : 0 < p) (j : ℕ) : (j % p + 1 < p ∧ (j + 1) % p = j % p + 1 ∧ (j + 1) / p = j / p) ∨ (j % p + 1 = p ∧ (j + 1) % p = 0 ∧ (j + 1) / p = j / p + 1) := by
  have hb := Nat.mod_lt j hp
  have hj := Nat.div_add_mod j p
  by_cases h : j % p + 1 < p
  · refine .inl ⟨h, ?_, ?_⟩
    · conv_lhs => rw [← hj, add_assoc, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    · conv_lhs => rw [← hj, add_assoc, add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h, zero_add]
  · have h' : j % p + 1 = p := by omega
    have e : j + 1 = p * (j / p + 1) := by rw [mul_add, mul_one]; omega
    exact .inr ⟨h', by rw [e, Nat.mul_mod_right], by conv_lhs => rw [e, Nat.mul_div_cancel_left _ hp]⟩

namespace Tube

variable (X : Tube F η χ χi V) (G : LevelFrame η m) (hG : ∀ a < m, G.D a ⊆ V)

include X hG

/-- The iterates of the return map in the straightened coordinate. -/
lemma iterate {a : ℕ} (ha : a < m) {w : ℂ} (hw : w ∈ F.D 0) (h : χ w ∈ G.D a) : (fc y)^[p * a] w ∈ F.D 0 ∧ χ ((fc y)^[p * a] w) = (fc η)^[a] (χ w) := by
  induction a generalizing w with
  | zero => exact ⟨hw, rfl⟩
  | succ a ih =>
    have h1 := G.map a ha h
    have hE := X.mem_E w hw (hG a (by omega) h1)
    have h2 := ih (by omega) (F.return_E hE) (by rw [X.conj w hE]; exact h1)
    rw [← Function.iterate_add_apply, X.conj w hE, ← Function.iterate_succ_apply] at h2
    rwa [show p * a + p = p * (a + 1) by ring] at h2

/-- The disc of the next level. -/
def nextD (_ : Tube F η χ χi V) (G : LevelFrame η m) (j : ℕ) : Set ℂ := {z ∈ F.D (j % p) | χ ((fc y)^[j % p] z) ∈ G.D (j / p)}

lemma iterate_next {j : ℕ} (hj : j < p * m) {z : ℂ} (hz : z ∈ X.nextD G j) : (fc y)^[j] z ∈ F.D 0 ∧ χ ((fc y)^[j] z) = (fc η)^[j / p] (χ ((fc y)^[j % p] z)) := by
  have h1 := X.iterate G hG (Nat.div_lt_of_lt_mul hj) (F.iter_map (Nat.mod_lt _ F.pos) hz.1) hz.2
  rwa [← Function.iterate_add_apply, Nat.div_add_mod] at h1

lemma nextD_zero {z : ℂ} : z ∈ X.nextD G 0 ↔ z ∈ F.D 0 ∧ χ z ∈ G.D 0 := by
  show z ∈ F.D (0 % p) ∧ χ ((fc y)^[0 % p] z) ∈ G.D (0 / p) ↔ _
  rw [Nat.zero_mod, Nat.zero_div]; rfl

/-- **The frame of the next level.** The disc number `p a + b` is the part of the disc `b` that corresponds to the disc `a` of the straightened polynomial. -/
def comp : LevelFrame y (p * m) where
  D := X.nextD G
  g := fun j z => F.g (j % p) (χi (G.g (j / p) (χ z)))
  two_le := by have := F.two_le; have := G.two_le; nlinarith
  isOpen := fun j hj => by
    have hb : j % p < p := Nat.mod_lt _ F.pos
    have ha : j / p < m := Nat.div_lt_of_lt_mul hj
    exact (X.cont.comp (continuous_iter_fc y (j % p)).continuousOn fun z hz => F.iter_map hb hz).isOpen_inter_preimage (F.isOpen _ hb) (G.isOpen _ ha)
  disj := fun i hi j hj hij => disjoint_left.2 fun z h1 h2 => by
    have e1 : i % p = j % p := by
      by_contra h; exact disjoint_left.1 (F.disj _ (Nat.mod_lt _ F.pos) _ (Nat.mod_lt _ F.pos) h) h1.1 h2.1
    have e2 : i / p = j / p := by
      by_contra h
      have h3 := h2.2
      rw [← e1] at h3
      exact disjoint_left.1 (G.disj _ (Nat.div_lt_of_lt_mul hi) _ (Nat.div_lt_of_lt_mul hj) h) h1.2 h3
    exact hij (by rw [← Nat.div_add_mod i p, ← Nat.div_add_mod j p, e1, e2])
  map := fun j hj z hz => by
    have ha := Nat.div_lt_of_lt_mul hj
    rcases div_mod_succ F.pos j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨h4, h5⟩ := hz
      rw [h2] at h4 h5
      rw [h3] at h5
      exact ⟨F.map _ h1 h4, by rw [← Function.iterate_succ_apply]; exact h5⟩
    · obtain ⟨h4, h5⟩ := hz
      rw [h2] at h4 h5
      rw [h3] at h5 ha
      have h6 := G.map _ ha h5
      have hE := X.mem_E z h4 (hG _ (by omega) h6)
      have e : j % p = p - 1 := by omega
      refine ⟨by rw [e]; exact hE, ?_⟩
      rw [e, F.return_eq, X.conj z hE]; exact h6
  g_map := fun j hj z hz => by
    obtain ⟨h1, h2⟩ := (X.nextD_zero G hG).1 hz
    have hb : j % p < p := Nat.mod_lt _ F.pos
    have h3 := G.g_map _ (Nat.div_lt_of_lt_mul hj) h2
    have h4 := hG _ (Nat.div_lt_of_lt_mul hj) h3
    exact ⟨F.g_map _ hb (X.imaps h4), by rw [F.iter_g _ hb _ (X.imaps h4), X.right _ h4]; exact h3⟩
  g_cont := fun j hj => by
    have ha := Nat.div_lt_of_lt_mul hj
    refine (F.g_cont _ (Nat.mod_lt _ F.pos)).comp (X.icont.comp ((G.g_cont _ ha).comp (X.cont.mono fun z hz => ((X.nextD_zero G hG).1 hz).1) fun z hz => ((X.nextD_zero G hG).1 hz).2) fun z hz => hG _ ha (G.g_map _ ha ((X.nextD_zero G hG).1 hz).2)) fun z hz => X.imaps (hG _ ha (G.g_map _ ha ((X.nextD_zero G hG).1 hz).2))
  iter_g := fun j hj z hz => by
    obtain ⟨h1, h2⟩ := (X.nextD_zero G hG).1 hz
    have ha := Nat.div_lt_of_lt_mul hj
    have hb : j % p < p := Nat.mod_lt _ F.pos
    have h3 := G.g_map _ ha h2
    have h4 := hG _ ha h3
    have h5 : F.g (j % p) (χi (G.g (j / p) (χ z))) ∈ X.nextD G j := ⟨F.g_map _ hb (X.imaps h4), by rw [F.iter_g _ hb _ (X.imaps h4), X.right _ h4]; exact h3⟩
    obtain ⟨h6, h7⟩ := X.iterate_next G hG hj h5
    rw [F.iter_g _ hb _ (X.imaps h4), X.right _ h4, G.iter_g _ ha _ h2] at h7
    rw [← X.left _ h6, h7, X.left z h1]
  g_iter := fun j hj z hz => by
    have ha := Nat.div_lt_of_lt_mul hj
    have hb : j % p < p := Nat.mod_lt _ F.pos
    rw [(X.iterate_next G hG hj hz).2, G.g_iter _ ha _ hz.2, X.left _ (F.iter_map hb hz.1), F.g_iter _ hb z hz.1]
  val_mem := by
    have hp := F.pos
    have hm := G.pos
    have e : p * m - 1 = p * (m - 1) + (p - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [mul_add, mul_one, Nat.add_sub_cancel]; omega
    have e1 : (p * m - 1) % p = p - 1 := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have e2 : (p * m - 1) / p = m - 1 := by rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
    show y ∈ F.D ((p * m - 1) % p) ∧ χ ((fc y)^[(p * m - 1) % p] y) ∈ G.D ((p * m - 1) / p)
    rw [e1, e2, X.val]; exact ⟨F.val_mem, G.val_mem⟩
  sub := fun z hz => by
    have hp := F.pos
    have hm := G.pos
    have e : p * m - 1 = p * (m - 1) + (p - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [mul_add, mul_one, Nat.add_sub_cancel]; omega
    have e1 : (p * m - 1) % p = p - 1 := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have e2 : (p * m - 1) / p = m - 1 := by rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
    obtain ⟨h1, h2⟩ : fc y z ∈ F.D ((p * m - 1) % p) ∧ χ ((fc y)^[(p * m - 1) % p] (fc y z)) ∈ G.D ((p * m - 1) / p) := hz
    rw [e1] at h1
    rw [e1, e2, F.return_eq, X.conj z h1] at h2
    exact (X.nextD_zero G hG).2 ⟨F.sub z h1, G.sub _ h2⟩

lemma mem_comp_E {z : ℂ} : z ∈ (X.comp G hG).E ↔ z ∈ F.E ∧ χ z ∈ G.E := by
  have hp := F.pos
  have hm := G.pos
  have e : p * m - 1 = p * (m - 1) + (p - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [mul_add, mul_one, Nat.add_sub_cancel]; omega
  have e1 : (p * m - 1) % p = p - 1 := by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have e2 : (p * m - 1) / p = m - 1 := by rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
  show fc y z ∈ F.D ((p * m - 1) % p) ∧ χ ((fc y)^[(p * m - 1) % p] (fc y z)) ∈ G.D ((p * m - 1) / p) ↔ _
  rw [e1, e2, F.return_eq]
  exact and_congr_right fun h => by rw [X.conj z h]; rfl

end Tube

/-- **A retraction** of the plane to `{G ≤ s}`. -/
lemma exists_retraction (hη : η ∈ MandelbrotSet) {s : ℝ} (hs : 0 < s) : ∃ ρ : ℂ → ℂ, Continuous ρ ∧ (∀ z, green_function η z ≤ s → ρ z = z) ∧ ∀ z, s < green_function η z → green_function η (ρ z) = s := by
  let Φ : ℂ → ℂ := fun v => (v.re : ℂ) + (min v.im s : ℝ) * I
  have him : ∀ v, (Φ v).im = min v.im s := fun v => by simp [Φ]
  have hΦ : RingCover Φ := by
    refine ⟨fun v => ?_, by fun_prop, fun v hv => by rw [him]; exact lt_min hv hs⟩
    have h1 : (v + 2 * π).re = v.re + 2 * π := by
      rw [show v + 2 * (π : ℂ) = v + ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.add_re, Complex.ofReal_re]
    have h2 : (v + 2 * π).im = v.im := by
      rw [show v + 2 * (π : ℂ) = v + ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.add_im, Complex.ofReal_im, add_zero]
    show ((v + 2 * π).re : ℂ) + (min (v + 2 * π).im s : ℝ) * I = _
    rw [h1, h2]; push_cast; ring
  have hK : ∀ z, 0 < green_function η z → z ∉ K η := fun z hz h => by rw [(green_function_eq_zero_iff_mem_K η z).2 h] at hz; exact lt_irrefl _ hz
  have hpt : ∀ v : ℂ, 0 < v.im → ringMap η η Φ (pt η v) = pt η (Φ v) := fun v hv => ringMap_pt hη hΦ hv
  have hG := continuous_green_function η
  classical
  refine ⟨fun z => if green_function η z ≤ s then z else ringMap η η Φ z, ?_, fun z hz => ite_eq_left hz, fun z hz => ?_⟩
  · have c1 : ContinuousOn (fun z => if green_function η z ≤ s then z else ringMap η η Φ z) {z | green_function η z ≤ s} := continuousOn_id.congr fun z hz => ite_eq_left hz
    have c2 : ContinuousOn (fun z => if green_function η z ≤ s then z else ringMap η η Φ z) {z | s ≤ green_function η z} := by
      have hsub : {z | s ≤ green_function η z} ⊆ (K η)ᶜ := fun z (hz : s ≤ green_function η z) => hK z (hs.trans_le hz)
      refine ((continuousOn_ringMap hη hη hΦ).mono hsub).congr fun z hz => ?_
      have hz' : s ≤ green_function η z := hz
      by_cases h : green_function η z ≤ s
      · obtain ⟨v, hv, rfl⟩ := exists_pt hη (hK z (hs.trans_le hz'))
        rw [green_pt hη hv] at h hz'
        simp only [green_pt hη hv, h, ite_eq_left]
        rw [hpt v hv]; congr 1
        refine Complex.ext (by simp [Φ]) (by rw [him, min_eq_left h])
      · exact ite_eq_right h
    have c3 := c1.union_of_isClosed c2 (isClosed_le hG continuous_const) (isClosed_le continuous_const hG)
    have e : {z | green_function η z ≤ s} ∪ {z | s ≤ green_function η z} = univ := eq_univ_of_forall fun z => (le_total (green_function η z) s : _)
    rw [e] at c3; exact continuousOn_univ.1 c3
  · show green_function η (if green_function η z ≤ s then z else ringMap η η Φ z) = s
    rw [ite_eq_right (not_le.2 hz)]
    obtain ⟨v, hv, rfl⟩ := exists_pt hη (hK z (hs.trans hz))
    rw [green_pt hη hv] at hz
    rw [hpt v hv, green_pt hη (hΦ.pos v hv), him, min_eq_right hz.le]

namespace Mark

variable {G : LevelFrame η m} {G' : LevelFrame η' m} {J₁ J₁' : Set ℂ} {σ σh σi : ℂ → ℂ} {c : ℝ}

/-- A marking that is the conjugacy of the basins on `{c ≤ G}` keeps the levels above `c`. -/
lemma level (hη : η ∈ MandelbrotSet) (hη' : η' ∈ MandelbrotSet) (hc : 0 < c) (N : Mark G G' J₁ J₁' {z | c ≤ green_function η z} σ σh σi) (hN : ∀ z, c ≤ green_function η z → σ z = bconj η η' z) {t : ℝ} (ht : c ≤ t) {w : ℂ} (hw : w ∉ G.all J₁) :
    green_function η' (σ w) < t ↔ green_function η w < t := by
  have hK : ∀ {η z}, c ≤ green_function η z → z ∉ K η := fun {η z} hz h => by rw [(green_function_eq_zero_iff_mem_K η z).2 h] at hz; linarith
  have key : ∀ z, c ≤ green_function η z → green_function η' (σ z) = green_function η z := fun z hz => by rw [hN z hz, green_bconj hη hη' (hK hz)]
  constructor
  · intro h
    by_contra hno
    rw [key w (ht.trans (not_lt.1 hno))] at h; exact hno h
  · intro h
    by_contra hno
    have h1 : c ≤ green_function η' (σ w) := ht.trans (not_lt.1 hno)
    have h2 := green_bconj hη' hη (hK h1)
    have h3 : c ≤ green_function η (bconj η' η (σ w)) := by rw [h2]; exact h1
    have h4 : σ (bconj η' η (σ w)) = σ w := by rw [hN _ h3, bconj_bconj hη' hη (hK h1), bconj_self hη' (hK h1)]
    have h5 : bconj η' η (σ w) ∉ G.all J₁ := fun e => by
      obtain ⟨j, hj, e⟩ := G.mem_all.1 e; exact disjoint_left.1 (N.far_disj j hj) h3 e.1
    have h6 : bconj η' η (σ w) = w := by rw [← N.ST _ h5, h4, N.ST w hw]
    rw [h6] at h2
    linarith [not_lt.1 hno]

/-- The lift is the conjugacy of the basins on `{c ≤ 2 G}`. -/
lemma lift_far (hη : η ∈ MandelbrotSet) (hη' : η' ∈ MandelbrotSet) (hc : 0 < c) (N : Mark G G' J₁ J₁' {z | c ≤ green_function η z} σ σh σi) (hN : ∀ z, c ≤ green_function η z → σ z = bconj η η' z) {w : ℂ} (hw : c ≤ green_function η (fc η w)) : σh w = bconj η η' w := by
  have hc2 : 0 < c / 2 := by positivity
  have hK : ∀ z ∈ {z | c / 2 ≤ green_function η z}, z ∉ K η := fun z (hz : c / 2 ≤ green_function η z) h => by rw [(green_function_eq_zero_iff_mem_K η z).2 h] at hz; linarith
  have hf : ∀ z ∈ {z | c / 2 ≤ green_function η z}, c ≤ green_function η (fc η z) := fun z (hz : c / 2 ≤ green_function η z) => by rw [green_function_functional_eq]; linarith
  have hnB : ∀ z, c ≤ green_function η z → z ∉ G.all J₁ := fun z hz e => by
    obtain ⟨j, hj, e⟩ := G.mem_all.1 e; exact disjoint_left.1 (N.far_disj j hj) hz e.1
  have hsq : ∀ z ∈ {z | c / 2 ≤ green_function η z}, σh z ^ 2 = bconj η η' z ^ 2 := fun z hz => by
    have h1 := N.inv.semi z (hnB _ (hf z hz))
    rw [hN _ (hf z hz), bconj_fc hη hη' (hK z hz), fc_eq, fc_eq, add_left_inj] at h1
    exact h1
  have h0 : ∀ z ∈ {z | c / 2 ≤ green_function η z}, bconj η η' z ≠ 0 := fun z hz h => bconj_notMem hη hη' (hK z hz) (h ▸ zero_mem_K hη')
  have hw' : w ∈ {z | c / 2 ≤ green_function η z} := by
    show c / 2 ≤ green_function η w
    rw [green_function_functional_eq] at hw; linarith
  rcases (MLC.Waves.isPreconnected_superlevel hη hc2).eq_or_eq_neg_of_sq_eq (N.inv.hcont.mono fun z hz => hnB _ (hf z hz)) ((differentiableOn_bconj hη hη').continuousOn.mono fun z hz => hK z hz) hsq (fun {z} hz => h0 z hz) with e | e
  · exact e hw'
  · exfalso
    have hi : ((c : ℂ) * I).im = c := by simp
    have h1 : green_function η (pt η (c * I)) = c := by rw [green_pt hη (by rw [hi]; exact hc), hi]
    have h2 : pt η (c * I) ∈ {z | c / 2 ≤ green_function η z} := by show c / 2 ≤ green_function η _; rw [h1]; linarith
    have h3 := e h2
    rw [N.inv.eq _ (.inl (.inl (show c ≤ green_function η _ from h1.ge))), hN _ h1.ge, Pi.neg_apply] at h3
    exact h0 _ h2 (self_eq_neg.1 h3)

/-- **The marking of the next level.** -/
theorem next {t : ℝ} (hc : 0 < c) (hct : 2 * c < t) (X : Tube F η χ χi {w | green_function η w < t}) (X' : Tube F' η' χ' χi' {w | green_function η' w < t}) {J J' Far : Set ℂ} (hJ : J = {z ∈ F.D 0 | χ z ∈ K η}) (hJ' : J' = {z ∈ F'.D 0 | χ' z ∈ K η'})
    {T Th S : ℂ → ℂ} (M : Mark F F' J J' Far T Th S) (hT : ∀ z ∈ F.D 0, z ∉ J → T z = χi' (bconj η η' (χ z)))
    (N : Mark G G' J₁ J₁' {z | c ≤ green_function η z} σ σh σi) (hN : ∀ z, c ≤ green_function η z → σ z = bconj η η' z) (hG : ∀ a < m, G.D a ⊆ {w | green_function η w < t}) (hG' : ∀ a < m, G'.D a ⊆ {w | green_function η' w < t})
    (hK' : G'.all J₁' ⊆ K η') (hback : ∀ w ∈ G.E, (fc η)^[m] w ∈ J₁ → w ∈ J₁) :
    ∃ Th' S' : ℂ → ℂ, Mark (X.comp G hG) (X'.comp G' hG') {z ∈ F.D 0 | χ z ∈ J₁} {z ∈ F'.D 0 | χ' z ∈ J₁'} Far (F.subst F' T fun z => χi' (σ (χ z))) Th' S' := by
  have hη := X.mem
  have hη' := X'.mem
  have hp := F.pos
  have hm := G.two_le
  have ht : 0 < t := by linarith
  have gK : ∀ {η w : ℂ}, w ∈ K η → green_function η w = 0 := fun {η w} h => (green_function_eq_zero_iff_mem_K η w).2 h
  have JD : J ⊆ F.D 0 := M.J_sub.trans F.E_sub
  have cell : Cell (F.D 0) := (cell_green hη ht).image X.icont X.imaps X.cont X.maps X.left
  have cell' : Cell (F'.D 0) := (cell_green hη' ht).image X'.icont X'.imaps X'.cont X'.maps X'.left
  have DG : ∀ a < m, ∀ w ∈ G.D a, green_function η w < c := fun a ha w hw => not_le.1 fun h => disjoint_left.1 (N.far_disj a ha) h hw
  have J1D := N.J_sub.trans G.E_sub
  have J1D' := N.J'_sub.trans G'.E_sub
  have hB : ∀ w ∈ G.all J₁, green_function η w < c := fun w hw => by obtain ⟨a, ha, h⟩ := G.mem_all.1 hw; exact DG a ha w h.1
  have hBc : IsClosed (G.all J₁) := G.isClosed_all N.J_comp J1D
  have nJ : ∀ z ∈ F.E, z ∉ J → fc y z ∉ F.all J := fun z hz hzJ e => by
    rw [F.mem_all_iff JD (by omega) (show fc y z ∈ F.D (p - 1) from hz), F.return_eq, hJ] at e
    have h1 := e.2
    rw [X.conj z hz, fc_mem_K_iff] at h1
    exact hzJ (by rw [hJ]; exact ⟨F.E_sub hz, h1⟩)
  have lev : ∀ {s : ℝ}, c ≤ s → ∀ {w}, w ∉ G.all J₁ → (green_function η' (σ w) < s ↔ green_function η w < s) := fun {s} hs {w} hw => N.level hη hη' hc hN hs hw
  have hσV : ∀ w, green_function η w < t → w ∉ G.all J₁ → green_function η' (σ w) < t := fun w hw hwB => (lev (by linarith) hwB).2 hw
  have hσh : ∀ w, green_function η (fc η w) < t → fc η w ∉ G.all J₁ → green_function η' (σh w) < t / 2 := fun w hw hwB => by
    have h1 := hσV _ hw hwB
    rw [← N.inv.semi w hwB, green_function_functional_eq] at h1; linarith
  have H := X.subst X' M cell cell' (σ₀ := bconj η η') (σ := σ) (σh := σh) (B := G.all J₁) (B' := G'.all J₁') (c := c) (fun w hw => by show green_function η w < t; linarith) hc.le
    (fun z hz => by rw [hJ] at hz; rw [gK hz.2]; exact hc.le) (pathConnected_ring hη hc.le (by linarith)) hBc (fun w hw => (hB w hw).le)
    (fun w hw => by
      have h1 : w ∈ {w | green_function η' w < t} := by show green_function η' w < t; rw [gK (hK' hw)]; exact ht
      exact ⟨h1, .inl (by rw [hJ']; exact ⟨X'.imaps h1, by rw [X'.right w h1]; exact hK' hw⟩)⟩)
    (fun z hz hzJ _ => by
      show fc y' (T z) ∈ F'.D (p - 1)
      rw [← M.E_eq hz hzJ, M.inv.semi z (nJ z hz hzJ)]
      exact M.D_maps _ (by omega) _ hz (nJ z hz hzJ))
    hT (N.inv.cont.mono fun w hw => hw.2) (fun w hw => ⟨hσV w hw.1 hw.2, N.inv.maps hw.2⟩) (fun w _ hw => hN w hw.le) (N.inv.hcont.mono fun w hw => hw.2.2)
    (fun w _ hw => (hσh w hw.1 hw.2).trans (by linarith)) (fun w _ hw => N.inv.semi w hw.2) (fun w _ _ hw => N.lift_far hη hη' hc hN hw.le) fun w _ hw => N.inv.odd w hw.2
  set ψ : ℂ → ℂ := fun z => χi' (σ (χ z)) with hψ
  set A : Set ℂ := {z ∈ F.D 0 | χ z ∈ G.all J₁} with hA
  set A' : Set ℂ := {z ∈ F'.D 0 | χ' z ∈ G'.all J₁'} with hA'
  have AD : A ⊆ F.D 0 := fun _ h => h.1
  have AD' : A' ⊆ F'.D 0 := fun _ h => h.1
  -- the sets of the next level
  have all_eq : ∀ {y η : ℂ} {F : LevelFrame y p} {G : LevelFrame η m} {χ χi : ℂ → ℂ} (X : Tube F η χ χi {w | green_function η w < t}) (hG : ∀ a < m, G.D a ⊆ {w | green_function η w < t}) {J₁ : Set ℂ} (_ : J₁ ⊆ G.D 0), (X.comp G hG).all {z ∈ F.D 0 | χ z ∈ J₁} = F.all {z ∈ F.D 0 | χ z ∈ G.all J₁} := fun {y η F G χ χi} X hG {J₁} hJ1 => by
    ext z
    rw [LevelFrame.mem_all, LevelFrame.mem_all]
    constructor
    · rintro ⟨j, hj, hz, h⟩
      have ha := Nat.div_lt_of_lt_mul hj
      have hb : j % p < p := Nat.mod_lt _ F.pos
      have h2 : z ∈ F.D (j % p) ∧ χ ((fc y)^[j % p] z) ∈ G.D (j / p) := hz
      refine ⟨j % p, hb, h2.1, F.iter_map hb h2.1, G.mem_all.2 ⟨j / p, ha, h2.2, ?_⟩⟩
      rw [← (X.iterate_next G hG hj hz).2]; exact h.2
    · rintro ⟨b, hb, hz, h1, h2⟩
      obtain ⟨a, ha, h3, h4⟩ := G.mem_all.1 h2
      have hj : p * a + b < p * m := by
        calc p * a + b < p * a + p := by omega
          _ = p * (a + 1) := by ring
          _ ≤ p * m := Nat.mul_le_mul_left _ ha
      have e1 : (p * a + b) % p = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have e2 : (p * a + b) / p = a := by rw [Nat.mul_add_div F.pos, Nat.div_eq_of_lt hb, add_zero]
      have h5 : z ∈ X.nextD G (p * a + b) := by
        show z ∈ F.D ((p * a + b) % p) ∧ χ ((fc y)^[(p * a + b) % p] z) ∈ G.D ((p * a + b) / p)
        rw [e1, e2]; exact ⟨hz, h3⟩
      have h6 := X.iterate_next G hG hj h5
      rw [e1, e2] at h6
      exact ⟨p * a + b, hj, h5, h6.1, by rw [h6.2]; exact h4⟩
  have e1 := all_eq X hG J1D
  have e2 := all_eq X' hG' J1D'
  -- the sets are forward invariant
  have fwd_eq : ∀ {y η : ℂ} {F : LevelFrame y p} {G : LevelFrame η m} {χ χi : ℂ → ℂ} (_ : Tube F η χ χi {w | green_function η w < t}) {J₁ : Set ℂ} (_ : ∀ a < m, G.D a ⊆ {w | green_function η w < t}) (_ : ∀ z ∈ G.all J₁, fc η z ∈ G.all J₁), ∀ z ∈ F.all {z ∈ F.D 0 | χ z ∈ G.all J₁}, fc y z ∈ F.all {z ∈ F.D 0 | χ z ∈ G.all J₁} := fun {y η F G χ χi} X {J₁} hG hf z hz => by
    obtain ⟨b, hb, h1, h2, h3⟩ := F.mem_all.1 hz
    rcases b with - | b
    · have h4 := hf _ h3
      have h5 : z ∈ F.E := X.mem_E z h1 (by obtain ⟨a, ha, h⟩ := G.mem_all.1 h4; exact hG a ha h.1)
      refine F.mem_all.2 ⟨p - 1, by omega, h5, ?_⟩
      rw [F.return_eq]; exact ⟨F.return_E h5, by rw [X.conj z h5]; exact h4⟩
    · refine F.mem_all.2 ⟨b, by omega, F.map b hb h1, ?_⟩
      rw [← Function.iterate_succ_apply]; exact ⟨h2, h3⟩
  have fA := fwd_eq X hG N.fwd
  have fA' := fwd_eq X' hG' N.fwd'
  have AJ' : F'.all A' ⊆ F'.all J' := Subst.all_mono' fun z hz => by rw [hJ']; exact ⟨hz.1, hK' hz.2⟩
  -- the zone of the next level in `D 0`
  let W : Set ℂ := (G.E \ J₁) ∪ ⋃ a ∈ {a | a + 1 < m}, (G.D (a + 1) \ G.part J₁ (a + 1))
  have WZ : ∀ w ∈ W, w ∈ G.zone J₁ {z | c ≤ green_function η z} := fun w hw => by
    rcases hw with h | h
    · exact .inl (.inr h)
    · exact .inr h
  have WB : ∀ w ∈ W, fc η w ∉ G.all J₁ := fun w hw => by
    rcases hw with h | h
    · intro e
      rw [G.mem_all_iff J1D (by omega) (show fc η w ∈ G.D (m - 1) from h.1), G.return_eq] at e
      exact h.2 (hback w h.1 e)
    · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 h
      exact N.fc_notMem ha h.1 fun e => h.2 ⟨h.1, (G.mem_all_iff J1D ha h.1).1 e⟩
  have Wc : ∀ w ∈ W, green_function η w < c := fun w hw => by
    rcases hw with h | h
    · exact DG 0 G.pos w (G.E_sub h.1)
    · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 h; exact DG _ ha w h.1
  have Z0E : ∀ z ∈ {z ∈ F.D 0 | χ z ∈ W}, z ∈ F.E := fun z hz => H.C_sub ⟨hz.1, (Wc _ hz.2).le⟩
  have fA_E : ∀ z ∈ F.E, (fc y z ∉ F.all A ↔ fc η (χ z) ∉ G.all J₁) := fun z hz => by
    rw [F.mem_all_iff AD (by omega) (show fc y z ∈ F.D (p - 1) from hz), F.return_eq, not_iff_not, ← X.conj z hz]
    exact ⟨fun h => h.2, fun h => ⟨F.return_E hz, h⟩⟩
  obtain ⟨ρ, ρc, ρ1, ρ2⟩ := exists_retraction hη' (s := t / 2) (by positivity)
  have key := H.inv_new (Z₀ := {z ∈ F.D 0 | χ z ∈ W}) AJ' fA fA' (fun z hz => ⟨hz.1, (Wc _ hz.2).le⟩) (fun z hz => congrArg χi' (N.inv.eq _ (WZ _ hz.2))) (fun z hz => (fA_E z (Z0E z hz)).2 (WB _ hz.2)) fun δ hδ hδE d0 d1 => by
    have cε : Continuous fun s => χ (δ s) := X.cont.comp_continuous hδ fun s => F.E_sub (hδE s).1
    have hε : ∀ s, fc η (χ (δ s)) ∉ G.all J₁ := fun s => (fA_E _ (hδE s).1).1 (hδE s).2
    have hεt : ∀ s, green_function η (fc η (χ (δ s))) < t := fun s => by rw [← X.conj _ (hδE s).1]; exact X.maps (F.return_E (hδE s).1)
    have hεB : ∀ s, χ (δ s) ∉ G.all J₁ := fun s e => hε s (N.fwd _ e)
    have ends : ∀ s, δ s ∈ F.E \ {z ∈ F.D 0 | green_function η (χ z) ≤ c} ∪ {z ∈ F.D 0 | χ z ∈ W} → χ (δ s) ∈ G.zone J₁ {z | c ≤ green_function η z} := fun s hs => by
      rcases hs with h | h
      · exact .inl (.inl (le_of_lt (not_le.1 fun e => h.2 ⟨F.E_sub h.1, e⟩)))
      · exact WZ _ h.2
    have h1 := N.inv.paths (fun s => χ (δ s)) cε hε (ends 0 d0) (ends 1 d1)
    have b1 : ∀ s, green_function η' (σh (χ (δ s))) < t / 2 := fun s => hσh _ (hεt s) (hε s)
    have b2 : ∀ s, green_function η' (σ (χ (δ s))) < t / 2 := fun s => (lev (by linarith) (hεB s)).2 (by have := hεt s; rw [green_function_functional_eq] at this; linarith)
    have hBs : ∀ w ∈ G'.all J₁', green_function η' w = 0 := fun w hw => gK (hK' hw)
    have n0 : ∀ s, σh (χ (δ s)) ∉ G'.all J₁' := fun s e => by
      have h2 := N.fwd' _ e
      rw [N.inv.semi _ (hε s)] at h2; exact N.inv.maps (hε s) h2
    have h2 := h1.map (n0 0) (n0 1) (G := χi' ∘ ρ) (P' := F'.all A') (X'.icont.comp ρc.continuousOn fun w _ => by
        show green_function η' (ρ w) < t
        by_cases h : green_function η' w ≤ t / 2
        · rw [ρ1 w h]; linarith
        · rw [ρ2 w (not_le.1 h)]; linarith) fun w hw h => by
      have h3 : ρ w ∈ {w | green_function η' w < t} := by
        show green_function η' (ρ w) < t
        by_cases h : green_function η' w ≤ t / 2
        · rw [ρ1 w h]; linarith
        · rw [ρ2 w (not_le.1 h)]; linarith
      have h4 := ((F'.mem_all_zero AD' (X'.imaps h3)).1 h).2
      rw [X'.right _ h3] at h4
      by_cases h5 : green_function η' w ≤ t / 2
      · rw [ρ1 w h5] at h4; exact hw h4
      · have h6 := ρ2 w (not_le.1 h5)
        rw [hBs _ h4] at h6; linarith
    have g1 : (χi' ∘ ρ) ∘ (σh ∘ fun s => χ (δ s)) = (fun z => χi' (σh (χ z))) ∘ δ := funext fun s => congrArg χi' (ρ1 _ (b1 s).le)
    have g2 : (χi' ∘ ρ) ∘ (σ ∘ fun s => χ (δ s)) = ψ ∘ δ := funext fun s => congrArg χi' (ρ1 _ (b2 s).le)
    rw [g1, g2] at h2; exact h2
  -- the inverse
  set ψi : ℂ → ℂ := fun z => χi (σi (χ' z)) with hψi
  have m1 : ∀ z ∈ F.D 0 \ A, χ z ∉ G.all J₁ := fun z hz h => hz.2 ⟨hz.1, h⟩
  have m1' : ∀ z ∈ F'.D 0 \ A', χ' z ∉ G'.all J₁' := fun z hz h => hz.2 ⟨hz.1, h⟩
  have m2 : ∀ z ∈ F.D 0 \ A, χ' (ψ z) = σ (χ z) := fun z hz => X'.right _ (hσV _ (X.maps hz.1) (m1 z hz))
  have m3 : ∀ z ∈ F'.D 0 \ A', green_function η (σi (χ' z)) < t := fun z hz => by
    rw [← lev (by linarith) (N.S_maps (m1' z hz)), N.TS _ (m1' z hz)]; exact X'.maps hz.1
  have m4 : ∀ z ∈ F'.D 0 \ A', χ (ψi z) = σi (χ' z) := fun z hz => X.right _ (m3 z hz)
  have i1 : ∀ z ∈ F.D 0 \ A, ψi (ψ z) = z := fun z hz => by
    show χi (σi (χ' (ψ z))) = z
    rw [m2 z hz, N.ST _ (m1 z hz), X.left z hz.1]
  have i2 : ∀ z ∈ F'.D 0 \ A', ψ (ψi z) = z := fun z hz => by
    show χi' (σ (χ (ψi z))) = z
    rw [m4 z hz, N.TS _ (m1' z hz), X'.left z hz.1]
  have mψi : MapsTo ψi (F'.D 0 \ A') (F.D 0 \ A) := fun z hz => ⟨X.imaps (m3 z hz), fun h => N.S_maps (m1' z hz) (by rw [← m4 z hz]; exact h.2)⟩
  have off : ∀ {j}, j < p → ∀ {z}, z ∈ F.D j → z ∉ F.all A → (fc y)^[j] z ∈ F.D 0 \ A := fun {j} hj {z} hz hA => ⟨F.iter_map hj hz, fun e => hA ((F.mem_all_iff AD hj hz).2 e)⟩
  have off' : ∀ {j}, j < p → ∀ {z}, z ∈ F'.D j → z ∉ F'.all A' → (fc y')^[j] z ∈ F'.D 0 \ A' := fun {j} hj {z} hz hA => ⟨F'.iter_map hj hz, fun e => hA ((F'.mem_all_iff AD' hj hz).2 e)⟩
  refine ⟨F.substLift F' T Th ψ fun z => χi' (σh (χ z)), F'.subst F S ψi, ?_⟩
  exact
  { J_comp := by
      have e : {z ∈ F.D 0 | χ z ∈ J₁} = χi '' J₁ := by
        ext z; constructor
        · exact fun h => ⟨χ z, h.2, X.left z h.1⟩
        · rintro ⟨w, hw, rfl⟩
          have h1 := hG 0 G.pos (J1D hw)
          exact ⟨X.imaps h1, by rw [X.right w h1]; exact hw⟩
      rw [e]; exact N.J_comp.image_of_continuousOn (X.icont.mono fun w hw => hG 0 G.pos (J1D hw))
    J_sub := fun z hz => by
      have h1 := N.J_sub hz.2
      exact (X.mem_comp_E G hG).2 ⟨X.mem_E z hz.1 (hG _ (by omega) (show fc η (χ z) ∈ G.D (m - 1) from h1)), h1⟩
    J'_sub := fun z hz => by
      have h1 := N.J'_sub hz.2
      exact (X'.mem_comp_E G' hG').2 ⟨X'.mem_E z hz.1 (hG' _ (by omega) (show fc η' (χ' z) ∈ G'.D (m - 1) from h1)), h1⟩
    fwd := by rw [e1]; exact fA
    fwd' := by rw [e2]; exact fA'
    inv := by
      rw [e1, e2]
      refine key.mono fun z hz => ?_
      have J2D : {z ∈ F.D 0 | χ z ∈ J₁} ⊆ (X.comp G hG).D 0 := fun z hz => (X.nextD_zero G hG).2 ⟨hz.1, J1D hz.2⟩
      rcases hz with (h | h) | h
      · exact .inl (.inl (.inl h))
      · obtain ⟨g1, g2⟩ := (X.mem_comp_E G hG).1 h.1
        exact .inl (.inr ⟨F.E_sub g1, .inl ⟨g2, fun e => h.2 ⟨F.E_sub g1, e⟩⟩⟩)
      · obtain ⟨j, hj, h, h'⟩ := mem_iUnion₂.1 h
        have hj' : j + 1 < p * m := hj
        have h1 : z ∈ F.D ((j + 1) % p) ∧ χ ((fc y)^[(j + 1) % p] z) ∈ G.D ((j + 1) / p) := h
        have hnA : z ∉ F.all A := fun e => h' ⟨h, ((X.comp G hG).mem_all_iff J2D hj' h).1 (by rw [e1]; exact e)⟩
        have ha := Nat.div_lt_of_lt_mul hj'
        rcases hb : (j + 1) % p with - | b
        · rw [hb] at h1
          have hdm := Nat.div_add_mod (j + 1) p
          rw [hb, add_zero] at hdm
          rcases hab : (j + 1) / p with - | a
          · rw [hab, mul_zero] at hdm; omega
          · rw [hab] at h1 ha
            refine .inl (.inr ⟨h1.1, .inr (mem_iUnion₂.2 ⟨a, ha, h1.2, fun e => hnA ?_⟩)⟩)
            exact (F.mem_all_zero AD h1.1).2 ⟨h1.1, G.mem_all.2 ⟨a + 1, ha, e⟩⟩
        · have hbp : b + 1 < p := by rw [← hb]; exact Nat.mod_lt _ hp
          rw [hb] at h1
          exact .inr (mem_iUnion₂.2 ⟨b, hbp, h1.1, fun e => hnA (F.mem_all.2 ⟨b + 1, hbp, e⟩)⟩)
    far_neg := M.far_neg
    far_disj := fun j hj => (M.far_disj (j % p) (Nat.mod_lt _ hp)).mono_right fun z hz => hz.1
    D_maps := fun j hj z hz hzA => by
      rw [e1] at hzA
      have hb : j % p < p := Nat.mod_lt _ hp
      have hz' : z ∈ F.D (j % p) ∧ χ ((fc y)^[j % p] z) ∈ G.D (j / p) := hz
      have h1 := off hb hz'.1 hzA
      refine ⟨H.subst_D hb hz'.1 hzA, ?_⟩
      rw [subst_on hb hz'.1, F'.iter_g _ hb _ (H.ψ_maps h1).1, m2 _ h1]
      exact N.D_maps _ (Nat.div_lt_of_lt_mul hj) _ hz'.2 (m1 _ h1)
    S_cont := by rw [e2]; exact H.inverse_cont i1 mψi i2
    S_maps := by rw [e1, e2]; exact H.inverse_maps mψi
    ST := by rw [e1]; exact fun z hz => H.inverse_left i1 hz
    TS := by rw [e2]; exact fun z hz => H.inverse_right mψi i2 hz
    S_D := fun j hj z hz hzA => by
      rw [e2] at hzA
      have hb : j % p < p := Nat.mod_lt _ hp
      have hz' : z ∈ F'.D (j % p) ∧ χ' ((fc y')^[j % p] z) ∈ G'.D (j / p) := hz
      have h1 := off' hb hz'.1 hzA
      refine ⟨Subst.inverse_D mψi hb hz'.1 hzA, ?_⟩
      rw [subst_on hb hz'.1, F.iter_g _ hb _ (mψi h1).1, m4 _ h1]
      exact N.S_D _ (Nat.div_lt_of_lt_mul hj) _ hz'.2 (m1' _ h1) }

end Mark

end

end MLC.Qc

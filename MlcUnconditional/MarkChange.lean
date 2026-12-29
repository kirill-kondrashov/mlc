import MlcUnconditional.Tubes
import MlcUnconditional.BaGlobal

/-!
# Changing a marking in the rings

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on changes in the rings. Invariance of domain is from Tau Ceti. No code of Kurik, no result of Jaswal.

* `LevelFrame.restrict`: the frame of a smaller disc.
* `continuousOn_inverse`: the inverse of a continuous bijection of open sets.
* `Subst.inverse_left`, `Subst.inverse_right`: the inverse of a map after a substitution.
* `Mark.refl`: the identity.
* **`Tube.ring_mark_restrict`**, **`Tube.ring_mark`**: a marking that is covered by `F₀` in the logarithmic coordinate can be replaced by one that is covered by `F`, if `F = F₀` for large and `F (2 v) = 2 F v` for small imaginary parts.
-/

open Set Filter Topology Complex
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

variable {y y' : ℂ} {p : ℕ}

/-- **The frame of a smaller disc** `U` with the pull back in it. -/
def LevelFrame.restrict (F : LevelFrame y p) (U : Set ℂ) (hU : IsOpen U) (hUD : U ⊆ F.D 0) (hy : (fc y)^[p - 1] y ∈ U) (hE : ∀ z ∈ F.E, (fc y)^[p] z ∈ U → z ∈ U) : LevelFrame y p where
  D := F.part U
  g := F.g
  two_le := F.two_le
  isOpen := fun j hj => by
    have := (continuous_iter_fc y j).isOpen_preimage U hU
    exact (F.isOpen j hj).inter this
  disj := fun i hi j hj hij => (F.disj i hi j hj hij).mono (F.part_sub U i) (F.part_sub U j)
  map := fun j hj z hz => ⟨F.map j hj hz.1, by rw [← Function.iterate_succ_apply]; exact hz.2⟩
  g_map := fun j hj z hz => by
    rw [F.part_zero hUD] at hz
    exact (F.g_mem_part hj (hUD hz)).2 hz
  g_cont := fun j hj => (F.g_cont j hj).mono fun z hz => hz.1
  iter_g := fun j hj z hz => F.iter_g j hj z hz.1
  g_iter := fun j hj z hz => F.g_iter j hj z hz.1
  val_mem := ⟨F.val_mem, hy⟩
  sub := fun z hz => by
    rw [F.part_zero hUD]
    exact hE z hz.1 (by rw [← F.return_eq]; exact hz.2)

/-- **The inverse of a continuous bijection between open sets of the plane is continuous.** -/
lemma continuousOn_inverse {T S : ℂ → ℂ} {U U' : Set ℂ} (hU : IsOpen U) (hT : ContinuousOn T U) (mT : MapsTo T U U') (mS : MapsTo S U' U) (ST : ∀ z ∈ U, S (T z) = z) (TS : ∀ z ∈ U', T (S z) = z) : ContinuousOn S U' := by
  have hi : InjOn T U := fun a ha b hb e => by rw [← ST a ha, e, ST b hb]
  intro w hw
  refine ContinuousAt.continuousWithinAt fun N hN => ?_
  rw [mem_map]
  obtain ⟨W, hWN, hW, hwW⟩ := mem_nhds_iff.1 hN
  have o : IsOpen (T '' (W ∩ U)) := IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (M := ℂ) (N := ℂ) (hW.inter hU) (hT.mono inter_subset_right) (hi.mono inter_subset_right) rfl
  refine mem_of_superset (o.mem_nhds ⟨S w, ⟨hwW, mS hw⟩, TS w hw⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  show S (T z) ∈ N
  rw [ST z hz.2]; exact hWN hz.1

namespace Subst

variable {F : LevelFrame y p} {F' : LevelFrame y' p} {P P' Z Far C C' A A' : Set ℂ} {T Th S ψ ψh : ℂ → ℂ} (H : Subst F F' P P' Z Far T Th S ψ ψh C C' A A')

include H

lemma T_off {z : ℂ} (hz : ∀ j < p, z ∉ F.D j) : ∀ j < p, T z ∉ F'.D j := fun j hj h => by
  have hP : z ∉ P := fun e => by
    obtain ⟨i, hi, h1⟩ := F.mem_all.1 (H.P_sub e); exact hz i hi h1.1
  have := H.S_D j hj _ h (H.inv.maps hP)
  rw [H.ST z hP] at this; exact hz j hj this

lemma S_off {z : ℂ} (hz : ∀ j < p, z ∉ F'.D j) : ∀ j < p, S z ∉ F.D j := fun j hj h => by
  have hP : z ∉ P' := fun e => by
    obtain ⟨i, hi, h1⟩ := F'.mem_all.1 (H.P'_sub e); exact hz i hi h1.1
  have := H.D_maps j hj _ h (H.S_maps hP)
  rw [H.TS z hP] at this; exact hz j hj this

lemma subst_D {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) (hA : z ∉ F.all A) : F.subst F' T ψ z ∈ F'.D j := by
  rw [subst_on hj hz]
  exact F'.g_map j hj (H.ψ_maps ⟨F.iter_map hj hz, fun e => hA (F.mem_all.2 ⟨j, hj, hz, e⟩)⟩).1

/-- The new map has a left inverse. -/
lemma inverse_left {ψi : ℂ → ℂ} (hψ : ∀ z ∈ F.D 0 \ A, ψi (ψ z) = z) {z : ℂ} (hz : z ∉ F.all A) : F'.subst F S ψi (F.subst F' T ψ z) = z := by
  by_cases h : ∃ j < p, z ∈ F.D j
  · obtain ⟨j, hj, h⟩ := h
    have h1 : (fc y)^[j] z ∈ F.D 0 \ A := ⟨F.iter_map hj h, fun e => hz (F.mem_all.2 ⟨j, hj, h, e⟩)⟩
    have h2 := (H.ψ_maps h1).1
    rw [subst_on hj h, subst_on hj (F'.g_map j hj h2), F'.iter_g j hj _ h2, hψ _ h1, F.g_iter j hj z h]
  · push Not at h
    have hP : z ∉ P := fun e => by
      obtain ⟨i, hi, h1⟩ := F.mem_all.1 (H.P_sub e); exact h i hi h1.1
    rw [subst_off h, subst_off (H.T_off h), H.ST z hP]

lemma inverse_right {ψi : ℂ → ℂ} (mψ : MapsTo ψi (F'.D 0 \ A') (F.D 0 \ A)) (hψ : ∀ z ∈ F'.D 0 \ A', ψ (ψi z) = z) {z : ℂ} (hz : z ∉ F'.all A') : F.subst F' T ψ (F'.subst F S ψi z) = z := by
  by_cases h : ∃ j < p, z ∈ F'.D j
  · obtain ⟨j, hj, h⟩ := h
    have h1 : (fc y')^[j] z ∈ F'.D 0 \ A' := ⟨F'.iter_map hj h, fun e => hz (F'.mem_all.2 ⟨j, hj, h, e⟩)⟩
    have h2 := (mψ h1).1
    rw [subst_on hj h, subst_on hj (F.g_map j hj h2), F.iter_g j hj _ h2, hψ _ h1, F'.g_iter j hj z h]
  · push Not at h
    have hP : z ∉ P' := fun e => by
      obtain ⟨i, hi, h1⟩ := F'.mem_all.1 (H.P'_sub e); exact h i hi h1.1
    rw [subst_off h, subst_off (H.S_off h), H.TS z hP]

omit H in
lemma inverse_D {ψi : ℂ → ℂ} (mψ : MapsTo ψi (F'.D 0 \ A') (F.D 0 \ A)) {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F'.D j) (hA : z ∉ F'.all A') : F'.subst F S ψi z ∈ F.D j := by
  rw [subst_on hj hz]
  exact F.g_map j hj (mψ ⟨F'.iter_map hj hz, fun e => hA (F'.mem_all.2 ⟨j, hj, hz, e⟩)⟩).1

lemma inverse_maps {ψi : ℂ → ℂ} (mψ : MapsTo ψi (F'.D 0 \ A') (F.D 0 \ A)) : MapsTo (F'.subst F S ψi) (F'.all A')ᶜ (F.all A)ᶜ := by
  intro z hz h
  by_cases h' : ∃ j < p, z ∈ F'.D j
  · obtain ⟨j, hj, h'⟩ := h'
    have h1 := mψ ⟨F'.iter_map hj h', fun e => hz (F'.mem_all.2 ⟨j, hj, h', e⟩)⟩
    rw [subst_on hj h'] at h
    obtain ⟨i, hi, h2⟩ := F.mem_all.1 h
    have h3 := F.g_map j hj h1.1
    have hij : i = j := by by_contra hne; exact disjoint_left.1 (F.disj i hi j hj hne) h2.1 h3
    subst hij; exact h1.2 ((F.g_mem_part hi h1.1).1 h2)
  · push Not at h'
    rw [subst_off h'] at h
    obtain ⟨i, hi, h2⟩ := F.mem_all.1 h
    exact H.S_off h' i hi h2.1

/-- The inverse of the new map is continuous. -/
lemma inverse_cont {ψi : ℂ → ℂ} (h1 : ∀ z ∈ F.D 0 \ A, ψi (ψ z) = z) (mψ : MapsTo ψi (F'.D 0 \ A') (F.D 0 \ A)) (h2 : ∀ z ∈ F'.D 0 \ A', ψ (ψi z) = z) : ContinuousOn (F'.subst F S ψi) (F'.all A')ᶜ :=
  continuousOn_inverse (F.isClosed_all (H.C_comp.of_isClosed_subset H.A_closed H.A_sub) H.A_D).isOpen_compl H.subst_cont H.subst_maps (H.inverse_maps mψ) (fun _ hz => H.inverse_left h1 hz) fun _ hz => H.inverse_right mψ h2 hz

end Subst

lemma Inv.mono {P P' Z Z' : Set ℂ} {T Th : ℂ → ℂ} (h : Inv y y' P P' Z T Th) (hZ : Z' ⊆ Z) : Inv y y' P P' Z' T Th :=
  ⟨h.cont, h.maps, h.hcont, h.semi, h.odd, fun z hz => h.eq z (hZ hz), fun γ a b c d => h.paths γ a b (hZ c) (hZ d)⟩

variable {F : LevelFrame y p} {F' : LevelFrame y' p} {η η' : ℂ} {χ χi χ' χi' : ℂ → ℂ} {V V' : Set ℂ}

lemma Tube.zero (X : Tube F η χ χi V) : χ 0 = 0 := by
  have h := X.neg F.zero_mem_E
  rw [neg_zero] at h; exact self_eq_neg.1 h

lemma Tube.val (X : Tube F η χ χi V) : χ ((fc y)^[p - 1] y) = η := by
  have h := X.conj 0 F.zero_mem_E
  rw [← F.return_eq, X.zero] at h
  simpa [fc_eq] using h

lemma green_self (hη : η ∈ MandelbrotSet) : green_function η η = 0 := by
  have h4 := green_function_functional_eq η 0
  rw [(green_function_eq_zero_iff_mem_K η 0).2 (zero_mem_K hη), mul_zero, fc_eq, zero_pow two_ne_zero, zero_add] at h4
  exact h4

/-- The frame of the disc `{G < 2 a}` in the straightened coordinate; the pull back is `{G < a}`. -/
def Tube.small (X : Tube F η χ χi V) (a : ℝ) (ha : 0 < a) : LevelFrame y p :=
  F.restrict {z ∈ F.D 0 | green_function η (χ z) < 2 * a}
    (((continuous_green_function η).comp_continuousOn X.cont).isOpen_inter_preimage (F.isOpen 0 F.pos) isOpen_Iio) (fun _ hz => hz.1)
    ⟨by have := F.return_E F.zero_mem_E
        rw [← F.return_eq, fc_eq, zero_pow two_ne_zero, zero_add] at this; exact this, by rw [X.val, green_self X.mem]; positivity⟩
    fun z hz h => ⟨F.E_sub hz, by
      have h1 : green_function η (χ ((fc y)^[p] z)) < 2 * a := h.2
      rw [X.conj z hz, green_function_functional_eq] at h1
      linarith [green_function_nonneg η (χ z)]⟩

lemma Tube.small_D (X : Tube F η χ χi V) {a : ℝ} (ha : 0 < a) (j : ℕ) {z : ℂ} : z ∈ (X.small a ha).D j ↔ z ∈ F.D j ∧ (fc y)^[j] z ∈ F.D 0 ∧ green_function η (χ ((fc y)^[j] z)) < 2 * a := Iff.rfl

lemma Tube.small_E (X : Tube F η χ χi V) {a : ℝ} (ha : 0 < a) {z : ℂ} : z ∈ (X.small a ha).E ↔ z ∈ F.E ∧ green_function η (χ z) < a := by
  have key : z ∈ F.E → (green_function η (χ ((fc y)^[p - 1] (fc y z))) < 2 * a ↔ green_function η (χ z) < a) := fun hz => by
    rw [F.return_eq, X.conj z hz, green_function_functional_eq]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have h1 : z ∈ F.E := h.1
    exact ⟨h1, (key h1).1 h.2.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [F.return_eq]; exact F.return_E h1, (key h1).2 h2⟩

lemma Tube.small_all (X : Tube F η χ χi V) {a : ℝ} (ha : 0 < a) {J : Set ℂ} (hJ : J = {z ∈ F.D 0 | χ z ∈ K η}) : (X.small a ha).all J = F.all J := by
  ext z
  rw [LevelFrame.mem_all, LevelFrame.mem_all]
  refine exists_congr fun j => and_congr_right fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  have h2 := h.2
  rw [hJ] at h2
  exact ⟨h2.1, by show green_function η _ < _; rw [(green_function_eq_zero_iff_mem_K η _).2 h2.2]; positivity⟩

lemma LevelFrame.restrict_all (F : LevelFrame y p) {U J : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ F.D 0) (hy : (fc y)^[p - 1] y ∈ U) (hE : ∀ z ∈ F.E, (fc y)^[p] z ∈ U → z ∈ U) (hJU : J ⊆ U) : (F.restrict U hU hUD hy hE).all J = F.all J := by
  ext z
  rw [LevelFrame.mem_all, LevelFrame.mem_all]
  exact exists_congr fun j => and_congr_right fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hJU h.2⟩, h.2⟩⟩

lemma LevelFrame.restrict_E (F : LevelFrame y p) {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ F.D 0) (hy : (fc y)^[p - 1] y ∈ U) (hE : ∀ z ∈ F.E, (fc y)^[p] z ∈ U → z ∈ U) {z : ℂ} : z ∈ (F.restrict U hU hUD hy hE).E ↔ z ∈ F.E ∧ (fc y)^[p] z ∈ U := by
  show (fc y z ∈ F.D (p - 1) ∧ (fc y)^[p - 1] (fc y z) ∈ U) ↔ _
  rw [F.return_eq]; rfl

/-- **A change of a marking in the rings**, with new adapted discs `U`, `U'`. -/
theorem Tube.ring_mark_restrict (X : Tube F η χ χi V) (X' : Tube F' η' χ' χi' V') {J J' Far : Set ℂ} {T Th S : ℂ → ℂ} (M : Mark F F' J J' Far T Th S) (cell : Cell (F.D 0)) (cell' : Cell (F'.D 0))
    (hJ : J = {z ∈ F.D 0 | χ z ∈ K η}) (hJ' : J' = {z ∈ F'.D 0 | χ' z ∈ K η'}) {Φ₀ Φ Φi : ℂ → ℂ} (h0 : RingCover Φ₀) (h1 : RingCover Φ) (h2 : RingCover Φi) (left : ∀ v : ℂ, 0 < v.im → Φi (Φ v) = v) (right : ∀ v : ℂ, 0 < v.im → Φ (Φi v) = v)
    {c c' : ℝ} (hc0 : 0 < c) (hc : ∀ w, green_function η w ≤ 2 * c → w ∈ V) (hc' : ∀ w, green_function η' w < c' → w ∈ V')
    (mV₀ : ∀ v : ℂ, 0 < v.im → pt η v ∈ V → pt η' (Φ₀ v) ∈ V') (mV : ∀ v : ℂ, 0 < v.im → pt η v ∈ V → pt η' (Φ v) ∈ V') (mVi : ∀ v : ℂ, 0 < v.im → pt η' v ∈ V' → pt η (Φi v) ∈ V)
    (hT : ∀ z ∈ F.D 0, z ∉ J → T z = χi' (ringMap η η' Φ₀ (χ z))) (conj₀ : ∀ v : ℂ, 0 < v.im → pt η v ∈ V → pt η (2 * v) ∈ V → Φ₀ (2 * v) = 2 * Φ₀ v)
    (heq : ∀ v : ℂ, c < v.im → Φ v = Φ₀ v) (hlt : ∀ v : ℂ, 0 < v.im → v.im ≤ 2 * c → (Φ v).im < c')
    {U U' : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ F.D 0) (hUy : (fc y)^[p - 1] y ∈ U) (hUE : ∀ z ∈ F.E, (fc y)^[p] z ∈ U → z ∈ U) (hU' : IsOpen U') (hUD' : U' ⊆ F'.D 0) (hUy' : (fc y')^[p - 1] y' ∈ U') (hUE' : ∀ z ∈ F'.E, (fc y')^[p] z ∈ U' → z ∈ U') (hJU : J ⊆ U) (hJU' : J' ⊆ U')
    (hUc : ∀ z ∈ F.E, (fc y)^[p] z ∈ U → green_function η (χ z) ≤ c) (hconj : ∀ v : ℂ, 0 < v.im → pt η v ∈ V → χi (pt η v) ∈ F.E → (fc y)^[p] (χi (pt η v)) ∈ U → Φ (2 * v) = 2 * Φ v)
    (hlev : ∀ v : ℂ, 0 < v.im → pt η v ∈ V → (χi' (pt η' (Φ v)) ∈ U' ↔ χi (pt η v) ∈ U)) (hann : IsPathConnected (V \ {w | green_function η w ≤ c})) :
    ∃ Tn Thn Sn : ℂ → ℂ, Mark (F.restrict U hU hUD hUy hUE) (F'.restrict U' hU' hUD' hUy' hUE') J J' Far Tn Thn Sn ∧ (∀ z ∈ F.D 0, z ∉ J → Tn z = χi' (ringMap η η' Φ (χ z))) ∧
      (∀ j < p, ∀ z ∈ F.D j, z ∉ F.all J → (fc y')^[j] (Tn z) = Tn ((fc y)^[j] z) ∧ Tn z ∈ F'.D j) ∧ ∀ z, (∀ j < p, z ∈ F.D j → c < green_function η (χ ((fc y)^[j] z))) → Tn z = T z := by
  have hη := X.mem
  have hη' := X'.mem
  have JD : J ⊆ F.D 0 := M.J_sub.trans F.E_sub
  have JD' : J' ⊆ F'.D 0 := M.J'_sub.trans F'.E_sub
  have gK : ∀ {η w : ℂ}, w ∈ K η → green_function η w = 0 := fun {η w} h => (green_function_eq_zero_iff_mem_K η w).2 h
  have memJ : ∀ {z}, z ∈ F.D 0 → (z ∈ J ↔ χ z ∈ K η) := fun {z} hz => by rw [hJ]; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  have memJ' : ∀ {z}, z ∈ F'.D 0 → (z ∈ J' ↔ χ' z ∈ K η') := fun {z} hz => by rw [hJ']; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  have nJ : ∀ z ∈ F.E, z ∉ J → fc y z ∉ F.all J := fun z hz hzJ h => by
    rw [F.mem_all_iff JD (by have := F.pos; omega) (show fc y z ∈ F.D (p - 1) from hz), F.return_eq, memJ (F.return_E hz), X.conj z hz, fc_mem_K_iff] at h
    exact hzJ ((memJ (F.E_sub hz)).2 h)
  have hEV : ∀ z ∈ F.E, χ z ∈ V ∧ fc η (χ z) ∈ V := fun z hz => ⟨X.maps (F.E_sub hz), by rw [← X.conj z hz]; exact X.maps (F.return_E hz)⟩
  have retJ : ∀ {z}, z ∈ J → (fc y)^[p] z ∈ J := fun {z} hz => by
    have h3 := M.J_sub hz
    rw [memJ (F.return_E h3), X.conj z h3, fc_mem_K_iff]; exact (memJ (F.E_sub h3)).1 hz
  have retJ' : ∀ {z}, z ∈ J' → (fc y')^[p] z ∈ J' := fun {z} hz => by
    have h3 := M.J'_sub hz
    rw [memJ' (F'.return_E h3), X'.conj z h3, fc_mem_K_iff]; exact (memJ' (F'.E_sub h3)).1 hz
  have im2 : ∀ {v : ℂ}, 0 < v.im → 0 < (2 * v).im := fun {v} hv => by rw [im_two_mul]; positivity
  -- the covering of the lift
  have half_eq : ∀ v : ℂ, 0 < v.im → pt η v ∈ V → pt η (2 * v) ∈ V → c < (2 * v).im → half Φ v = Φ₀ v := fun v hv h3 h4 h5 => by
    show Φ (2 * v) / 2 = _
    rw [heq _ h5, conj₀ v hv h3 h4]; ring
  have half_lt : ∀ v : ℂ, 0 < v.im → v.im ≤ c → (half Φ v).im < c' ∧ (Φ v).im < c' := fun v hv h3 => by
    have h4 := hlt (2 * v) (im2 hv) (by rw [im_two_mul]; linarith)
    have h5 := h1.pos (2 * v) (im2 hv)
    refine ⟨?_, hlt v hv (by linarith)⟩
    show (Φ (2 * v) / 2).im < c'
    rw [Complex.div_ofNat_im]; linarith
  have σh_maps : ∀ w ∈ V, fc η w ∈ V \ K η → ringMap η η' (half Φ) w ∈ V' := fun w hw hw' => by
    obtain ⟨v, hv, rfl⟩ := exists_pt hη fun h => hw'.2 (fc_mem_K_iff.2 h)
    rw [ringMap_pt hη h1.half hv]
    by_cases h3 : c < (2 * v).im
    · rw [half_eq v hv hw (by rw [← fc_pt hη hv]; exact hw'.1) h3]; exact mV₀ v hv hw
    · refine hc' _ ?_
      rw [green_pt hη' (h1.half.pos v hv)]
      have h4 := hlt (2 * v) (im2 hv) (by linarith)
      have h5 := h1.pos (2 * v) (im2 hv)
      show (Φ (2 * v) / 2).im < c'
      rw [Complex.div_ofNat_im]; linarith
  have H := X.subst X' M cell cell' (σ₀ := ringMap η η' Φ₀) (σ := ringMap η η' Φ) (σh := ringMap η η' (half Φ)) (B := K η) (B' := K η') hc hc0.le
    (fun z hz => by rw [gK ((memJ (JD hz)).1 hz)]; exact hc0.le) hann (filled_julia_set_compact η).isClosed (fun w hw => by rw [gK hw]; exact hc0.le)
    (fun w hw => by
      have h3 : w ∈ V' := hc' w (by rw [gK hw]; exact lt_trans (h1.pos _ (by simpa using hc0 : 0 < ((c : ℂ) * I).im)) (hlt _ (by simpa using hc0) (by simp; linarith)))
      exact ⟨h3, .inl ((memJ' (X'.imaps h3)).2 (by rw [X'.right w h3]; exact hw))⟩)
    (fun z hz hzJ _ => by
      show fc y' (T z) ∈ F'.D (p - 1)
      rw [← M.E_eq hz hzJ, M.inv.semi z (nJ z hz hzJ)]
      exact M.D_maps _ (by have := F.pos; omega) _ hz (nJ z hz hzJ))
    hT ((continuousOn_ringMap hη hη' h1).mono fun w hw => hw.2)
    (fun w hw => by
      obtain ⟨v, hv, rfl⟩ := exists_pt hη hw.2
      rw [ringMap_pt hη h1 hv]; exact ⟨mV v hv hw.1, pt_notMem hη' (h1.pos v hv)⟩)
    (fun w _ hw => by
      obtain ⟨v, hv, rfl⟩ := exists_pt hη fun h => by rw [gK h] at hw; linarith
      rw [green_pt hη hv] at hw
      rw [ringMap_pt hη h1 hv, ringMap_pt hη h0 hv, heq v hw])
    ((continuousOn_ringMap hη hη' h1.half).mono fun w hw h => hw.2.2 (fc_mem_K_iff.2 h)) σh_maps
    (fun w _ hw => ringMap_half hη hη' h1 fun h => hw.2 (fc_mem_K_iff.2 h))
    (fun w hw hw' hcw => by
      obtain ⟨v, hv, rfl⟩ := exists_pt hη fun h => by rw [gK (fc_mem_K_iff.2 h)] at hcw; linarith
      rw [fc_pt hη hv] at hw' hcw
      rw [green_pt hη (im2 hv)] at hcw
      rw [ringMap_pt hη h1.half hv, ringMap_pt hη h0 hv, half_eq v hv hw hw' hcw])
    (fun w _ hw => ringMap_half_neg hη hη' h1 fun h => hw.2 (fc_mem_K_iff.2 h))
  rw [← hJ, ← hJ'] at H
  set ψ : ℂ → ℂ := fun z => χi' (ringMap η η' Φ (χ z)) with hψ
  set ψi : ℂ → ℂ := fun z => χi (ringMap η' η Φi (χ' z)) with hψi
  -- the inverse
  have dψ : ∀ z ∈ F.D 0 \ J, ∃ v : ℂ, 0 < v.im ∧ pt η v = χ z ∧ χ' (ψ z) = pt η' (Φ v) := fun z hz => by
    obtain ⟨v, hv, e⟩ := exists_pt hη fun h => hz.2 ((memJ hz.1).2 h)
    refine ⟨v, hv, e, ?_⟩
    show χ' (χi' (ringMap η η' Φ (χ z))) = _
    rw [← e, ringMap_pt hη h1 hv, X'.right _ (mV v hv (by rw [e]; exact X.maps hz.1))]
  have dψi : ∀ z ∈ F'.D 0 \ J', ∃ v : ℂ, 0 < v.im ∧ pt η' v = χ' z ∧ χ (ψi z) = pt η (Φi v) ∧ ψi z ∈ F.D 0 := fun z hz => by
    obtain ⟨v, hv, e⟩ := exists_pt hη' fun h => hz.2 ((memJ' hz.1).2 h)
    have h3 := mVi v hv (by rw [e]; exact X'.maps hz.1)
    have e2 : ψi z = χi (pt η (Φi v)) := by
      show χi (ringMap η' η Φi (χ' z)) = _
      rw [← e, ringMap_pt hη' h2 hv]
    exact ⟨v, hv, e, by rw [e2, X.right _ h3], by rw [e2]; exact X.imaps h3⟩
  have i1 : ∀ z ∈ F.D 0 \ J, ψi (ψ z) = z := fun z hz => by
    obtain ⟨v, hv, e, e1⟩ := dψ z hz
    show χi (ringMap η' η Φi (χ' (ψ z))) = z
    rw [e1, ringMap_pt hη' h2 (h1.pos v hv), left v hv, e, X.left z hz.1]
  have i2 : ∀ z ∈ F'.D 0 \ J', ψ (ψi z) = z := fun z hz => by
    obtain ⟨v, hv, e, e1, -⟩ := dψi z hz
    show χi' (ringMap η η' Φ (χ (ψi z))) = z
    rw [e1, ringMap_pt hη h1 (h2.pos v hv), right v hv, e, X'.left z hz.1]
  have mψi : MapsTo ψi (F'.D 0 \ J') (F.D 0 \ J) := fun z hz => by
    obtain ⟨v, hv, e, e1, e2⟩ := dψi z hz
    exact ⟨e2, fun h => pt_notMem hη (h2.pos v hv) (by rw [← e1]; exact (memJ e2).1 h)⟩
  have hZ₀A : ∀ z ∈ {z ∈ F.E | z ∉ J ∧ (fc y)^[p] z ∈ U}, z ∈ F.E ∧ z ∈ {z ∈ F.D 0 | green_function η (χ z) ≤ c} := fun z hz => by
    have h3 : z ∈ {z ∈ F.D 0 | green_function η (χ z) ≤ c} := ⟨F.E_sub hz.1, hUc z hz.1 hz.2.2⟩
    exact ⟨hz.1, h3⟩
  have hcv : ∀ z ∈ {z ∈ F.E | z ∉ J ∧ (fc y)^[p] z ∈ U}, ∀ v : ℂ, 0 < v.im → pt η v = χ z → Φ (2 * v) = 2 * Φ v := fun z hz v hv e => by
    have h3 : χi (pt η v) = z := by rw [e]; exact X.left z (F.E_sub hz.1)
    exact hconj v hv (by rw [e]; exact X.maps (F.E_sub hz.1)) (by rw [h3]; exact hz.1) (by rw [h3]; exact hz.2.2)
  have key := H.inv_new (Z₀ := {z ∈ F.E | z ∉ J ∧ (fc y)^[p] z ∈ U}) subset_rfl M.fwd M.fwd' (fun z hz => (hZ₀A z hz).2) (fun z hz => by
      obtain ⟨v, hv, e, -⟩ := dψ z ⟨F.E_sub hz.1, hz.2.1⟩
      have h3 := hcv z hz v hv e
      show χi' (ringMap η η' (half Φ) (χ z)) = χi' (ringMap η η' Φ (χ z))
      rw [← e, ringMap_pt hη h1.half hv, ringMap_pt hη h1 hv]
      congr 2
      show Φ (2 * v) / 2 = Φ v
      rw [h3]; ring) (fun z hz => nJ z (hZ₀A z hz).1 hz.2.1) fun δ hδ hδE d0 d1 => by
    have hδJ : ∀ t, δ t ∉ J := fun t h => (hδE t).2 (M.fwd _ ((F.mem_all_zero JD (JD h)).2 h))
    have hK : ∀ t, χ (δ t) ∉ K η := fun t h => hδJ t ((memJ (F.E_sub (hδE t).1)).2 h)
    have hends : ∀ t, δ t ∈ F.E \ {z ∈ F.D 0 | green_function η (χ z) ≤ c} ∪ {z ∈ F.E | z ∉ J ∧ (fc y)^[p] z ∈ U} → ∀ v : ℂ, 0 < v.im → pt η v = χ (δ t) → half Φ v = Φ v := fun t ht v hv e => by
      obtain ⟨g1, g2⟩ := hEV _ (hδE t).1
      rcases ht with h | h
      · have h3 : c < v.im := by
          rw [← green_pt hη hv, e]; exact not_le.1 fun h' => h.2 ⟨F.E_sub h.1, h'⟩
        rw [half_eq v hv (by rw [e]; exact g1) (by rw [← fc_pt hη hv, e]; exact g2) (by rw [im_two_mul]; linarith), heq v h3]
      · show Φ (2 * v) / 2 = Φ v
        rw [hcv _ h v hv e]; ring
    have hout : ∀ t, ringMap η η' (half Φ) (χ (δ t)) ∉ K η' ∪ V'ᶜ := fun t h => by
      obtain ⟨g1, g2⟩ := hEV _ (hδE t).1
      rcases h with h | h
      · obtain ⟨v, hv, e⟩ := exists_pt hη (hK t)
        rw [← e, ringMap_pt hη h1.half hv] at h
        exact pt_notMem hη' (h1.half.pos v hv) h
      · exact h (σh_maps _ g1 ⟨g2, fun h' => hK t (fc_mem_K_iff.1 h')⟩)
    have h3 := ringMap_htpy hη hη' h1.half h1 (c := c') (δ := fun t => χ (δ t)) (O := K η' ∪ V'ᶜ) (fun t v hv e => by
        by_cases hcv : c < v.im
        · obtain ⟨g1, g2⟩ := hEV _ (hδE t).1
          exact .inl (by rw [half_eq v hv (by rw [e]; exact g1) (by rw [← fc_pt hη hv, e]; exact g2) (by rw [im_two_mul]; linarith), heq v hcv])
        · exact .inr (half_lt v hv (not_lt.1 hcv))) (X.cont.comp_continuous hδ fun t => F.E_sub (hδE t).1) hK (hends 0 d0) (hends 1 d1)
      (fun z hz => hz.imp id fun h => not_lt.1 fun h' => h (hc' z h')) hout
    refine h3.map (hout 0) (hout 1) (G := χi') (X'.icont.mono fun w hw => not_not.1 fun h => hw (.inr h)) fun w hw h => ?_
    have hw' : w ∈ V' := not_not.1 fun h => hw (.inr h)
    rw [F'.mem_all_zero JD' (X'.imaps hw'), memJ' (X'.imaps hw'), X'.right w hw'] at h
    exact hw (.inl h)
  have T0 : ∀ z ∈ F.D 0, z ∉ J → F.subst F' T ψ z = ψ z := fun z hz hzJ => by
    rw [subst_on F.pos hz]; exact F'.g_zero (H.ψ_maps ⟨hz, hzJ⟩).1
  have Tj : ∀ j < p, ∀ z ∈ F.D j, z ∉ F.all J → (fc y')^[j] (F.subst F' T ψ z) = ψ ((fc y)^[j] z) := fun j hj z hz hzA => by
    rw [subst_on hj hz, F'.iter_g j hj _ (H.ψ_maps ⟨F.iter_map hj hz, fun e => hzA ((F.mem_all_iff JD hj hz).2 e)⟩).1]
  have e1 := F.restrict_all hU hUD hUy hUE hJU
  have e2 := F'.restrict_all hU' hUD' hUy' hUE' hJU'
  refine ⟨F.subst F' T ψ, F.substLift F' T Th ψ fun z => χi' (ringMap η η' (half Φ) (χ z)), F'.subst F S ψi, ?_, T0, fun j hj z hz hzA => ?_, fun z hz => ?_⟩
  · exact
    { J_comp := M.J_comp
      J_sub := fun z hz => (F.restrict_E hU hUD hUy hUE).2 ⟨M.J_sub hz, hJU (retJ hz)⟩
      J'_sub := fun z hz => (F'.restrict_E hU' hUD' hUy' hUE').2 ⟨M.J'_sub hz, hJU' (retJ' hz)⟩
      fwd := by rw [e1]; exact M.fwd
      fwd' := by rw [e2]; exact M.fwd'
      inv := by
        rw [e1, e2]
        refine key.mono fun z hz => ?_
        rcases hz with (h | h) | h
        · exact .inl (.inl (.inl h))
        · obtain ⟨g1, g2⟩ := (F.restrict_E hU hUD hUy hUE).1 h.1
          exact .inl (.inr ⟨g1, h.2, g2⟩)
        · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
          exact .inr (mem_iUnion₂.2 ⟨j, hj, h.1.1, fun e => h.2 ⟨h.1, e.2⟩⟩)
      far_neg := M.far_neg
      far_disj := fun j hj => (M.far_disj j hj).mono_right fun z hz => hz.1
      D_maps := fun j hj z hz hzA => by
        rw [e1] at hzA
        have h3 := H.subst_D hj hz.1 hzA
        refine ⟨h3, ?_⟩
        show (fc y')^[j] (F.subst F' T ψ z) ∈ U'
        rw [Tj j hj z hz.1 hzA]
        have h4 : (fc y)^[j] z ∈ U := hz.2
        obtain ⟨v, hv, e, e3⟩ := dψ _ ⟨F.iter_map hj hz.1, fun e => hzA ((F.mem_all_iff JD hj hz.1).2 e)⟩
        have h5 : ψ ((fc y)^[j] z) = χi' (pt η' (Φ v)) := by
          show χi' (ringMap η η' Φ (χ _)) = _
          rw [← e, ringMap_pt hη h1 hv]
        rw [h5, hlev v hv (by rw [e]; exact X.maps (hUD h4)), e, X.left _ (hUD h4)]; exact h4
      S_cont := by rw [e2]; exact H.inverse_cont i1 mψi i2
      S_maps := by rw [e1, e2]; exact H.inverse_maps mψi
      ST := by rw [e1]; exact fun z hz => H.inverse_left i1 hz
      TS := by rw [e2]; exact fun z hz => H.inverse_right mψi i2 hz
      S_D := fun j hj z hz hzA => by
        rw [e2] at hzA
        have h3 : F'.subst F S ψi z ∈ F.D j := Subst.inverse_D mψi hj hz.1 hzA
        have h4 : (fc y')^[j] z ∈ F'.D 0 \ J' := ⟨F'.iter_map hj hz.1, fun e => hzA ((F'.mem_all_iff JD' hj hz.1).2 e)⟩
        have h5 : (fc y)^[j] (F'.subst F S ψi z) = ψi ((fc y')^[j] z) := by rw [subst_on hj hz.1, F.iter_g j hj _ (mψi h4).1]
        have h6 : (fc y')^[j] z ∈ U' := hz.2
        refine ⟨h3, ?_⟩
        show (fc y)^[j] (F'.subst F S ψi z) ∈ U
        obtain ⟨v, hv, e, e3, -⟩ := dψi _ h4
        have h7 : ψi ((fc y')^[j] z) = χi (pt η (Φi v)) := by
          show χi (ringMap η' η Φi (χ' _)) = _
          rw [← e, ringMap_pt hη' h2 hv]
        rw [h5, h7, ← hlev _ (h2.pos v hv) (mVi v hv (by rw [e]; exact X'.maps h4.1)), right v hv, e, X'.left _ h4.1]; exact h6 }
  · exact ⟨by rw [Tj j hj z hz hzA, T0 _ (F.iter_map hj hz) fun e => hzA ((F.mem_all_iff JD hj hz).2 e)], H.subst_D hj hz hzA⟩
  · refine H.subst_eq fun h => ?_
    obtain ⟨j, hj, h⟩ := F.mem_all.1 h
    exact absurd h.2.2 (not_le.2 (hz j hj h.1))

/-- **A change of a marking in the rings.** -/
theorem Tube.ring_mark (X : Tube F η χ χi V) (X' : Tube F' η' χ' χi' V') {J J' Far : Set ℂ} {T Th S : ℂ → ℂ} (M : Mark F F' J J' Far T Th S) (cell : Cell (F.D 0)) (cell' : Cell (F'.D 0))
    (hJ : J = {z ∈ F.D 0 | χ z ∈ K η}) (hJ' : J' = {z ∈ F'.D 0 | χ' z ∈ K η'}) {Φ₀ Φ Φi : ℂ → ℂ} (h0 : RingCover Φ₀) (h1 : RingCover Φ) (h2 : RingCover Φi) (left : ∀ v : ℂ, 0 < v.im → Φi (Φ v) = v) (right : ∀ v : ℂ, 0 < v.im → Φ (Φi v) = v)
    {c c' a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hac : a ≤ c) (hc : ∀ w, green_function η w ≤ 2 * c → w ∈ V) (hc' : ∀ w, green_function η' w < c' → w ∈ V')
    (mV₀ : ∀ v : ℂ, 0 < v.im → pt η v ∈ V → pt η' (Φ₀ v) ∈ V') (mV : ∀ v : ℂ, 0 < v.im → pt η v ∈ V → pt η' (Φ v) ∈ V') (mVi : ∀ v : ℂ, 0 < v.im → pt η' v ∈ V' → pt η (Φi v) ∈ V)
    (hT : ∀ z ∈ F.D 0, z ∉ J → T z = χi' (ringMap η η' Φ₀ (χ z))) (conj₀ : ∀ v : ℂ, 0 < v.im → pt η v ∈ V → pt η (2 * v) ∈ V → Φ₀ (2 * v) = 2 * Φ₀ v)
    (heq : ∀ v : ℂ, c < v.im → Φ v = Φ₀ v) (hlt : ∀ v : ℂ, 0 < v.im → v.im ≤ 2 * c → (Φ v).im < c') (hconj : ∀ v : ℂ, 0 < v.im → v.im < a → Φ (2 * v) = 2 * Φ v)
    (hlev : ∀ v : ℂ, 0 < v.im → ((Φ v).im < 2 * a' ↔ v.im < 2 * a)) (hann : IsPathConnected (V \ {w | green_function η w ≤ c})) :
    ∃ Tn Thn Sn : ℂ → ℂ, Mark (X.small a ha) (X'.small a' ha') J J' Far Tn Thn Sn ∧ (∀ z ∈ F.D 0, z ∉ J → Tn z = χi' (ringMap η η' Φ (χ z))) ∧
      (∀ j < p, ∀ z ∈ F.D j, z ∉ F.all J → (fc y')^[j] (Tn z) = Tn ((fc y)^[j] z) ∧ Tn z ∈ F'.D j) ∧ ∀ z, (∀ j < p, z ∈ F.D j → c < green_function η (χ ((fc y)^[j] z))) → Tn z = T z := by
  have hη := X.mem
  have hη' := X'.mem
  have gK : ∀ {η w : ℂ}, w ∈ K η → green_function η w = 0 := fun {η w} h => (green_function_eq_zero_iff_mem_K η w).2 h
  have JD := M.J_sub.trans F.E_sub
  have JD' := M.J'_sub.trans F'.E_sub
  have small_ret : ∀ {y η : ℂ} {F : LevelFrame y p} {χ χi : ℂ → ℂ} {V : Set ℂ} (X : Tube F η χ χi V) {a : ℝ}, ∀ z ∈ F.E, (fc y)^[p] z ∈ {z ∈ F.D 0 | green_function η (χ z) < 2 * a} → green_function η (χ z) < a := fun {y η F χ χi V} X {a} z hz h => by
    have h3 := h.2
    rw [X.conj z hz, green_function_functional_eq] at h3; linarith
  exact X.ring_mark_restrict X' M cell cell' hJ hJ' h0 h1 h2 left right (ha.trans_le hac) hc hc' mV₀ mV mVi hT conj₀ heq hlt _ _ _ _ _ _ _ _
    (fun z hz => ⟨JD hz, by rw [hJ] at hz; rw [gK hz.2]; positivity⟩) (fun z hz => ⟨JD' hz, by rw [hJ'] at hz; rw [gK hz.2]; positivity⟩)
    (fun z hz h => (small_ret X z hz h).le.trans hac)
    (fun v hv hvV hE h => hconj v hv (by have := small_ret X _ hE h; rwa [X.right _ hvV, green_pt hη hv] at this))
    (fun v hv hvV => by
      have h3 := mV v hv hvV
      constructor
      · intro h
        have h4 := h.2
        rw [X'.right _ h3, green_pt hη' (h1.pos v hv), hlev v hv] at h4
        exact ⟨X.imaps hvV, by rw [X.right _ hvV, green_pt hη hv]; exact h4⟩
      · intro h
        have h4 := h.2
        rw [X.right _ hvV, green_pt hη hv, ← hlev v hv] at h4
        exact ⟨X'.imaps h3, by rw [X'.right _ h3, green_pt hη' (h1.pos v hv)]; exact h4⟩) hann

/-- **The identity** is an invariant marking. -/
theorem Mark.refl {J Far : Set ℂ} (h1 : IsCompact J) (h2 : J ⊆ F.E) (h3 : ∀ z ∈ F.all J, fc y z ∈ F.all J) (h4 : ∀ z ∈ Far, -z ∈ Far) (h5 : ∀ j < p, Disjoint Far (F.D j)) : Mark F F J J Far id id id where
  J_comp := h1
  J_sub := h2
  J'_sub := h2
  fwd := h3
  fwd' := h3
  inv := ⟨continuousOn_id, fun _ hz => hz, continuousOn_id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun γ hγ hP _ _ => Htpy.refl hγ fun t _ _ h => hP t (h3 _ h)⟩
  far_neg := h4
  far_disj := h5
  D_maps := fun _ _ _ hz _ => hz
  S_cont := continuousOn_id
  S_maps := fun _ hz => hz
  ST := fun _ _ => rfl
  TS := fun _ _ => rfl
  S_D := fun _ _ _ hz _ => hz

end

end MLC.Qc

import MlcUnconditional.PathPieces

/-!
# Frames of a renormalization, and invariant markings

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "Invariant markings". No code of Kurik, no result of Jaswal.

* `LevelFrame y p`: the disc `D 0` around the small Julia set of period `p` of `0`, and the discs `D j` that are mapped to it by the `j`-th iterate, with the inverse branches `g j`. The first pull back of `D 0` is `E`, the preimage of `D (p - 1)`.
* `Inv`: a map `T` off the small Julia sets, its lift `Th`, and the comparison of the images of paths under the two. `Inv.comp`, `Inv.inverse`.
-/

open Set Filter Topology Complex

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

lemma fc_eq_iff {y z w : ℂ} : fc y z = fc y w ↔ z = w ∨ z = -w := by
  rw [fc_eq, fc_eq, add_left_inj, sq_eq_sq_iff_eq_or_eq_neg]

lemma continuous_fc' (y : ℂ) : Continuous (fc y) := by simpa using continuous_iter_fc y 1

/-- **The discs around the small Julia sets of one level.** `D j` is mapped to `D 0` by the `j`-th iterate, with the inverse `g j`. -/
structure LevelFrame (y : ℂ) (p : ℕ) where
  D : ℕ → Set ℂ
  g : ℕ → ℂ → ℂ
  two_le : 2 ≤ p
  isOpen : ∀ j < p, IsOpen (D j)
  disj : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (D i) (D j)
  map : ∀ j, j + 1 < p → MapsTo (fc y) (D (j + 1)) (D j)
  g_map : ∀ j < p, MapsTo (g j) (D 0) (D j)
  g_cont : ∀ j < p, ContinuousOn (g j) (D 0)
  iter_g : ∀ j < p, ∀ z ∈ D 0, (fc y)^[j] (g j z) = z
  g_iter : ∀ j < p, ∀ z ∈ D j, g j ((fc y)^[j] z) = z
  val_mem : y ∈ D (p - 1)
  sub : ∀ z, fc y z ∈ D (p - 1) → z ∈ D 0

namespace LevelFrame

variable {y : ℂ} {p : ℕ} (F : LevelFrame y p)

/-- The pull back of the disc under the return map. -/
def E : Set ℂ := fc y ⁻¹' F.D (p - 1)

/-- The part of `D j` that corresponds to a set in `D 0`. -/
def part (C : Set ℂ) (j : ℕ) : Set ℂ := {z ∈ F.D j | (fc y)^[j] z ∈ C}

include F in
lemma pos : 0 < p := by have := F.two_le; omega

lemma isOpen_E : IsOpen F.E := (F.isOpen (p - 1) (by have := F.two_le; omega)).preimage (continuous_fc' y)

lemma E_sub : F.E ⊆ F.D 0 := fun z hz => F.sub z hz

lemma zero_mem_E : (0 : ℂ) ∈ F.E := by
  show fc y 0 ∈ F.D (p - 1)
  rw [fc_eq, zero_pow two_ne_zero, zero_add]; exact F.val_mem

lemma iter_map {j : ℕ} (hj : j < p) : MapsTo (fc y)^[j] (F.D j) (F.D 0) := by
  induction j with
  | zero =>
    intro z hz
    exact hz
  | succ j ih =>
    intro z hz
    rw [Function.iterate_succ_apply]; exact ih (by omega) (F.map j hj hz)

lemma g_zero {z : ℂ} (hz : z ∈ F.D 0) : F.g 0 z = z := F.iter_g 0 F.pos z hz

lemma part_zero {C : Set ℂ} (hC : C ⊆ F.D 0) : F.part C 0 = C := by
  ext z; exact ⟨fun h => h.2, fun h => ⟨hC h, h⟩⟩

lemma part_sub (C : Set ℂ) (j : ℕ) : F.part C j ⊆ F.D j := fun _ h => h.1

lemma part_mono {C C' : Set ℂ} (h : C ⊆ C') (j : ℕ) : F.part C j ⊆ F.part C' j := fun _ hz => ⟨hz.1, h hz.2⟩

lemma g_mem_part {C : Set ℂ} {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D 0) : F.g j z ∈ F.part C j ↔ z ∈ C := by
  constructor
  · rintro ⟨-, h⟩; rwa [F.iter_g j hj z hz] at h
  · exact fun h => ⟨F.g_map j hj hz, by rw [F.iter_g j hj z hz]; exact h⟩

lemma fc_g {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : z ∈ F.D 0) : fc y (F.g (j + 1) z) = F.g j z := by
  have h1 := F.g_map _ hj hz
  have h2 := F.iter_g _ hj z hz
  rw [Function.iterate_succ_apply] at h2
  rw [← F.g_iter j (by omega) _ (F.map j hj h1), h2]

/-- **The preimage of a disc** consists of the next disc and its negative. -/
lemma preimage_part {C : Set ℂ} {j : ℕ} (hj : j + 1 < p) {z : ℂ} : fc y z ∈ F.part C j ↔ z ∈ F.part C (j + 1) ∨ -z ∈ F.part C (j + 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    set u := (fc y)^[j] (fc y z) with hu
    have h3 : u ∈ F.D 0 := F.iter_map (by omega) h1
    have h4 : fc y (F.g (j + 1) u) = fc y z := by rw [F.fc_g hj h3, hu, F.g_iter j (by omega) _ h1]
    have h5 := (F.g_mem_part (C := C) hj h3).2 h2
    rcases fc_eq_iff.1 h4 with e | e
    · exact .inl (e ▸ h5)
    · exact .inr (e ▸ h5)
  · rintro (h | h)
    · exact ⟨F.map j hj h.1, by rw [← Function.iterate_succ_apply]; exact h.2⟩
    · have h1 := F.map j hj h.1
      have h2 := h.2
      rw [Function.iterate_succ_apply] at h2
      rw [fc_neg] at h1 h2
      exact ⟨h1, h2⟩

lemma neg_notMem_D {i j : ℕ} (hi : i + 1 < p) (hj : j + 1 < p) {z : ℂ} (hz : -z ∈ F.D (i + 1)) : z ∉ F.D (j + 1) := fun h => by
  have h1 := F.map i hi hz
  rw [fc_neg] at h1
  have hij : i = j := by
    by_contra hne; exact disjoint_left.1 (F.disj i (by omega) j (by omega) hne) h1 (F.map j hj h)
  subst hij
  have h2 : z = -z := by
    have e1 := F.g_iter _ hi z h
    have e2 := F.g_iter _ hi (-z) hz
    rw [Function.iterate_succ_apply] at e1 e2
    rw [fc_neg] at e2
    exact e1.symm.trans e2
  have h3 : z = 0 := self_eq_neg.1 h2
  subst h3
  have h4 : y ∈ F.D i := by have := F.map i hi h; rwa [fc_eq, zero_pow two_ne_zero, zero_add] at this
  exact disjoint_left.1 (F.disj i (by omega) (p - 1) (by omega) (by omega)) h4 F.val_mem

lemma neg_notMem_E {i : ℕ} (hi : i + 1 < p) {z : ℂ} (hz : -z ∈ F.D (i + 1)) : z ∉ F.E := fun h => by
  have h1 := F.map i hi hz
  rw [fc_neg] at h1
  exact disjoint_left.1 (F.disj i (by omega) (p - 1) (by omega) (by omega)) h1 h

lemma notMem_E {i : ℕ} (hi : i + 1 < p) {z : ℂ} (hz : z ∈ F.D (i + 1)) : z ∉ F.E := fun h =>
  disjoint_left.1 (F.disj (i + 1) hi 0 F.pos (by omega)) hz (F.E_sub h)

lemma isClosed_part {C : Set ℂ} (hC : IsCompact C) (hCD : C ⊆ F.D 0) {j : ℕ} (hj : j < p) : IsClosed (F.part C j) := by
  have : F.part C j = F.g j '' C := by
    ext z; constructor
    · exact fun h => ⟨_, h.2, F.g_iter j hj z h.1⟩
    · rintro ⟨w, hw, rfl⟩; exact (F.g_mem_part hj (hCD hw)).2 hw
  rw [this]; exact (hC.image_of_continuousOn ((F.g_cont j hj).mono hCD)).isClosed

/-- The union of the parts of all discs. -/
def all (C : Set ℂ) : Set ℂ := ⋃ j ∈ Iio p, F.part C j

lemma mem_all {C : Set ℂ} {z : ℂ} : z ∈ F.all C ↔ ∃ j < p, z ∈ F.part C j := by simp [all]

lemma isClosed_all {C : Set ℂ} (hC : IsCompact C) (hCD : C ⊆ F.D 0) : IsClosed (F.all C) :=
  (finite_Iio p).isClosed_biUnion fun _ hj => F.isClosed_part hC hCD hj

lemma cell_D (h : Cell (F.D 0)) {j : ℕ} (hj : j < p) : Cell (F.D j) :=
  h.image (F.g_cont j hj) (F.g_map j hj) (continuous_iter_fc y j).continuousOn (F.iter_map hj) (F.g_iter j hj)

lemma pathConnected_part {C : Set ℂ} (h : IsPathConnected (F.D 0 \ C)) {j : ℕ} (hj : j < p) : IsPathConnected (F.D j \ F.part C j) := by
  have : F.D j \ F.part C j = F.g j '' (F.D 0 \ C) := by
    ext z; constructor
    · exact fun hz => ⟨(fc y)^[j] z, ⟨F.iter_map hj hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩, F.g_iter j hj z hz.1⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨F.g_map j hj hw.1, fun h => hw.2 ((F.g_mem_part hj hw.1).1 h)⟩
  rw [this]; exact h.image' ((F.g_cont j hj).mono sdiff_subset)

end LevelFrame

lemma Cell.neg {S : Set ℂ} (h : Cell S) : Cell {z | -z ∈ S} :=
  h.image (G := fun z => -z) (G' := fun z => -z) continuous_neg.continuousOn (fun z hz => by show - -z ∈ S; rwa [neg_neg]) continuous_neg.continuousOn (fun _ hz => hz) fun z _ => neg_neg z

/-- **An invariant marking**: a map `T` off `P`, its lift `Th` off the preimage of `P`, and the comparison of the images of the paths with ends in the zone `Z`. -/
structure Inv (y y' : ℂ) (P P' Z : Set ℂ) (T Th : ℂ → ℂ) : Prop where
  cont : ContinuousOn T Pᶜ
  maps : MapsTo T Pᶜ P'ᶜ
  hcont : ContinuousOn Th (fc y ⁻¹' P)ᶜ
  semi : ∀ z, fc y z ∉ P → fc y' (Th z) = T (fc y z)
  odd : ∀ z, fc y z ∉ P → Th (-z) = -Th z
  eq : ∀ z ∈ Z, Th z = T z
  paths : ∀ γ : 𝕀 → ℂ, Continuous γ → (∀ t, fc y (γ t) ∉ P) → γ 0 ∈ Z → γ 1 ∈ Z → Htpy P' (Th ∘ γ) (T ∘ γ)

lemma Inv.hmaps {y y' : ℂ} {P P' Z : Set ℂ} {T Th : ℂ → ℂ} (h : Inv y y' P P' Z T Th) {z : ℂ} (hz : fc y z ∉ P) : fc y' (Th z) ∉ P' := by
  rw [h.semi z hz]; exact h.maps hz

/-- **The composition of invariant markings.** -/
theorem Inv.comp {y y₁ y₂ : ℂ} {P P₁ P₂ Z Z₁ : Set ℂ} {T Th T' Th' : ℂ → ℂ} (h : Inv y y₁ P P₁ Z T Th) (h' : Inv y₁ y₂ P₁ P₂ Z₁ T' Th') (hP₁ : ∀ z ∈ P₁, fc y₁ z ∈ P₁) (hZ : MapsTo T Z Z₁) : Inv y y₂ P P₂ Z (T' ∘ T) (Th' ∘ Th) where
  cont := h'.cont.comp h.cont h.maps
  maps := h'.maps.comp h.maps
  hcont := h'.hcont.comp h.hcont fun _ hz => h.hmaps hz
  semi := fun z hz => by simp only [Function.comp_apply]; rw [h'.semi _ (h.hmaps hz), h.semi z hz]
  odd := fun z hz => by simp only [Function.comp_apply]; rw [h.odd z hz, h'.odd _ (h.hmaps hz)]
  eq := fun z hz => by simp only [Function.comp_apply]; rw [h.eq z hz, h'.eq _ (hZ hz)]
  paths := fun γ hγ hP' h0 h1 => by
    have c1 : Continuous (Th ∘ γ) := h.hcont.comp_continuous hγ hP'
    have a1 := h'.paths (Th ∘ γ) c1 (fun t => h.hmaps (hP' t)) (by show Th (γ 0) ∈ _; rw [h.eq _ h0]; exact hZ h0) (by show Th (γ 1) ∈ _; rw [h.eq _ h1]; exact hZ h1)
    have a2 := (h.paths γ hγ hP' h0 h1).map (fun e => h.hmaps (hP' 0) (hP₁ _ e)) (fun e => h.hmaps (hP' 1) (hP₁ _ e)) h'.cont h'.maps
    exact a1.trans a2

/-- **The inverse of an invariant marking.** -/
theorem Inv.inverse {y y' : ℂ} {P P' Z Z' : Set ℂ} {T Th S Sh : ℂ → ℂ} (h : Inv y y' P P' Z T Th) (hP : ∀ z ∈ P, fc y z ∈ P) (hP' : ∀ z ∈ P', fc y' z ∈ P') (hS : ContinuousOn S P'ᶜ) (mS : MapsTo S P'ᶜ Pᶜ) (hSh : ContinuousOn Sh (fc y' ⁻¹' P')ᶜ) (mSh : ∀ z, fc y' z ∉ P' → fc y (Sh z) ∉ P)
    (TS : ∀ z ∉ P', T (S z) = z) (ST : ∀ z ∉ P, S (T z) = z) (TSh : ∀ z, fc y' z ∉ P' → Th (Sh z) = z) (STh : ∀ z, fc y z ∉ P → Sh (Th z) = z) (hZ : ∀ z ∈ Z', fc y' z ∉ P' ∧ S z ∈ Z ∧ fc y (S z) ∉ P) : Inv y' y P' P Z' S Sh := by
  have hTh : ∀ z, fc y' z ∉ P' → fc y (Sh z) = S (fc y' z) := fun z hz => by
    have h1 := h.semi (Sh z) (mSh z hz)
    rw [TSh z hz] at h1
    rw [h1, ST _ (mSh z hz)]
  have hEq : ∀ z ∈ Z', Sh z = S z := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hZ z hz
    have hz' : z ∉ P' := fun e => h1 (hP' z e)
    rw [← STh (S z) h3, h.eq _ h2, TS z hz']
  refine ⟨hS, mS, hSh, hTh, fun z hz => ?_, hEq, fun γ hγ hγP h0 h1 => ?_⟩
  · have h1 := h.odd (Sh z) (mSh z hz)
    rw [TSh z hz] at h1
    rw [← STh (-Sh z) (by rw [fc_neg]; exact mSh z hz), h1]
  · have c1 : Continuous (Sh ∘ γ) := hSh.comp_continuous hγ hγP
    have a1 := h.paths (Sh ∘ γ) c1 (fun t => mSh _ (hγP t)) (by show Sh (γ 0) ∈ _; rw [hEq _ h0]; exact (hZ _ h0).2.1) (by show Sh (γ 1) ∈ _; rw [hEq _ h1]; exact (hZ _ h1).2.1)
    have e1 : Th ∘ (Sh ∘ γ) = γ := funext fun t => TSh _ (hγP t)
    rw [e1] at a1
    have a2 := a1.map (fun e => hγP 0 (hP' _ e)) (fun e => hγP 1 (hP' _ e)) hS mS
    have e2 : S ∘ (T ∘ (Sh ∘ γ)) = Sh ∘ γ := funext fun t => ST _ fun e => mSh _ (hγP t) (hP _ e)
    rw [e2] at a2
    exact a2.symm

end

end MLC.Qc

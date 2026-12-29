import MlcUnconditional.LevelFrames

/-!
# Substitution in the discs of one level

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on substitution. No code of Kurik, no result of Jaswal.

An invariant marking `T` is changed in the closed part `C` of the disc `D 0` to a map `ψ` with the lift `ψh`, and this is transported to the other discs. `subst`, `substLift` are the new map and its lift.

* **`Subst.paths`**: if the images of the paths in the pull back `E` of `D 0` under `ψh` and `ψ` are homotopic, this holds for the images of all paths under the two new maps.
-/

open Set Filter Topology Complex

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

open Classical in
/-- The transported map: `ψ` on `D 0`, its transports on the other discs, and `T` elsewhere. -/
def LevelFrame.subst {y y' : ℂ} {p : ℕ} (F : LevelFrame y p) (F' : LevelFrame y' p) (T ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h : ∃ j < p, z ∈ F.D j then F'.g h.choose (ψ ((fc y)^[h.choose] z)) else T z

open Classical in
/-- The lift of the transported map: `ψh` on `E`, the map on the other discs, its negative on their negatives, and `Th` elsewhere. -/
def LevelFrame.substLift {y y' : ℂ} {p : ℕ} (F : LevelFrame y p) (F' : LevelFrame y' p) (T Th ψ ψh : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ F.E then ψh z else if ∃ j, j + 1 < p ∧ z ∈ F.D (j + 1) then F.subst F' T ψ z else if ∃ j, j + 1 < p ∧ -z ∈ F.D (j + 1) then -F.subst F' T ψ (-z) else Th z

variable {y y' : ℂ} {p : ℕ} {F : LevelFrame y p} {F' : LevelFrame y' p} {T Th ψ ψh : ℂ → ℂ}

lemma subst_on {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) : F.subst F' T ψ z = F'.g j (ψ ((fc y)^[j] z)) := by
  have h : ∃ j < p, z ∈ F.D j := ⟨j, hj, hz⟩
  have e : h.choose = j := by
    by_contra hne; exact disjoint_left.1 (F.disj _ h.choose_spec.1 j hj hne) h.choose_spec.2 hz
  rw [LevelFrame.subst, dite_eq_left h, e]

lemma subst_off {z : ℂ} (hz : ∀ j < p, z ∉ F.D j) : F.subst F' T ψ z = T z := by
  rw [LevelFrame.subst, dite_eq_right]
  rintro ⟨j, hj, h⟩; exact hz j hj h

/-- **The data of a substitution.** `C ⊆ E` is the closed part of `D 0` in which `T` is changed, `A ⊆ C` the set on which the new map need not be defined. `S` is the inverse of `T`. -/
structure Subst (F : LevelFrame y p) (F' : LevelFrame y' p) (P P' Z Far : Set ℂ) (T Th S ψ ψh : ℂ → ℂ) (C C' A A' : Set ℂ) : Prop where
  inv : Inv y y' P P' Z T Th
  far_Z : Far ⊆ Z
  far_disj : ∀ j < p, Disjoint Far (F.D j)
  E_Z : F.E \ C ⊆ Z
  D_Z : ∀ j, j + 1 < p → F.D (j + 1) \ F.part C (j + 1) ⊆ Z
  C_comp : IsCompact C
  C_sub : C ⊆ F.E
  C'_sub : C' ⊆ F'.E
  A_sub : A ⊆ C
  A_closed : IsClosed A
  A'_sub : A' ⊆ C'
  P_sub : P ⊆ F.all C
  P'_sub : P' ⊆ F'.all C'
  Z_neg : ∀ z ∈ Z, ∀ j, j + 1 < p → -z ∉ F.part C (j + 1)
  pull_C : ∀ z ∈ F.E, fc y z ∈ F.part C (p - 1) → z ∈ C
  ann : IsPathConnected (F.D 0 \ C)
  cell : Cell (F.D 0)
  cell' : Cell (F'.D 0)
  conj : ∀ j, j + 1 < p → ∀ z ∈ F.D (j + 1), z ∉ P → fc y' (T z) = T (fc y z)
  D_maps : ∀ j < p, ∀ z ∈ F.D j, z ∉ P → T z ∈ F'.D j
  S_cont : ContinuousOn S P'ᶜ
  S_maps : MapsTo S P'ᶜ Pᶜ
  ST : ∀ z ∉ P, S (T z) = z
  TS : ∀ z ∉ P', T (S z) = z
  S_D : ∀ j < p, ∀ z ∈ F'.D j, z ∉ P' → S z ∈ F.D j
  S_C : ∀ j < p, ∀ z ∈ F'.part C' j, z ∉ P' → S z ∈ F.part C j
  ψ_cont : ContinuousOn ψ (F.D 0 \ A)
  ψ_maps : MapsTo ψ (F.D 0 \ A) (F'.D 0 \ A')
  ψ_eq : ∀ z ∈ F.D 0 \ C, ψ z = T z
  ψh_cont : ContinuousOn ψh (F.E \ fc y ⁻¹' F.part A (p - 1))
  ψh_semi : ∀ z ∈ F.E, fc y z ∉ F.part A (p - 1) → fc y' (ψh z) = F'.g (p - 1) (ψ ((fc y)^[p - 1] (fc y z)))
  ψh_eq : ∀ z ∈ F.E, fc y z ∉ F.part C (p - 1) → ψh z = Th z
  ψh_odd : ∀ z ∈ F.E, fc y z ∉ F.part A (p - 1) → ψh (-z) = -ψh z

namespace Subst

variable {P P' Z Far C C' A A' : Set ℂ} {S : ℂ → ℂ} (H : Subst F F' P P' Z Far T Th S ψ ψh C C' A A')

include H

lemma C_D : C ⊆ F.D 0 := H.C_sub.trans F.E_sub

lemma notMem_P {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) (hC : z ∉ F.part C j) : z ∉ P := fun h => by
  obtain ⟨i, hi, h1⟩ := F.mem_all.1 (H.P_sub h)
  by_cases hij : i = j
  · subst hij; exact hC h1
  · exact disjoint_left.1 (F.disj i hi j hj hij) h1.1 hz

/-- `T` is transported on the discs. -/
lemma T_transport {j : ℕ} (hj : j < p) {z : ℂ} (hz : z ∈ F.D j) (hC : z ∉ F.part C j) : T z = F'.g j (T ((fc y)^[j] z)) := by
  have key : ∀ j < p, ∀ z ∈ F.D j, z ∉ F.part C j → (fc y')^[j] (T z) = T ((fc y)^[j] z) := fun j => by
    induction j with
    | zero => exact fun _ z _ _ => rfl
    | succ j ih =>
      intro hj z hz hC
      have h1 : fc y z ∉ F.part C j := fun h => hC ⟨hz, by rw [Function.iterate_succ_apply]; exact h.2⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, H.conj j hj z hz (H.notMem_P hj hz hC), ih (by omega) _ (F.map j hj hz) h1]
  rw [← key j hj z hz hC, F'.g_iter j hj _ (H.D_maps j hj z hz (H.notMem_P hj hz hC))]

/-- The new map is the old one off the changed parts. -/
lemma subst_eq {z : ℂ} (hz : z ∉ F.all C) : F.subst F' T ψ z = T z := by
  by_cases h : ∃ j < p, z ∈ F.D j
  · obtain ⟨j, hj, h⟩ := h
    have hC : z ∉ F.part C j := fun e => hz (F.mem_all.2 ⟨j, hj, e⟩)
    rw [subst_on hj h, H.ψ_eq _ ⟨F.iter_map hj h, fun e => hC ⟨h, e⟩⟩, ← H.T_transport hj h hC]
  · push Not at h; exact subst_off h

lemma fc_part_iff {B : Set ℂ} {z : ℂ} (hz : z ∈ F.E) : fc y z ∈ F.all B ↔ fc y z ∈ F.part B (p - 1) := by
  have hp := F.pos
  rw [F.mem_all]
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases e : j = p - 1
    · rwa [e] at h
    · exact absurd hz (disjoint_left.1 (F.disj j hj (p - 1) (by omega) e) h.1)
  · exact fun h => ⟨p - 1, by omega, h⟩

/-- The preimage of the union of the parts. -/
lemma fc_all_iff {B : Set ℂ} {z : ℂ} : fc y z ∈ F.all B ↔ fc y z ∈ F.part B (p - 1) ∨ ∃ j, j + 1 < p ∧ (z ∈ F.part B (j + 1) ∨ -z ∈ F.part B (j + 1)) := by
  have hp := F.pos
  rw [F.mem_all]
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases e : j = p - 1
    · rw [e] at h; exact .inl h
    · exact .inr ⟨j, by omega, (F.preimage_part (by omega)).1 h⟩
  · rintro (h | ⟨j, hj, h⟩)
    · exact ⟨p - 1, by omega, h⟩
    · exact ⟨j, by omega, (F.preimage_part hj).2 h⟩

lemma lift_E {z : ℂ} (hz : z ∈ F.E) : F.substLift F' T Th ψ ψh z = ψh z := by rw [LevelFrame.substLift, ite_eq_left hz]

lemma lift_D {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : z ∈ F.D (j + 1)) : F.substLift F' T Th ψ ψh z = F.subst F' T ψ z := by
  rw [LevelFrame.substLift, ite_eq_right (F.notMem_E hj hz), ite_eq_left ⟨j, hj, hz⟩]

lemma lift_neg {j : ℕ} (hj : j + 1 < p) {z : ℂ} (hz : -z ∈ F.D (j + 1)) : F.substLift F' T Th ψ ψh z = -F.subst F' T ψ (-z) := by
  rw [LevelFrame.substLift, ite_eq_right (F.neg_notMem_E hj hz), ite_eq_right, ite_eq_left ⟨j, hj, hz⟩]
  rintro ⟨i, hi, h⟩; exact F.neg_notMem_D hj hi hz h

/-- The new lift is the old one off the preimage of the changed parts. -/
lemma lift_eq_old {z : ℂ} (hz : fc y z ∉ F.all C) : F.substLift F' T Th ψ ψh z = Th z := by
  have hP : fc y z ∉ P := fun h => hz (H.P_sub h)
  have key : ∀ j, j + 1 < p → ∀ w ∈ F.D (j + 1), fc y w ∉ F.all C → F.subst F' T ψ w = Th w := fun j hj w hw hwC => by
    have h1 : w ∉ F.part C (j + 1) := fun e => hwC (H.fc_all_iff.2 (.inr ⟨j, hj, .inl e⟩))
    have h2 : w ∉ F.all C := fun e => by
      obtain ⟨i, hi, h⟩ := F.mem_all.1 e
      by_cases hij : i = j + 1
      · subst hij; exact h1 h
      · exact disjoint_left.1 (F.disj i hi (j + 1) hj hij) h.1 hw
    rw [H.subst_eq h2, H.inv.eq w (H.D_Z j hj ⟨hw, h1⟩)]
  by_cases h : z ∈ F.E
  · rw [H.lift_E h]; exact H.ψh_eq z h fun e => hz ((H.fc_part_iff h).2 e)
  by_cases h1 : ∃ j, j + 1 < p ∧ z ∈ F.D (j + 1)
  · obtain ⟨j, hj, h1⟩ := h1
    rw [H.lift_D hj h1, key j hj z h1 hz]
  by_cases h2 : ∃ j, j + 1 < p ∧ -z ∈ F.D (j + 1)
  · obtain ⟨j, hj, h2⟩ := h2
    rw [H.lift_neg hj h2, key j hj _ h2 (by rw [fc_neg]; exact hz), H.inv.odd z hP, neg_neg]
  · rw [LevelFrame.substLift, ite_eq_right h, ite_eq_right h1, ite_eq_right h2]

lemma all_mono {B B' : Set ℂ} (h : B ⊆ B') : F.all B ⊆ F.all B' := fun z hz => by
  obtain ⟨j, hj, h1⟩ := F.mem_all.1 hz
  exact F.mem_all.2 ⟨j, hj, F.part_mono h j h1⟩

omit H in
lemma all_mono' {B B' : Set ℂ} (h : B ⊆ B') : F'.all B ⊆ F'.all B' := fun z hz => by
  obtain ⟨j, hj, h1⟩ := F'.mem_all.1 hz
  exact F'.mem_all.2 ⟨j, hj, F'.part_mono h j h1⟩

/-- Points of the negatives of the discs are off the discs and `E`. -/
lemma neg_notMem_all {i : ℕ} (hi : i + 1 < p) {z : ℂ} (hz : -z ∈ F.D (i + 1)) : z ∉ F.all C := fun h => by
  obtain ⟨j, hj, h1⟩ := F.mem_all.1 h
  rcases j with - | j
  · rw [F.part_zero H.C_D] at h1; exact F.neg_notMem_E hi hz (H.C_sub h1)
  · exact F.neg_notMem_D hi hj hz h1.1

/-- `T` takes points off the changed parts to points off the changed parts. -/
lemma T_notMem {z : ℂ} (hz : z ∉ F.all C) : T z ∉ F'.all C' := fun h => by
  have hP : z ∉ P := fun e => hz (H.P_sub e)
  obtain ⟨j, hj, h1⟩ := F'.mem_all.1 h
  have h2 := H.S_C j hj _ h1 (H.inv.maps hP)
  rw [H.ST z hP] at h2
  exact hz (F.mem_all.2 ⟨j, hj, h2⟩)

lemma Th_notMem {z : ℂ} (hz : z ∉ F.all C) (hz' : fc y z ∉ F.all C) : Th z ∉ F'.all C' := fun h => by
  have hP : fc y z ∉ P := fun e => hz' (H.P_sub e)
  by_cases hE : z ∈ F.E
  · have h1 : z ∈ F.E \ C := ⟨hE, fun e => hz (F.mem_all.2 ⟨0, F.pos, by rw [F.part_zero H.C_D]; exact e⟩)⟩
    rw [H.inv.eq z (H.E_Z h1)] at h; exact H.T_notMem hz h
  obtain ⟨j, hj, h1⟩ := F'.mem_all.1 h
  rcases j with - | j
  · rw [F'.part_zero (H.C'_sub.trans F'.E_sub)] at h1
    have h2 : fc y' (Th z) ∈ F'.D (p - 1) := H.C'_sub h1
    rw [H.inv.semi z hP] at h2
    have h3 := H.S_D (p - 1) (by have := F.two_le; omega) _ h2 (H.inv.maps hP)
    rw [H.ST _ hP] at h3
    exact hE h3
  · have h2 := (F'.preimage_part hj).2 (.inl h1)
    rw [H.inv.semi z hP] at h2
    exact H.T_notMem hz' (F'.mem_all.2 ⟨j, by omega, h2⟩)

/-- **The comparison of the paths outside** of the changed parts. -/
theorem paths_out {O : Set ℂ} (hO : O ⊆ F'.all C') {ret : ℂ → ℂ} (r1 : ContinuousOn ret P'ᶜ) (r2 : MapsTo ret P'ᶜ Oᶜ) (r3 : ∀ z ∉ F'.all C', ret z = z)
    (hsubc : ContinuousOn (F.subst F' T ψ) (F.all A)ᶜ) (hliftc : ContinuousOn (F.substLift F' T Th ψ ψh) (fc y ⁻¹' F.all A)ᶜ) (hA : ∀ z ∈ F.all A, fc y z ∈ F.all A)
    {γ : ℝ → ℂ} (hγ : Continuous γ) (hγA : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ F.all C ∧ fc y (γ t) ∉ F.all A ∧ F.substLift F' T Th ψ ψh (γ t) ∉ O ∧ F.subst F' T ψ (γ t) ∉ O) (h0 : γ 0 ∈ Z) (h1 : γ 1 ∈ Z) :
    Htpy O (piece (F.substLift F' T Th ψ ψh ∘ γ) 0 1) (piece (F.subst F' T ψ ∘ γ) 0 1) := by
  set R := F.subst F' T ψ with hR
  set Rh := F.substLift F' T Th ψ ψh with hRh
  have AC : F.all A ⊆ F.all C := H.all_mono H.A_sub
  let X : {j // j + 1 < p} → Set ℂ := fun j => {z | -z ∈ F.D (j.1 + 1)}
  let X₁ : {j // j + 1 < p} → Set ℂ := fun j => {z | -z ∈ F.part C (j.1 + 1)}
  have fin : Finite {j // j + 1 < p} := Finite.of_injective (fun j => (⟨j.1, by omega⟩ : Fin p)) fun a b h => Subtype.ext (Fin.mk.inj_iff.1 h)
  have Xmem : ∀ {z}, z ∈ ⋃ j, X₁ j ↔ ∃ j, j + 1 < p ∧ -z ∈ F.part C (j + 1) := fun {z} => by
    rw [mem_iUnion]; exact ⟨fun ⟨j, h⟩ => ⟨j.1, j.2, h⟩, fun ⟨j, h, h'⟩ => ⟨⟨j, h⟩, h'⟩⟩
  -- the zone does not meet the parts
  have hZ : ∀ z ∈ Z, z ∉ F.all C → z ∉ ⋃ j, X₁ j := fun z hz hzC h => by
    obtain ⟨j, hj, h2⟩ := Xmem.1 h
    exact H.Z_neg z hz j hj h2
  obtain ⟨δ, δc, δ0, δ1, δm, δΦ⟩ := exists_push hγ (X := X) (X₁ := X₁) (fun j => (F.isOpen _ j.2).preimage continuous_neg)
    (fun i j hij => disjoint_left.2 fun z hi hj => disjoint_left.1 (F.disj _ i.2 _ j.2 fun e => hij (Subtype.ext (by omega))) hi hj)
    (isClosed_iUnion_of_finite fun j => (F.isClosed_part H.C_comp H.C_D j.2).preimage continuous_neg) (fun j z hz => hz.1)
    (fun j => by
      have h2 := (F.pathConnected_part H.ann j.2).image (f := fun z => -z) continuous_neg
      have e : (fun z : ℂ => -z) '' (F.D (j.1 + 1) \ F.part C (j.1 + 1)) = X j \ X₁ j := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨by show - -w ∈ F.D (j.1 + 1); rw [neg_neg]; exact hw.1, by show - -w ∉ F.part C (j.1 + 1); rw [neg_neg]; exact hw.2⟩
        · exact fun hz => ⟨-z, ⟨hz.1, hz.2⟩, neg_neg z⟩
      rwa [e] at h2)
    (hZ _ h0 (hγA 0 ⟨le_rfl, zero_le_one⟩).1) (hZ _ h1 (hγA 1 ⟨zero_le_one, le_rfl⟩).1)
  -- the new path
  have δC : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∉ F.all C := fun t ht => by
    rcases (δm t ht).2 with ⟨s, hs, e⟩ | ⟨j, hj⟩
    · rw [← e]; exact (hγA s hs).1
    · exact H.neg_notMem_all j.2 hj
  have δf : ∀ t ∈ Icc (0 : ℝ) 1, fc y (δ t) ∉ F.all C := fun t ht h => by
    rcases H.fc_all_iff.1 h with h | ⟨j, hj, h | h⟩
    · exact δC t ht (F.mem_all.2 ⟨0, F.pos, by rw [F.part_zero H.C_D]; exact H.pull_C _ h.1 h⟩)
    · exact δC t ht (F.mem_all.2 ⟨j + 1, hj, h⟩)
    · exact (δm t ht).1 (Xmem.2 ⟨j, hj, h⟩)
  have im : ∀ {z}, z ∈ γ '' Icc (0 : ℝ) 1 → z ∉ F.all C ∧ fc y z ∉ F.all A ∧ Rh z ∉ O ∧ R z ∉ O := fun {z} ⟨t, ht, e⟩ => e ▸ hγA t ht
  have I0 : ∀ t : 𝕀, (0 : ℝ) + t * (1 - 0) ∈ Icc (0 : ℝ) 1 := piece_time zero_le_one
  -- the images under the lift
  have s1 := δΦ Rh O (hliftc.mono fun z hz => (im hz).2.1) (fun t ht => (hγA t ht).2.2.1) fun j α β hα hβ mα mβ e0 e1 => by
    have hm : ∀ z ∈ X j, fc y z ∉ F.all A → Rh z ∈ {w | -w ∈ F'.D (j.1 + 1)} := fun z hz hzA => by
      show -Rh z ∈ F'.D (j.1 + 1)
      rw [hRh, H.lift_neg j.2 hz, neg_neg, subst_on j.2 hz]
      refine F'.g_map _ j.2 (H.ψ_maps ⟨F.iter_map j.2 hz, fun e => hzA (H.fc_all_iff.2 (.inr ⟨j.1, j.2, .inr ⟨hz, e⟩⟩))⟩).1
    have βA : ∀ t, fc y (β t) ∉ F.all A := fun t h => by
      rcases H.fc_all_iff.1 h with h | ⟨i, hi, h | h⟩
      · exact F.neg_notMem_E j.2 (mβ t).1 h.1
      · exact F.neg_notMem_D j.2 hi (mβ t).1 h.1
      · have hij : i = j.1 := by
          by_contra hne; exact disjoint_left.1 (F.disj _ hi _ j.2 (by omega)) h.1 (mβ t).1
        subst hij; exact (mβ t).2 (F.part_mono H.A_sub _ h)
    refine (F'.cell_D H.cell' j.2).neg.htpy (disjoint_left.2 fun w hw hwO => ?_) (hliftc.comp_continuous hα fun t => (im (mα t).2).2.1) (hliftc.comp_continuous hβ βA) (fun t => hm _ (mα t).1 (im (mα t).2).2.1) (fun t => hm _ (mβ t).1 (βA t)) (congrArg Rh e0) (congrArg Rh e1)
    obtain ⟨i, hi, h⟩ := F'.mem_all.1 (hO hwO)
    rcases i with - | i
    · rw [F'.part_zero (H.C'_sub.trans F'.E_sub)] at h; exact F'.neg_notMem_E j.2 hw (H.C'_sub h)
    · exact F'.neg_notMem_D j.2 hi hw h.1
  -- the images under the map
  have s2 := δΦ R O (hsubc.mono fun z hz h => (im hz).1 (AC h)) (fun t ht => (hγA t ht).2.2.2) fun j α β hα hβ mα mβ e0 e1 => by
    have hX : ∀ z ∈ X j, z ∉ F.all C := fun z hz => H.neg_notMem_all j.2 hz
    have h2 : Htpy (X j)ᶜ α β := (F.cell_D H.cell j.2).neg.htpy (disjoint_left.2 fun z hz (h : z ∈ (X j)ᶜ) => h hz) hα hβ (fun t => (mα t).1) (fun t => (mβ t).1) e0 e1
    refine h2.map (not_not_intro (mα 0).1) (not_not_intro (mα 1).1) (G := R) (hsubc.mono fun z hz h => hX z (not_not.1 hz) (AC h)) fun z hz h => ?_
    rw [hR, H.subst_eq (hX z (not_not.1 hz))] at h
    exact H.T_notMem (hX z (not_not.1 hz)) (hO h)
  -- the comparison for the old maps
  have s3 := H.inv.paths (piece δ 0 1) (by unfold piece; fun_prop) (fun t h => δf _ (I0 t) (H.P_sub h)) (by rw [piece_zero, δ0]; exact h0) (by rw [piece_one, δ1]; exact h1)
  have hTP : ∀ t ∈ Icc (0 : ℝ) 1, Th (δ t) ∉ P' := fun t ht h => H.Th_notMem (δC t ht) (δf t ht) (H.P'_sub h)
  have s4 := s3.map (by show Th (piece δ 0 1 0) ∉ P'; rw [piece_zero]; exact hTP 0 ⟨le_rfl, zero_le_one⟩) (by show Th (piece δ 0 1 1) ∉ P'; rw [piece_one]; exact hTP 1 ⟨zero_le_one, le_rfl⟩) r1 r2
  have e1 : ret ∘ (Th ∘ piece δ 0 1) = piece (Rh ∘ δ) 0 1 := funext fun t => by
    show ret (Th (δ _)) = Rh (δ _)
    rw [r3 _ (H.Th_notMem (δC _ (I0 t)) (δf _ (I0 t))), hRh, H.lift_eq_old (δf _ (I0 t))]
  have e2 : ret ∘ (T ∘ piece δ 0 1) = piece (R ∘ δ) 0 1 := funext fun t => by
    show ret (T (δ _)) = R (δ _)
    rw [r3 _ (H.T_notMem (δC _ (I0 t))), hR, H.subst_eq (δC _ (I0 t))]
  rw [e1, e2] at s4
  exact (s1.trans s4).trans s2.symm

/-- **The comparison of the paths.** -/
theorem paths {O Z₀ : Set ℂ} (hO : O ⊆ F'.all C') {ret : ℂ → ℂ} (r1 : ContinuousOn ret P'ᶜ) (r2 : MapsTo ret P'ᶜ Oᶜ) (r3 : ∀ z ∉ F'.all C', ret z = z)
    (hsubc : ContinuousOn (F.subst F' T ψ) (F.all A)ᶜ) (hliftc : ContinuousOn (F.substLift F' T Th ψ ψh) (fc y ⁻¹' F.all A)ᶜ) (hA : ∀ z ∈ F.all A, fc y z ∈ F.all A)
    (hloc : ∀ δ : 𝕀 → ℂ, Continuous δ → (∀ t, δ t ∈ F.E ∧ fc y (δ t) ∉ F.all A ∧ F.substLift F' T Th ψ ψh (δ t) ∉ O ∧ F.subst F' T ψ (δ t) ∉ O) → δ 0 ∈ F.E \ C ∪ Z₀ → δ 1 ∈ F.E \ C ∪ Z₀ → Htpy O (F.substLift F' T Th ψ ψh ∘ δ) (F.subst F' T ψ ∘ δ)) (hZ₀ : Z₀ ⊆ C)
    {γ : ℝ → ℂ} (hγ : Continuous γ) (hγA : ∀ t ∈ Icc (0 : ℝ) 1, fc y (γ t) ∉ F.all A ∧ F.substLift F' T Th ψ ψh (γ t) ∉ O ∧ F.subst F' T ψ (γ t) ∉ O)
    (h0 : γ 0 ∈ Far ∪ (F.E \ C) ∪ Z₀ ∪ ⋃ j ∈ {j | j + 1 < p}, F.D (j + 1)) (h1 : γ 1 ∈ Far ∪ (F.E \ C) ∪ Z₀ ∪ ⋃ j ∈ {j | j + 1 < p}, F.D (j + 1)) :
    Htpy O (piece (F.substLift F' T Th ψ ψh ∘ γ) 0 1) (piece (F.subst F' T ψ ∘ γ) 0 1) := by
  set R := F.subst F' T ψ with hR
  set Rh := F.substLift F' T Th ψ ψh with hRh
  have hCc : IsClosed (F.all C) := F.isClosed_all H.C_comp H.C_D
  have hp := F.two_le
  -- the cover: the outside, `E` and the other discs
  let U : ℕ → Set ℂ := fun j => if j = 0 then F.E else if j < p then F.D j else if j = p then (F.all C)ᶜ else ∅
  have U0 : U 0 = F.E := ite_eq_left rfl
  have UD : ∀ j, j + 1 < p → U (j + 1) = F.D (j + 1) := fun j hj => by
    show (if j + 1 = 0 then F.E else if j + 1 < p then F.D (j + 1) else if j + 1 = p then (F.all C)ᶜ else ∅) = _
    rw [ite_eq_right (by omega), ite_eq_left hj]
  have Uout : U p = (F.all C)ᶜ := by
    show (if p = 0 then F.E else if p < p then F.D p else if p = p then (F.all C)ᶜ else ∅) = _
    rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl p), ite_eq_left rfl]
  have cases_U : ∀ j, (j = 0) ∨ (∃ i, j = i + 1 ∧ i + 1 < p) ∨ j = p ∨ U j = ∅ := fun j => by
    rcases j with - | i
    · exact .inl rfl
    · by_cases h : i + 1 < p
      · exact .inr (.inl ⟨i, rfl, h⟩)
      · by_cases h' : i + 1 = p
        · exact .inr (.inr (.inl h'))
        · refine .inr (.inr (.inr ?_))
          show (if i + 1 = 0 then F.E else if i + 1 < p then F.D (i + 1) else if i + 1 = p then (F.all C)ᶜ else ∅) = _
          rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right h']
  set G : Set ℂ := Far ∪ (F.E \ C) ∪ Z₀ ∪ ⋃ j ∈ {j | j + 1 < p}, F.D (j + 1) with hG
  have GD : ∀ j, j + 1 < p → ∀ z ∈ F.D (j + 1), z ∈ G := fun j hj z hz => .inr (mem_iUnion₂.2 ⟨j, hj, hz⟩)
  have GE : ∀ z ∈ F.E, z ∉ F.all C → z ∈ G := fun z hz hzC => .inl (.inl (.inr ⟨hz, fun h => hzC (F.mem_all.2 ⟨0, F.pos, by rw [F.part_zero H.C_D]; exact h⟩)⟩))
  have G_E : ∀ z ∈ G, z ∈ F.E → z ∈ F.E \ C ∪ Z₀ := fun z hz hE => by
    rcases hz with ((h | h) | h) | h
    · exact absurd (F.E_sub hE) (disjoint_left.1 (H.far_disj 0 F.pos) h)
    · exact .inl h
    · exact .inr h
    · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      exact absurd hE (F.notMem_E hj h)
  have G_out : ∀ z ∈ G, z ∉ F.all C → z ∈ Z := fun z hz hC => by
    rcases hz with ((h | h) | h) | h
    · exact H.far_Z h
    · exact H.E_Z h
    · exact absurd (F.mem_all.2 ⟨0, F.pos, by rw [F.part_zero H.C_D]; exact hZ₀ h⟩) hC
    · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      exact H.D_Z j hj ⟨h, fun e => hC (F.mem_all.2 ⟨j + 1, hj, e⟩)⟩
  have γA : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ F.all A := fun t ht h => (hγA t ht).1 (hA _ h)
  refine pieces hγ (U := U) (fun j => ?_) (fun t ht => ?_) (E := G) (fun i j hij t ht hi hj => ?_) (R := fun a b => Htpy O (piece (Rh ∘ γ) a b) (piece (R ∘ γ) a b)) (fun a b c ha hab hbc hc _ _ r r' => Htpy.concat hab hbc (hγA b ⟨ha.trans hab.le, hbc.le.trans hc⟩).2.1 r r') (fun j a b ha hab hb hGa hGb hU => ?_) h0 h1
  · rcases cases_U j with rfl | ⟨i, rfl, hi⟩ | rfl | h
    · rw [U0]; exact F.isOpen_E
    · rw [UD i hi]; exact F.isOpen _ hi
    · rw [Uout]; exact hCc.isOpen_compl
    · rw [h]; exact isOpen_empty
  · by_cases h : γ t ∈ F.all C
    · obtain ⟨j, hj, h⟩ := F.mem_all.1 h
      rcases j with - | i
      · exact ⟨0, by rw [U0]; rw [F.part_zero H.C_D] at h; exact H.C_sub h⟩
      · exact ⟨i + 1, by rw [UD i hj]; exact h.1⟩
    · exact ⟨p, by rw [Uout]; exact h⟩
  · -- points in two sets
    rcases cases_U i with ei | ⟨i, rfl, hi'⟩ | ei | ei
    · rcases cases_U j with ej | ⟨j, rfl, hj'⟩ | ej | ej
      · exact absurd (ei.trans ej.symm) hij
      · rw [UD j hj'] at hj; exact GD j hj' _ hj
      · rw [ei, U0] at hi; rw [ej, Uout] at hj; exact GE _ hi hj
      · rw [ej] at hj; exact absurd hj (notMem_empty _)
    · rw [UD i hi'] at hi; exact GD i hi' _ hi
    · rcases cases_U j with ej | ⟨j, rfl, hj'⟩ | ej | ej
      · rw [ej, U0] at hj; rw [ei, Uout] at hi; exact GE _ hj hi
      · rw [UD j hj'] at hj; exact GD j hj' _ hj
      · exact absurd (ei.trans ej.symm) hij
      · rw [ej] at hj; exact absurd hj (notMem_empty _)
    · rw [ei] at hi; exact absurd hi (notMem_empty _)
  · have tm : ∀ t : 𝕀, a + t * (b - a) ∈ Icc a b := piece_time hab.le
    have tI : ∀ t ∈ Icc a b, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
    have ca : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have cb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    rcases cases_U j with rfl | ⟨i, rfl, hi⟩ | rfl | h
    · -- in `E`
      rw [U0] at hU
      refine hloc (fun t => γ (a + t * (b - a))) (by fun_prop) (fun t => ⟨hU _ (tm t), hγA _ (tI _ (tm t))⟩) ?_ ?_
      · have := G_E _ hGa (hU a ca); simpa using this
      · have := G_E _ hGb (hU b cb); simpa using this
    · -- in another disc the two maps agree
      rw [UD i hi] at hU
      have e : piece (Rh ∘ γ) a b = piece (R ∘ γ) a b := funext fun t => H.lift_D hi (hU _ (tm t))
      rw [e]
      exact Htpy.refl (hsubc.comp_continuous (f := fun t : 𝕀 => γ (a + t * (b - a))) (by fun_prop) fun t => γA _ (tI _ (tm t))) fun t _ _ => (hγA _ (tI _ (tm t))).2.2
    · -- outside
      rw [Uout] at hU
      have q0 : γ a ∈ Z := G_out _ hGa (hU a ca)
      have q1 : γ b ∈ Z := G_out _ hGb (hU b cb)
      have e : ∀ Φ : ℂ → ℂ, piece (Φ ∘ γ) a b = piece (Φ ∘ fun t => γ (a + t * (b - a))) 0 1 := fun Φ => funext fun t => by simp [piece]
      rw [e, e]
      refine H.paths_out hO r1 r2 r3 hsubc hliftc hA (by fun_prop) (fun t ht => ?_) (by simpa using q0) (by simpa using q1)
      exact ⟨hU _ (tm ⟨t, ht⟩), hγA _ (tI _ (tm ⟨t, ht⟩))⟩
    · rw [h] at hU; exact absurd (hU a ca) (notMem_empty _)

lemma A_D : A ⊆ F.D 0 := H.A_sub.trans H.C_D

/-- The new map is continuous. -/
theorem subst_cont : ContinuousOn (F.subst F' T ψ) (F.all A)ᶜ := by
  intro z hz
  by_cases h : z ∈ F.all C
  · obtain ⟨j, hj, h⟩ := F.mem_all.1 h
    have hzA : (fc y)^[j] z ∈ F.D 0 \ A := ⟨F.iter_map hj h.1, fun e => hz (F.mem_all.2 ⟨j, hj, h.1, e⟩)⟩
    have o : IsOpen (F.D 0 \ A) := (F.isOpen 0 F.pos).sdiff H.A_closed
    have c1 : ContinuousAt ψ ((fc y)^[j] z) := H.ψ_cont.continuousAt (o.mem_nhds hzA)
    have c2 : ContinuousAt (F'.g j) (ψ ((fc y)^[j] z)) := (F'.g_cont j hj).continuousAt ((F'.isOpen 0 F'.pos).mem_nhds (H.ψ_maps hzA).1)
    have c3 : ContinuousAt (fun w => F'.g j (ψ ((fc y)^[j] w))) z := ContinuousAt.comp (g := F'.g j) (f := fun w => ψ ((fc y)^[j] w)) c2 (ContinuousAt.comp (g := ψ) (f := (fc y)^[j]) c1 (continuous_iter_fc y j).continuousAt)
    refine (c3.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [(F.isOpen j hj).mem_nhds h.1] with w hw using subst_on hj hw
  · have o : (F.all C)ᶜ ∈ 𝓝 z := (F.isClosed_all H.C_comp H.C_D).isOpen_compl.mem_nhds h
    have c1 : ContinuousAt T z := (H.inv.cont.mono (compl_subset_compl.2 H.P_sub)).continuousAt o
    refine (c1.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [o] with w hw using H.subst_eq hw

/-- The new lift is continuous. -/
theorem substLift_cont : ContinuousOn (F.substLift F' T Th ψ ψh) (fc y ⁻¹' F.all A)ᶜ := by
  intro z hz
  have cD : ∀ j, j + 1 < p → ∀ w ∈ F.D (j + 1), fc y w ∉ F.all A → ContinuousAt (F.subst F' T ψ) w := fun j hj w hw hA => by
    have h1 : w ∉ F.all A := fun e => by
      obtain ⟨i, hi, h⟩ := F.mem_all.1 e
      have hij : i = j + 1 := by by_contra hne; exact disjoint_left.1 (F.disj i hi _ hj hne) h.1 hw
      subst hij; exact hA (H.fc_all_iff.2 (.inr ⟨j, hj, .inl h⟩))
    have o : (F.all A)ᶜ ∈ 𝓝 w := (F.isClosed_all (H.C_comp.of_isClosed_subset H.A_closed H.A_sub) H.A_D).isOpen_compl.mem_nhds h1
    exact H.subst_cont.continuousAt o
  by_cases h : fc y z ∈ F.all C
  · rcases H.fc_all_iff.1 h with h | ⟨j, hj, h | h⟩
    · have hE : z ∈ F.E := h.1
      have o : IsOpen (F.E \ fc y ⁻¹' F.part A (p - 1)) := F.isOpen_E.sdiff ((F.isClosed_part (H.C_comp.of_isClosed_subset H.A_closed H.A_sub) H.A_D (by have := F.pos; omega)).preimage (continuous_fc' y))
      have c1 : ContinuousAt ψh z := H.ψh_cont.continuousAt (o.mem_nhds ⟨hE, fun e => hz ((H.fc_part_iff hE).2 e)⟩)
      refine (c1.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [F.isOpen_E.mem_nhds hE] with w hw using H.lift_E hw
    · refine ((cD j hj z h.1 hz).congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [(F.isOpen _ hj).mem_nhds h.1] with w hw using H.lift_D hj hw
    · have c1 : ContinuousAt (fun w => -F.subst F' T ψ (-w)) z := by
        have c2 := cD j hj (-z) h.1 (by rw [fc_neg]; exact hz)
        exact (ContinuousAt.comp (g := F.subst F' T ψ) (f := fun w => -w) c2 continuous_neg.continuousAt).neg
      refine (c1.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [((F.isOpen _ hj).preimage continuous_neg).mem_nhds h.1] with w hw using H.lift_neg hj hw
  · have o : (fc y ⁻¹' F.all C)ᶜ ∈ 𝓝 z := ((F.isClosed_all H.C_comp H.C_D).preimage (continuous_fc' y)).isOpen_compl.mem_nhds h
    have c1 : ContinuousAt Th z := (H.inv.hcont.mono (compl_subset_compl.2 (preimage_mono H.P_sub))).continuousAt o
    refine (c1.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [o] with w hw using H.lift_eq_old hw

theorem subst_maps : MapsTo (F.subst F' T ψ) (F.all A)ᶜ (F'.all A')ᶜ := by
  intro z hz h
  by_cases hC : z ∈ F.all C
  · obtain ⟨j, hj, h1⟩ := F.mem_all.1 hC
    have h2 := H.ψ_maps ⟨F.iter_map hj h1.1, fun e => hz (F.mem_all.2 ⟨j, hj, h1.1, e⟩)⟩
    rw [subst_on hj h1.1] at h
    obtain ⟨i, hi, h3⟩ := F'.mem_all.1 h
    have h4 := F'.g_map j hj h2.1
    have hij : i = j := by by_contra hne; exact disjoint_left.1 (F'.disj i hi j hj hne) h3.1 h4
    subst hij
    exact h2.2 ((F'.g_mem_part hi h2.1).1 h3)
  · rw [H.subst_eq hC] at h
    obtain ⟨i, hi, h3⟩ := F'.mem_all.1 h
    exact H.T_notMem hC (F'.mem_all.2 ⟨i, hi, F'.part_mono H.A'_sub i h3⟩)

theorem substLift_semi {z : ℂ} (hz : fc y z ∉ F.all A) : fc y' (F.substLift F' T Th ψ ψh z) = F.subst F' T ψ (fc y z) := by
  have hp := F.two_le
  have cD : ∀ j, j + 1 < p → ∀ w ∈ F.D (j + 1), fc y w ∉ F.all A → fc y' (F.subst F' T ψ w) = F.subst F' T ψ (fc y w) := fun j hj w hw hA => by
    have h1 := F.map j hj hw
    have h2 : (fc y)^[j] (fc y w) ∈ F.D 0 \ A := ⟨F.iter_map (by omega) h1, fun e => hA (F.mem_all.2 ⟨j, by omega, h1, e⟩)⟩
    rw [subst_on hj hw, subst_on (by omega) h1, Function.iterate_succ_apply, F'.fc_g hj (H.ψ_maps h2).1]
  by_cases h : z ∈ F.E
  · rw [H.lift_E h, H.ψh_semi z h fun e => hz ((H.fc_part_iff h).2 e), subst_on (j := p - 1) (by omega) h]
  by_cases h1 : ∃ j, j + 1 < p ∧ z ∈ F.D (j + 1)
  · obtain ⟨j, hj, h1⟩ := h1
    rw [H.lift_D hj h1, cD j hj z h1 hz]
  by_cases h2 : ∃ j, j + 1 < p ∧ -z ∈ F.D (j + 1)
  · obtain ⟨j, hj, h2⟩ := h2
    rw [H.lift_neg hj h2, fc_neg, cD j hj _ h2 (by rw [fc_neg]; exact hz), fc_neg]
  · have hC : fc y z ∉ F.all C := fun e => by
      rcases H.fc_all_iff.1 e with e | ⟨j, hj, e | e⟩
      · exact h e.1
      · exact h1 ⟨j, hj, e.1⟩
      · exact h2 ⟨j, hj, e.1⟩
    rw [H.lift_eq_old hC, H.subst_eq hC, H.inv.semi z fun e => hC (H.P_sub e)]

theorem substLift_odd {z : ℂ} (hz : fc y z ∉ F.all A) : F.substLift F' T Th ψ ψh (-z) = -F.substLift F' T Th ψ ψh z := by
  by_cases h : z ∈ F.E
  · have h' : -z ∈ F.E := by show fc y (-z) ∈ F.D (p - 1); rw [fc_neg]; exact h
    rw [H.lift_E h, H.lift_E h', H.ψh_odd z h fun e => hz ((H.fc_part_iff h).2 e)]
  by_cases h1 : ∃ j, j + 1 < p ∧ z ∈ F.D (j + 1)
  · obtain ⟨j, hj, h1⟩ := h1
    rw [H.lift_D hj h1, H.lift_neg hj (z := -z) (by rw [neg_neg]; exact h1), neg_neg]
  by_cases h2 : ∃ j, j + 1 < p ∧ -z ∈ F.D (j + 1)
  · obtain ⟨j, hj, h2⟩ := h2
    rw [H.lift_neg hj h2, H.lift_D hj h2, neg_neg]
  · have hC : fc y z ∉ F.all C := fun e => by
      rcases H.fc_all_iff.1 e with e | ⟨j, hj, e | e⟩
      · exact h e.1
      · exact h1 ⟨j, hj, e.1⟩
      · exact h2 ⟨j, hj, e.1⟩
    rw [H.lift_eq_old hC, H.lift_eq_old (by rw [fc_neg]; exact hC), H.inv.odd z fun e => hC (H.P_sub e)]

/-- **The new map is an invariant marking**, off the parts of `A` and with a zone in which the part in `C` is `Z₀`. -/
theorem inv_new {Z₀ : Set ℂ} (hO : F'.all A' ⊆ P') (hA : ∀ z ∈ F.all A, fc y z ∈ F.all A) (hA' : ∀ z ∈ F'.all A', fc y' z ∈ F'.all A') (hZ₀ : Z₀ ⊆ C) (hZeq : ∀ z ∈ Z₀, ψh z = ψ z) (hZA : ∀ z ∈ Z₀, fc y z ∉ F.all A)
    (hloc : ∀ δ : 𝕀 → ℂ, Continuous δ → (∀ t, δ t ∈ F.E ∧ fc y (δ t) ∉ F.all A) → δ 0 ∈ F.E \ C ∪ Z₀ → δ 1 ∈ F.E \ C ∪ Z₀ → Htpy (F'.all A') (ψh ∘ δ) (ψ ∘ δ)) :
    Inv y y' (F.all A) (F'.all A') (Far ∪ (F.E \ C) ∪ Z₀ ∪ ⋃ j ∈ {j | j + 1 < p}, (F.D (j + 1) \ F.part A (j + 1))) (F.subst F' T ψ) (F.substLift F' T Th ψ ψh) := by
  have hAE : ∀ {z}, fc y z ∉ F.all A → z ∉ F.all A := fun hz h => hz (hA _ h)
  have sE : ∀ z ∈ F.E, fc y z ∉ F.all A → F.subst F' T ψ z = ψ z := fun z hz hzA => by
    have h1 : z ∉ A := fun h => hAE hzA (F.mem_all.2 ⟨0, F.pos, by rw [F.part_zero H.A_D]; exact h⟩)
    rw [subst_on F.pos (F.E_sub hz)]
    exact F'.g_zero (H.ψ_maps ⟨F.E_sub hz, h1⟩).1
  have hR : ∀ z, fc y z ∉ F.all A → F.substLift F' T Th ψ ψh z ∉ F'.all A' ∧ F.subst F' T ψ z ∉ F'.all A' := fun z hz =>
    ⟨fun h => H.subst_maps hz (by rw [← H.substLift_semi hz]; exact hA' _ h), H.subst_maps (hAE hz)⟩
  refine ⟨H.subst_cont, H.subst_maps, H.substLift_cont, fun z hz => H.substLift_semi hz, fun z hz => H.substLift_odd hz, fun z hz => ?_, fun γ hγ hγA h0 h1 => ?_⟩
  · rcases hz with ((h | h) | h) | h
    · have h1 : z ∉ F.all C := fun e => by
        obtain ⟨j, hj, h2⟩ := F.mem_all.1 e
        exact disjoint_left.1 (H.far_disj j hj) h h2.1
      by_cases h2 : fc y z ∈ F.all C
      · rcases H.fc_all_iff.1 h2 with e | ⟨j, hj, e | e⟩
        · exact absurd (F.E_sub e.1) (disjoint_left.1 (H.far_disj 0 F.pos) h)
        · exact absurd e.1 (disjoint_left.1 (H.far_disj _ hj) h)
        · exact absurd e (H.Z_neg z (H.far_Z h) j hj)
      · rw [H.lift_eq_old h2, H.subst_eq h1, H.inv.eq z (H.far_Z h)]
    · have h1 : z ∉ F.all C := fun e => by
        obtain ⟨j, hj, h2⟩ := F.mem_all.1 e
        rcases j with - | j
        · rw [F.part_zero H.C_D] at h2; exact h.2 h2
        · exact F.notMem_E hj h2.1 h.1
      have h2 : fc y z ∉ F.all C := fun e => h.2 (H.pull_C z h.1 ((H.fc_part_iff h.1).1 e))
      rw [H.lift_eq_old h2, H.subst_eq h1, H.inv.eq z (H.E_Z h)]
    · rw [H.lift_E (H.C_sub (hZ₀ h)), hZeq z h, sE z (H.C_sub (hZ₀ h)) (hZA z h)]
    · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      exact H.lift_D hj h.1
  · let η : ℝ → ℂ := fun t => γ (projIcc 0 1 zero_le_one t)
    have ηc : Continuous η := hγ.comp continuous_projIcc
    have e : ∀ Φ : ℂ → ℂ, piece (Φ ∘ η) 0 1 = Φ ∘ γ := fun Φ => funext fun t => by
      show Φ (γ (projIcc 0 1 zero_le_one (0 + (t : ℝ) * (1 - 0)))) = Φ (γ t)
      rw [show (0 : ℝ) + t * (1 - 0) = t by ring, projIcc_val]
    have η0 : η 0 = γ 0 := by show γ _ = _; rw [projIcc_left]; rfl
    have η1 : η 1 = γ 1 := by show γ _ = _; rw [projIcc_right]; rfl
    have hsubG : (Far ∪ (F.E \ C) ∪ Z₀ ∪ ⋃ j ∈ {j | j + 1 < p}, (F.D (j + 1) \ F.part A (j + 1))) ⊆ Far ∪ (F.E \ C) ∪ Z₀ ∪ ⋃ j ∈ {j | j + 1 < p}, F.D (j + 1) :=
      union_subset_union_right _ (iUnion₂_mono fun _ _ => sdiff_subset)
    have key := H.paths (O := F'.all A') (Z₀ := Z₀) (all_mono' H.A'_sub) (ret := id) continuousOn_id (fun z hz h => hz (hO h)) (fun _ _ => rfl) H.subst_cont H.substLift_cont hA (fun δ hδ hδE d0 d1 => ?_) hZ₀ ηc (fun t _ => ⟨hγA _, hR _ (hγA _)⟩) (by rw [η0]; exact hsubG h0) (by rw [η1]; exact hsubG h1)
    · rwa [e, e] at key
    · have h3 := hloc δ hδ (fun t => ⟨(hδE t).1, (hδE t).2.1⟩) d0 d1
      have e1 : F.substLift F' T Th ψ ψh ∘ δ = ψh ∘ δ := funext fun t => H.lift_E (hδE t).1
      have e2 : F.subst F' T ψ ∘ δ = ψ ∘ δ := funext fun t => sE _ (hδE t).1 (hδE t).2.1
      rw [e1, e2]; exact h3

end Subst

end

end MLC.Qc

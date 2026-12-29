import MlcUnconditional.RoundOuter
import MlcUnconditional.NeighbourWidths

/-!
# Quadratic-like maps as folds

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Primitive levels inside a bush". No code of Kurik, no result of Jaswal.

A quadratic-like map near its filled Julia set is `f_c ∘ ω`, where `f_c = z² + c` and `ω` is a homeomorphism of the plane that is holomorphic on the domain. For `ω = id` this is the polynomial. So the topological facts on preimages under `f_c` carry over.

* `fold ω c`: the map `f_c ∘ ω`; `foldNeg ω`: its covering involution.
* `exists_islands_fold`, `exists_islands_fold_iterate`: the islands over disjoint full continua.
* `FoldTower ω c D`: `D` is a bounded simply connected domain with `g⁻¹ D ⊆ D`, `ω` is holomorphic on `g⁻¹ D`, and the orbit of the critical value stays in `D`.
* **`FoldTower.isSimplyConnected`**: all domains `g⁻ⁿ D` are simply connected.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering

noncomputable section

/-- The fold `f_c ∘ ω`. -/
def fold (ω : ℂ ≃ₜ ℂ) (c : ℂ) (z : ℂ) : ℂ := fc c (ω z)

/-- Its covering involution. -/
def foldNeg (ω : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ := ω.symm (-(ω z))

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ}

lemma fold_refl : fold (Homeomorph.refl ℂ) c = fc c := rfl

lemma continuous_fold : Continuous (fold ω c) := (continuous_fc' c).comp ω.continuous

lemma continuous_foldNeg : Continuous (foldNeg ω) := ω.symm.continuous.comp (continuous_neg.comp ω.continuous)

lemma foldNeg_foldNeg (z : ℂ) : foldNeg ω (foldNeg ω z) = z := by simp [foldNeg]

lemma fold_foldNeg (z : ℂ) : fold ω c (foldNeg ω z) = fold ω c z := by simp only [fold, foldNeg, ω.apply_symm_apply]; exact fc_neg _

lemma fold_eq_iff {z w : ℂ} : fold ω c z = fold ω c w ↔ z = w ∨ z = foldNeg ω w := by
  constructor
  · intro h
    have h1 : fc c (ω z) = fc c (ω w) := h
    rw [fc_eq, fc_eq, add_left_inj] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact .inl (ω.injective h2)
    · exact .inr (by rw [foldNeg, ← h2, ω.symm_apply_apply])
  · rintro (rfl | rfl)
    · rfl
    · exact fold_foldNeg w

lemma exists_fold_eq (w : ℂ) : ∃ z, fold ω c z = w := by
  obtain ⟨z, hz⟩ := exists_fc_eq c w
  exact ⟨ω.symm z, by rw [fold, ω.apply_symm_apply]; exact hz⟩

lemma fold_crit : fold ω c (ω.symm 0) = c := by rw [fold, ω.apply_symm_apply, fc_eq]; ring

/-- The preimages under the fold are the images under `ω⁻¹` of the preimages under `f_c`. -/
lemma preimage_fold (A : Set ℂ) : fold ω c ⁻¹' A = ω.symm '' (fc c ⁻¹' A) := by
  ext z; constructor
  · exact fun hz => ⟨ω z, hz, ω.symm_apply_apply z⟩
  · rintro ⟨w, hw, rfl⟩; show fc c (ω (ω.symm w)) ∈ A; rw [ω.apply_symm_apply]; exact hw

lemma isCompact_preimage_fold {A : Set ℂ} (hA : IsCompact A) : IsCompact (fold ω c ⁻¹' A) := by
  rw [preimage_fold]; exact (MLC.Covering.isCompact_preimage_fc hA).image ω.symm.continuous

/-- Full continua are taken to full continua by a homeomorphism of the plane. -/
lemma full_image {A : Set ℂ} (hA : IsPreconnected Aᶜ) : IsPreconnected (ω.symm '' A)ᶜ := by
  rw [← image_compl_eq ω.symm.bijective]; exact hA.image _ ω.symm.continuous.continuousOn

variable {k : ℕ} {K : Fin k → Set ℂ}

/-- **The islands under a fold.** -/
theorem exists_islands_fold (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (r : ℕ) :
    ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k), k ≤ k' ∧ k' ≤ 2 ^ r * k ∧ (∀ a, IsCompact (I a) ∧ IsPreconnected (I a) ∧ IsPreconnected (I a)ᶜ ∧ (I a).Nontrivial ∧ MapsTo (fold ω c)^[r] (I a) (K (b a))) ∧ (∀ a a', a ≠ a' → Disjoint (I a) (I a')) ∧ ∀ i y, (fold ω c)^[r] y ∈ K i → ∃ a, b a = i ∧ y ∈ I a := by
  induction r with
  | zero => exact ⟨k, K, id, le_rfl, by simp, fun a => ⟨hK a, hKc a, hKf a, hKn a, fun _ h => h⟩, hKd, fun i y h => ⟨i, rfl, h⟩⟩
  | succ r ih =>
    obtain ⟨k₁, I₁, b₁, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨k₂, I₂, b₂, g1, g2, g3, g4, g5⟩ := exists_islands_iterate (c := c) (fun a => (h3 a).1) (fun a => (h3 a).2.1) (fun a => (h3 a).2.2.1) (fun a => (h3 a).2.2.2.1) h4 1
    have hm : ∀ a, MapsTo (fold ω c) (ω.symm '' I₂ a) (I₁ (b₂ a)) := fun a => by
      rintro _ ⟨w, hw, rfl⟩
      have := (g3 a).2.2.2.2 hw
      rw [Function.iterate_one] at this
      show fc c (ω (ω.symm w)) ∈ _; rw [ω.apply_symm_apply]; exact this
    refine ⟨k₂, fun a => ω.symm '' I₂ a, fun a => b₁ (b₂ a), h1.trans g1, ?_, fun a => ⟨(g3 a).1.image ω.symm.continuous, (g3 a).2.1.image _ ω.symm.continuous.continuousOn, full_image (g3 a).2.2.1, (g3 a).2.2.2.1.image ω.symm.injective, fun z hz => ?_⟩, fun a a' h => (disjoint_image_iff ω.symm.injective).2 (g4 a a' h), fun i y hy => ?_⟩
    · rw [pow_one] at g2
      calc k₂ ≤ 2 * k₁ := g2
        _ ≤ 2 * (2 ^ r * k) := Nat.mul_le_mul_left _ h2
        _ = _ := by rw [pow_succ]; ring
    · rw [Function.iterate_succ_apply]; exact (h3 _).2.2.2.2 (hm a hz)
    · rw [Function.iterate_succ_apply] at hy
      obtain ⟨a, ha, hya⟩ := h5 i _ hy
      obtain ⟨a', ha', hya'⟩ := g5 a (ω y) (by rw [Function.iterate_one]; exact hya)
      exact ⟨a', by show b₁ (b₂ a') = i; rw [ha', ha], ω y, hya', ω.symm_apply_apply y⟩

/-- **The tower of discs of a quadratic-like map.** -/
structure FoldTower (ω : ℂ ≃ₜ ℂ) (c : ℂ) (D : Set ℂ) : Prop where
  isOpen : IsOpen D
  simply : IsSimplyConnected D
  bounded : Bornology.IsBounded D
  sub : fold ω c ⁻¹' D ⊆ D
  holo : DifferentiableOn ℂ ω (fold ω c ⁻¹' D)
  crit : ∀ n, (fold ω c)^[n] c ∈ D

/-- The discs of the tower. -/
def foldDisc (ω : ℂ ≃ₜ ℂ) (c : ℂ) (D : Set ℂ) (n : ℕ) : Set ℂ := (fold ω c)^[n] ⁻¹' D

namespace FoldTower

variable {D : Set ℂ} (T : FoldTower ω c D)
include T

lemma isOpen_disc (n : ℕ) : IsOpen (foldDisc ω c D n) := T.isOpen.preimage (continuous_fold.iterate n)

omit T in
lemma disc_succ (n : ℕ) : foldDisc ω c D (n + 1) = fold ω c ⁻¹' foldDisc ω c D n := by rw [foldDisc, foldDisc, Function.iterate_succ, preimage_comp]

lemma disc_anti {m n : ℕ} (h : m ≤ n) : foldDisc ω c D n ⊆ foldDisc ω c D m := by
  have h1 : ∀ n, foldDisc ω c D (n + 1) ⊆ foldDisc ω c D n := fun n z hz => by
    show (fold ω c)^[n] z ∈ D
    refine T.sub ?_
    show fold ω c ((fold ω c)^[n] z) ∈ D
    have h2 : (fold ω c)^[n + 1] z ∈ D := hz
    rwa [Function.iterate_succ_apply'] at h2
  exact antitone_nat_of_succ_le h1 h

lemma bounded_disc (n : ℕ) : Bornology.IsBounded (foldDisc ω c D n) := T.bounded.subset (T.disc_anti (Nat.zero_le n))

lemma crit_mem (n : ℕ) : c ∈ foldDisc ω c D n := T.crit n

/-- **All discs of the tower are simply connected.** -/
theorem isSimplyConnected (n : ℕ) : IsSimplyConnected (foldDisc ω c D n) := by
  induction n with
  | zero => exact T.simply
  | succ n ih =>
    obtain ⟨ψ, hψ⟩ := exists_conf_preimage (T.isOpen_disc n) ih (T.bounded_disc n) (T.crit_mem n)
    have h1 : IsSimplyConnected (fc c ⁻¹' foldDisc ω c D n) := MLC.Foundations.Riem.isSimplyConnected_of_isConformalOntoDisc ((T.isOpen_disc n).preimage (continuous_fc' c)) hψ
    rw [disc_succ, preimage_fold]
    exact (ω.symm.isSimplyConnected_image).2 h1

/-- The surfaces of the tower have the properties that the theorems on classes need. -/
theorem exists_holed (h3 : 3 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (n : ℕ) (hKD : ∀ i, K i ⊆ foldDisc ω c D n) :
    ∃ z₀ Pa, HoledDomain (foldDisc ω c D n \ ⋃ i, K i) (foldDisc ω c D n)ᶜ K z₀ Pa :=
  holedDomain_disc (T.isOpen_disc n) (T.isSimplyConnected n) (T.bounded_disc n) h3 hK hKc hKf hKn hKd hKD

/-- Arcs in a later disc can be compared with arcs in an earlier one. -/
theorem escapes (m n : ℕ) (hKD : ∀ i, K i ⊆ foldDisc ω c D n) : Escapes (foldDisc ω c D m \ ⋃ i, K i) (foldDisc ω c D n \ ⋃ i, K i) :=
  escapes_disc (T.isOpen_disc m) (T.isOpen_disc n) (T.isSimplyConnected n) (T.bounded_disc n) hKD

end FoldTower

end

end MLC.Waves

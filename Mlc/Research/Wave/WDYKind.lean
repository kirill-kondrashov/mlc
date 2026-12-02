import Mlc.Research.Wave.WDYRenorm
import Mlc.Research.Degeneration

/-!
# Primitive and satellite renormalization steps

The survey distinguishes, for a quadratic-like renormalization `f ↦ f₁` of period `p`, the *primitive*
case and the *satellite* case (Dudko, arXiv:2512.24171, §1.2 and Figure 3, §3.1, §4.1, §4.3): in the
satellite case the small Julia sets of `f₁` touch each other and there are combinatorially invariant
rectangles between them (Figure 13). This module fixes the definition that is used in the dictionary
of the programme.

**The definition.** A renormalization step `f_k ↦ f_{k+1}` of relative period `r = rel k` has the little
filled Julia sets `K_{k+1}^{(j)} = f_k^j(K_{k+1})`, `0 ≤ j < r`. The step is **satellite** if two
distinct ones meet, and **primitive** if they are pairwise disjoint. This is the dichotomy of
Cheraghi–Shishikura (arXiv:1509.07843, §1.3: renormalization "of satellite type", read in the
article) and of Kahn (arXiv:math/0609045: "primitively renormalizable": the domains `f^n(U)`,
`0 ≤ n < p`, are pairwise disjoint), stated for the filled Julia sets so that it does not depend on the
thickness of the chosen domain (`isPrimitiveStep_of_domains_disjoint`: disjoint domains give
disjoint filled Julia sets). In the parameter plane it is the dichotomy of Douady–Hubbard for the
hyperbolic component `H` of the little copy `M_H`: the root of a satellite component has a
multiplier that is a nontrivial root of unity, the root of a primitive one has multiplier `1`
(Figure 3 of the survey); that equivalence is a theorem of the literature and is not formalized.

* **`littleJulia`, `IsSatelliteStep`, `IsPrimitiveStep`, `kindOf`**: the definitions, with
  `kindOf k : LevelKind` the kind of the step from the level `k` to the level `k + 1` (the convention for
  `WidthTower.kind k`).
* **Theorem `isSatelliteStep_iff`**: two distinct little Julia sets meet iff the first one meets another
  one: the dichotomy does not depend on the choice of the base little Julia set.
* **Theorem `isSatelliteStep_of_fixed`**: a fixed point of the level map in the filled Julia set of the
  next level makes the step satellite (the common fixed point of Cheraghi–Shishikura's definition).
* **Theorem `satellite_domains_meet`**: a satellite step has meeting domains `f^i(U)`.

Not formalized: that two meeting little Julia sets meet in exactly one point (a fixed point of the
level map, the `α` of the satellite copy), that the step is satellite iff the root of the hyperbolic
component has a nontrivial multiplier, and the rotation number `p/q` of a satellite step. They need
external rays and the topology of little Julia sets; they are nodes of `FD.2`.
-/

namespace MLC.Research.WDY

open Set MLC.Quadratic

noncomputable section

namespace RenormalizationChain

variable {c : ℂ} (C : RenormalizationChain c)

/-- The little filled Julia sets of the step `k`: the images `f_k^j(K_{k+1})` of the filled Julia
set of the next level, for `j < rel k`. -/
def littleJulia (k j : ℕ) : Set ℂ := (C.level k).toFun^[j] '' (C.level (k + 1)).filled

/-- The step from the level `k` to the level `k + 1` is **satellite** if two distinct little filled
Julia sets meet. -/
def IsSatelliteStep (k : ℕ) : Prop :=
  ∃ i j : ℕ, i < C.rel k ∧ j < C.rel k ∧ i ≠ j ∧ (C.littleJulia k i ∩ C.littleJulia k j).Nonempty

/-- The step is **primitive** if the little filled Julia sets are pairwise disjoint. -/
def IsPrimitiveStep (k : ℕ) : Prop := ¬ C.IsSatelliteStep k

/-- The kind of the step from the level `k` to the level `k + 1`: the value of `WidthTower.kind k`
in the dictionary. -/
def kindOf (k : ℕ) : LevelKind := by
  classical exact if C.IsSatelliteStep k then LevelKind.satellite else LevelKind.primitive

theorem kindOf_eq_satellite_iff (k : ℕ) : C.kindOf k = LevelKind.satellite ↔ C.IsSatelliteStep k := by
  classical
  unfold kindOf
  split_ifs with h <;> simp [h]

theorem kindOf_eq_primitive_iff (k : ℕ) : C.kindOf k = LevelKind.primitive ↔ C.IsPrimitiveStep k := by
  classical
  unfold kindOf IsPrimitiveStep
  split_ifs with h <;> simp [h]

theorem littleJulia_zero (k : ℕ) : C.littleJulia k 0 = (C.level (k + 1)).filled := by
  simp [littleJulia]

theorem mem_littleJulia {k j : ℕ} {w : ℂ} :
    w ∈ C.littleJulia k j ↔ ∃ a ∈ (C.level (k + 1)).filled, (C.level k).toFun^[j] a = w := Iff.rfl

variable {C}

/-- The `rel k`-th iterate of the level map sends the filled Julia set of the next level into itself. -/
theorem iterate_rel_mem_filled {k : ℕ} (hk : (k : ℕ∞) < C.len) {a : ℂ}
    (ha : a ∈ (C.level (k + 1)).filled) :
    (C.level k).toFun^[C.rel k] a ∈ (C.level (k + 1)).filled := by
  rw [← (C.step k hk).eq_iterate a ((C.level (k + 1)).filled_subset_dom ha)]
  exact (C.level (k + 1)).mapsTo_filled ha

/-- The little Julia sets of a step lie in the filled Julia set of the level that is renormalized. -/
theorem littleJulia_subset_filled {k : ℕ} (hk : (k : ℕ∞) < C.len) (j : ℕ) :
    C.littleJulia k j ⊆ (C.level k).filled := by
  rintro _ ⟨a, ha, rfl⟩
  exact (C.level k).iterate_mem_filled (C.filled_succ_subset hk ha) j

/-- The iterates `f_k^j`, `j ≤ rel k`, are continuous on the filled Julia set of the next level: the
orbit stays in the domain of `f_k` for the times `0, …, rel k - 1`. -/
theorem continuousOn_iterate_level {k : ℕ} (hk : (k : ℕ∞) < C.len) :
    ∀ j ≤ C.rel k, ContinuousOn ((C.level k).toFun^[j]) (C.level (k + 1)).filled := by
  intro j
  induction j with
  | zero => intro _; exact continuousOn_id
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    rw [Function.iterate_succ']
    refine ContinuousOn.comp (C.level k).continuousOn h1 (fun z hz => ?_)
    exact (C.step k hk).orbit_mem z ((C.level (k + 1)).filled_subset_dom hz) j (by omega)

/-- **The little Julia sets are compact.** -/
theorem isCompact_littleJulia {k : ℕ} (hk : (k : ℕ∞) < C.len) {j : ℕ} (hj : j ≤ C.rel k) :
    IsCompact (C.littleJulia k j) :=
  (C.level (k + 1)).isCompact_filled.image_of_continuousOn (continuousOn_iterate_level hk j hj)

/-- **The intersection of the filled Julia set of the next level with a little Julia set is forward
invariant under `f_k^{rel k}`.** -/
theorem iterate_rel_inter_subset {k : ℕ} (hk : (k : ℕ∞) < C.len) (j : ℕ) :
    (C.level k).toFun^[C.rel k] '' ((C.level (k + 1)).filled ∩ C.littleJulia k j) ⊆
      (C.level (k + 1)).filled ∩ C.littleJulia k j := by
  rintro _ ⟨w, ⟨hwK, b, hb, rfl⟩, rfl⟩
  refine ⟨iterate_rel_mem_filled hk hwK, (C.level k).toFun^[C.rel k] b,
    iterate_rel_mem_filled hk hb, ?_⟩
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]

/-- **The dichotomy primitive/satellite does not depend on the base little Julia set.** Two distinct
little Julia sets meet iff the first one meets another. -/
theorem isSatelliteStep_iff {k : ℕ} (hk : (k : ℕ∞) < C.len) :
    C.IsSatelliteStep k ↔
      ∃ j : ℕ, 0 < j ∧ j < C.rel k ∧ ((C.level (k + 1)).filled ∩ C.littleJulia k j).Nonempty := by
  constructor
  · rintro ⟨i, j, hi, hj, hij, w, hwi, hwj⟩
    -- reduce to `i < j` by symmetry
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hij.symm hwj hwi (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    obtain ⟨a, ha, rfl⟩ := hwi
    obtain ⟨b, hb, hab⟩ := hwj
    refine ⟨j - i, by omega, by omega, ?_⟩
    have hr : 0 < C.rel k := by have := C.two_le_rel k hk; omega
    -- `f^(r - i) w = f^r a ∈ K` and `= f^(j - i) (f^r b)`
    refine ⟨(C.level k).toFun^[C.rel k - i] ((C.level k).toFun^[i] a), ?_, ?_⟩
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]
      exact iterate_rel_mem_filled hk ha
    · refine ⟨(C.level k).toFun^[C.rel k] b, iterate_rel_mem_filled hk hb, ?_⟩
      rw [← Function.iterate_add_apply, ← hab, ← Function.iterate_add_apply]
      congr 1
      omega
  · rintro ⟨j, hj0, hjr, hne⟩
    exact ⟨0, j, by have := C.two_le_rel k hk; omega, hjr, hj0.ne, by simpa [littleJulia] using hne⟩

/-- **A fixed point of the level map in the filled Julia set of the next level makes the step
satellite.** This is the common fixed point of the definition of satellite renormalization of
Cheraghi–Shishikura: the little Julia sets `K_{k+1}` and `f_k(K_{k+1})` both contain it. -/
theorem isSatelliteStep_of_fixed {k : ℕ} (hk : (k : ℕ∞) < C.len) {α : ℂ}
    (hα : (C.level k).toFun α = α) (hαK : α ∈ (C.level (k + 1)).filled) : C.IsSatelliteStep k := by
  have hr := C.two_le_rel k hk
  refine ⟨0, 1, by omega, by omega, zero_ne_one, α, ?_, ?_⟩
  · exact ⟨α, hαK, rfl⟩
  · exact ⟨α, hαK, by simpa using hα⟩

/-- **A primitive step has pairwise disjoint domains if the thickened sets are disjoint.** If the
domains `f_k^i(U_{k+1})`, `i < rel k`, of the next level are pairwise disjoint the step is primitive
(Kahn's definition of primitive renormalization implies the one used here). -/
theorem isPrimitiveStep_of_domains_disjoint {k : ℕ}
    (h : ∀ i j : ℕ, i < C.rel k → j < C.rel k → i ≠ j →
      Disjoint ((C.level k).toFun^[i] '' (C.level (k + 1)).dom)
        ((C.level k).toFun^[j] '' (C.level (k + 1)).dom)) : C.IsPrimitiveStep k := by
  rintro ⟨i, j, hi, hj, hij, w, hwi, hwj⟩
  obtain ⟨a, ha, rfl⟩ := hwi
  obtain ⟨b, hb, hab⟩ := hwj
  exact Set.disjoint_left.1 (h i j hi hj hij) ⟨a, (C.level (k + 1)).filled_subset_dom ha, rfl⟩
    ⟨b, (C.level (k + 1)).filled_subset_dom hb, hab⟩

/-- **A satellite step has meeting domains.** -/
theorem satellite_domains_meet {k : ℕ} (h : C.IsSatelliteStep k) :
    ∃ i j : ℕ, i < C.rel k ∧ j < C.rel k ∧ i ≠ j ∧
      ((C.level k).toFun^[i] '' (C.level (k + 1)).dom ∩
        (C.level k).toFun^[j] '' (C.level (k + 1)).dom).Nonempty := by
  by_contra hcon
  push_neg at hcon
  have : C.IsPrimitiveStep k := by
    refine isPrimitiveStep_of_domains_disjoint fun i j hi hj hij => ?_
    exact Set.disjoint_iff_inter_eq_empty.2 (hcon i j hi hj hij)
  exact this h

end RenormalizationChain

end

end MLC.Research.WDY

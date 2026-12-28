import MlcUnconditional.GoodWalks

/-!
# The frame of a primitive level

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

* `exists_enum`: a transitive permutation of `k` elements, numbered by `ℤ / k`.
* **`PrimCycle.exists_frame`**: the stable system of wide classes of a primitive level is invariant, and there is a cut of every order for it.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

/-- **The cycle, numbered by `ℤ / k`.** -/
theorem exists_enum {k : ℕ} {next : Fin k → Fin k} (horb : ∀ i j, ∃ n, next^[n] i = j) (i₁ : Fin k) : ∃ e : ZMod k → Fin k, Function.Bijective e ∧ (∀ a, next (e a) = e (a + 1)) ∧ e 1 = i₁ := by
  have hk : NeZero k := ⟨fun h => by subst h; exact i₁.elim0⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, next i = i₁ := by
    obtain ⟨n, hn⟩ := horb (next i₁) i₁
    exact ⟨next^[n] i₁, (Function.iterate_succ_apply' next n i₁).symm.trans ((Function.iterate_succ_apply next n i₁).trans hn)⟩
  set m := Function.minimalPeriod next i₀ with hm
  have hper : i₀ ∈ Function.periodicPts next := by
    obtain ⟨n, hn⟩ := horb (next i₀) i₀
    exact ⟨n + 1, Nat.succ_pos n, by show next^[n + 1] i₀ = i₀; rw [Function.iterate_succ_apply]; exact hn⟩
  have hm0 : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hsurj : Function.Surjective fun n : Fin m => next^[n] i₀ := fun j => by
    obtain ⟨n, hn⟩ := horb i₀ j
    exact ⟨⟨n % m, Nat.mod_lt _ hm0⟩, by show next^[n % m] i₀ = j; rw [hm, Function.iterate_mod_minimalPeriod_eq]; exact hn⟩
  have hinj : Function.Injective fun n : Fin m => next^[n] i₀ := fun a b hab => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab)
  have hmk : m = k := by simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
  have hmod : ∀ n, next^[n % k] i₀ = next^[n] i₀ := fun n => by
    have h1 : n % k = n % m := by rw [hmk]
    rw [h1, hm, Function.iterate_mod_minimalPeriod_eq]
  have hstep : ∀ a : ZMod k, next (next^[a.val] i₀) = next^[(a + 1).val] i₀ := fun a => by
    have h1 : (a + 1).val = (a.val + 1) % k := by rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    rw [h1, hmod]; exact (Function.iterate_succ_apply' next a.val i₀).symm
  refine ⟨fun a => next^[a.val] i₀, ?_, hstep, ?_⟩
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ZMod.val_injective k ?_, by rw [ZMod.card, Fintype.card_fin]⟩
    exact Function.iterate_injOn_Iio_minimalPeriod (by rw [mem_Iio, ← hm, hmk]; exact ZMod.val_lt a) (by rw [mem_Iio, ← hm, hmk]; exact ZMod.val_lt b) hab
  · have h1 := hstep 0
    rw [zero_add, ZMod.val_zero, Function.iterate_zero_apply, hi₀] at h1
    exact h1.symm

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- **The frame of a primitive level.** At some time `t ≤ 27 k` the wide classes are represented by finitely many disjoint perpendiculars; this system is invariant, and for every `N` there is a cut of order `N`. -/
theorem PrimCycle.exists_frame (H : PrimCycle c K next) (hc : c ∈ MandelbrotSet) (h3 : 3 ≤ k) (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) (horb : ∀ i j, ∃ n, next^[n] i = j) :
    ∃ (P₀ P₁ : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (l : Fin (k + 1) → ℝ), HoleSystem (surface c K 1) (withOuter c K 1) (Fin.cons P₁ Pa) l 0 P₀ ∧ (∀ i, RingCov (surface c K 1) (K i) (Pa i)) ∧
      ∀ M : ℕ → ℝ≥0∞, (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError ≤ M 0 → (∀ t, (54 * k : ℕ) * (M t + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError ≤ M (t + 1)) → Monotone M →
        ∃ t ≤ 27 * k, ∃ (n : ℕ) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (L N : Fin n → Seg) (xs ys : Fin n → ℝ), (∀ a, WideAt c K t (M t) (q a)) ∧ ArcSystem (P₀ ∘ uncayley) K L N xs ys (fun a => (q a).1) (fun a => (q a).2.1) ∧
          (∀ a, L a ∈ marks (P₀ ∘ uncayley) (range (withOuter c K 1)) ∧ N a ∈ marks (P₀ ∘ uncayley) (range (withOuter c K 1))) ∧
          (∀ a, SameLifts P₀ (Pa (q a).1) (Pa (q a).2.1) (arcPath P₀ xs ys a) (q a).2.2) ∧
          (∀ i j δ, WideAt c K t (M t) (i, j, δ) → ∃ a, SysClass P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) a i j δ) ∧
          (∀ i, ∃ R, RayTo (K i) (outer (sysSet (P₀ ∘ uncayley) K xs ys)) R) ∧
          ∀ N₀ : ℕ, ∃ (E : Set ℂ) (U : Bool → Set ℂ) (e : ZMod k → Fin k), Frame c (surface c K 1) P₀ K Pa next xs ys (fun a => (q a).1) (fun a => (q a).2.1) E N₀ U e := by
  obtain ⟨P₀, P₁, Pa, l, S, hR, h⟩ := exists_stable_rays hc h3 H.compact H.conn H.full H.nontrivial H.disj hKJ H.crit H.image horb H.prim
  refine ⟨P₀, P₁, Pa, l, S, hR, fun M h0 h1 h2 => ?_⟩
  obtain ⟨t, ht, n, q, L, N, xs, ys, a1, a2, a3, a4, a5, a6, a7⟩ := h M h0 h1 h2
  refine ⟨t, ht, n, q, L, N, xs, ys, a1, a2, a3, a4, a5, a7, fun N₀ => ?_⟩
  obtain ⟨E, U, D⟩ := H.exists_cut (F := sysSet (P₀ ∘ uncayley) K xs ys) subset_union_left a7 N₀
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 H.crit
  obtain ⟨e, e1, e2, e3⟩ := exists_enum horb i₁
  have hP : Dom (surface c K 1) P₀ := S.dom
  obtain ⟨q1, q2, -, -⟩ := hP.cov.halfPlane
  refine ⟨E, U, e, H, hP, fun i => disjoint_left.2 fun z hz hz' => hz'.2 (mem_iUnion.2 ⟨i, hz⟩), hR, a6, fun a => (a2.perp a).ne, fun a => isPath_geodPath q1.continuousOn q2 (a2.perp a).ne (a2.first a) (a2.second a), D, fun m => ?_, e1, e2, by rw [e3]; exact hi₁⟩
  obtain ⟨k', I, b, P', Pa', -, hL⟩ := exists_level hc h3 H.compact H.conn H.full H.nontrivial H.disj hKJ H.mapsTo H.crit one_pos hP m
  exact ⟨k', I, b, P', Pa', hL⟩

end

end MLC.Waves

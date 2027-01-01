import MlcUnconditional.Folds
import MlcUnconditional.PrimCycle

/-!
# Coverings and levels of the tower of a quadratic-like map

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Primitive levels inside a bush". No code of Kurik, no result of Jaswal.

* `exists_cover_fold`: the covering of the preimage under a fold, by a square root.
* `tsurf ω c D K t`: the disc `g⁻ᵗ D` without the bushes.
* `Nest`: a primitive cycle of bushes of a quadratic-like map, with a hole `Γ` at the outer boundary.
* **`Nest.exists_level`**: the levels over all these surfaces, with islands that do not depend on the surface.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {P : ℂ → ℂ} {Y : Set ℂ}

/-- The inverse of `ω` is holomorphic. -/
lemma hasDerivAt_symm {W : Set ℂ} (hW : IsOpen W) (hω : DifferentiableOn ℂ ω W) {z : ℂ} (hz : z ∈ W) : deriv ω z ≠ 0 ∧ HasDerivAt ω.symm (deriv ω z)⁻¹ (ω z) := by
  have h1 : deriv ω z ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hω hW ω.injective.injOn hz
  refine ⟨h1, HasDerivAt.of_local_left_inverse ω.symm.continuous.continuousAt ?_ h1 (.of_forall fun y => ω.apply_symm_apply y)⟩
  rw [ω.symm_apply_apply]; exact (hω.differentiableAt (hW.mem_nhds hz)).hasDerivAt

/-- A lift of the covering under a fold. -/
lemma exists_root_disc (hP : IsDiscCov P (ball 0 1) Y) (hY : IsOpen Y) (hc : c ∉ Y) (hω : DifferentiableOn ℂ ω (fold ω c ⁻¹' Y)) :
    ∃ P' : ℂ → ℂ, DifferentiableOn ℂ P' (ball 0 1) ∧ MapsTo P' (ball 0 1) (fold ω c ⁻¹' Y) ∧ ∀ z ∈ ball (0 : ℂ) 1, fold ω c (P' z) = P z := by
  obtain ⟨h, h1, h2⟩ := MLC.Foundations.Riem.hasSqrtProperty_ball 0 1 (fun z => P z - c) (hP.holo.sub_const c) fun z hz => sub_ne_zero.2 fun e => hc (e ▸ hP.maps hz)
  have hf : ∀ z ∈ ball (0 : ℂ) 1, fold ω c (ω.symm (h z)) = P z := fun z hz => by
    rw [fold, ω.apply_symm_apply, fc_eq, h2 z hz]; ring
  have hm : MapsTo (fun z => ω.symm (h z)) (ball 0 1) (fold ω c ⁻¹' Y) := fun z hz => by
    show fold ω c (ω.symm (h z)) ∈ Y; rw [hf z hz]; exact hP.maps hz
  refine ⟨fun z => ω.symm (h z), fun z hz => ?_, hm, hf⟩
  have h3 := (hasDerivAt_symm (hY.preimage continuous_fold) hω (hm hz)).2
  rw [ω.apply_symm_apply] at h3
  exact (h3.comp z (h1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).differentiableAt.differentiableWithinAt

/-- Two maps of the disc with the same image under the fold and a common value are equal. -/
lemma eqOn_of_fold {u v : ℂ → ℂ} (hu : ContinuousOn u (ball 0 1)) (hv : ContinuousOn v (ball 0 1)) (h : ∀ z ∈ ball (0 : ℂ) 1, fold ω c (u z) = fold ω c (v z)) (h0 : ∀ z ∈ ball (0 : ℂ) 1, fold ω c (v z) ≠ c) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (e : u a = v a) : EqOn u v (ball 0 1) := by
  have hsq : EqOn ((fun z => ω (u z)) ^ 2) ((fun z => ω (v z)) ^ 2) (ball 0 1) := fun w hw => by
    have h3 := h w hw
    rw [fold, fold, fc_eq, fc_eq, add_left_inj] at h3; exact h3
  have hv0 : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → ω (v w) ≠ 0 := fun {w} hw h3 => h0 w hw (by rw [fold, h3, fc_eq]; ring)
  rcases (convex_ball (0 : ℂ) 1).isPreconnected.eq_or_eq_neg_of_sq_eq (ω.continuous.comp_continuousOn hu) (ω.continuous.comp_continuousOn hv) hsq hv0 with h4 | h4
  · exact fun z hz => ω.injective (h4 hz)
  · exfalso
    have h5 : ω (u a) = -ω (v a) := h4 ha
    rw [e] at h5
    exact hv0 ha (self_eq_neg.1 h5)

/-- **The covering of the preimage under a fold.** -/
theorem exists_cover_fold (hP : IsDiscCov P (ball 0 1) Y) (hY : IsOpen Y) (hc : c ∉ Y) (hω : DifferentiableOn ℂ ω (fold ω c ⁻¹' Y)) :
    ∃ P', IsDiscCov P' (ball 0 1) (fold ω c ⁻¹' Y) ∧ ∀ z ∈ ball (0 : ℂ) 1, fold ω c (P' z) = P z := by
  have hWo : IsOpen (fold ω c ⁻¹' Y) := hY.preimage continuous_fold
  obtain ⟨P', hd, hm, hf⟩ := exists_root_disc hP hY hc hω
  have hfd : DifferentiableOn ℂ (fold ω c) (fold ω c ⁻¹' Y) := (differentiable_fc c).comp_differentiableOn hω
  refine ⟨P', ⟨isOpen_ball, hd, hm, fun z hz h0 => ?_, fun u hu hum a ha b hb e => ?_⟩, hf⟩
  · refine hP.ne z hz ?_
    have h3 : P =ᶠ[𝓝 z] fold ω c ∘ P' := by filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (hf w hw).symm
    rw [h3.deriv_eq, deriv_comp z (hfd.differentiableAt (hWo.mem_nhds (hm hz))) (hd.differentiableAt (isOpen_ball.mem_nhds hz)), h0, mul_zero]
  · obtain ⟨F, F1, F2, F3, F4⟩ := hP.lift (fold ω c ∘ u) (hfd.comp hu hum) hum a ha b hb (by rw [← hf b hb]; exact congrArg _ e)
    refine ⟨F, F1, F2, ?_, F4⟩
    exact eqOn_of_fold (hd.continuousOn.comp F1.continuousOn F2) hu.continuousOn (fun w hw => (hf _ (F2 hw)).trans (F3 w hw)) (fun w hw h3 => hc (h3 ▸ hum hw)) ha (by show P' (F a) = u a; rw [F4, e])

variable {k : ℕ} {D Γ : Set ℂ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- The surfaces of the tower. -/
def tsurf (ω : ℂ ≃ₜ ℂ) (c : ℂ) (D : Set ℂ) (K : Fin k → Set ℂ) (t : ℕ) : Set ℂ := foldDisc ω c D t \ ⋃ i, K i

/-- **A primitive cycle of bushes of a quadratic-like map.** `Γ` is a hole at the outer boundary of the range `D`. -/
structure Nest (ω : ℂ ≃ₜ ℂ) (c : ℂ) (D Γ : Set ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k) : Prop where
  tower : FoldTower ω c D
  cyc : PrimCycle ω c K next
  three : 3 ≤ k
  inD : ∀ i, K i ⊆ D
  orb : ∀ i j, ∃ n, next^[n] i = j
  outC : IsCompact Γ
  outN : Γ.Nonempty
  outD : Disjoint Γ D
  outR : ∃ Q, RingCov (tsurf ω c D K 0) Γ Q
  inner : closure (fold ω c ⁻¹' D) ⊆ D

namespace Nest

variable (N : Nest ω c D Γ K next)
include N

/-- The range is larger than the domain. -/
lemma proper : ∃ z ∈ D, fold ω c z ∉ D := by
  by_contra hno
  push Not at hno
  have h1 : closure D ⊆ D := (closure_mono (show D ⊆ fold ω c ⁻¹' D from fun z hz => hno z hz)).trans N.inner
  have h2 : IsClopen D := ⟨isClosed_of_closure_subset h1, N.tower.isOpen⟩
  exact NormedSpace.unbounded_univ ℝ ℂ ((h2.eq_univ ⟨c, N.tower.crit 0⟩) ▸ N.tower.bounded)

/-- Everything over the bushes is in all discs. -/
lemma over_disc {n : ℕ} {z : ℂ} (hz : (fold ω c)^[n] z ∈ ⋃ i, K i) (t : ℕ) : z ∈ foldDisc ω c D t := by
  have h1 : ∀ m : ℕ, (fold ω c)^[m + n] z ∈ ⋃ i, K i := fun m => by rw [Function.iterate_add_apply]; exact N.cyc.mapsTo.iterate m hz
  have h2 : z ∈ foldDisc ω c D (t + n) := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h1 t)
    exact N.inD i hi
  exact N.tower.disc_anti (Nat.le_add_right t n) h2

lemma sub_disc (t : ℕ) (i : Fin k) : K i ⊆ foldDisc ω c D t := fun z hz => N.over_disc (n := 0) (mem_iUnion.2 ⟨i, hz⟩) t

lemma isOpen_surf (t : ℕ) : IsOpen (tsurf ω c D K t) := (N.tower.isOpen_disc t).sdiff (isCompact_iUnion N.cyc.compact).isClosed

lemma surf_anti {s t : ℕ} (h : s ≤ t) : tsurf ω c D K t ⊆ tsurf ω c D K s := sdiff_subset_sdiff_left (N.tower.disc_anti h)

lemma escapes (s t : ℕ) : Escapes (tsurf ω c D K s) (tsurf ω c D K t) := N.tower.escapes s t (N.sub_disc t)

/-- The first surface with the given annular coverings, and the others. -/
lemma exists_holed (t : ℕ) : ∃ z₀ Pa, HoledDomain (tsurf ω c D K t) (foldDisc ω c D t)ᶜ K z₀ Pa :=
  N.tower.exists_holed N.three N.cyc.compact N.cyc.conn N.cyc.full N.cyc.nontrivial N.cyc.disj t (N.sub_disc t)

/-- Near the bushes the surfaces are the same. -/
lemma far (t : ℕ) (i : Fin k) : ∃ ε > 0, ∀ y, infDist y (K i) < ε → y ∈ foldDisc ω c D t := by
  obtain ⟨ε, hε, h1⟩ := (N.cyc.compact i).exists_thickening_subset_open (N.tower.isOpen_disc t) (N.sub_disc t i)
  exact ⟨ε, hε, fun y hy => h1 ((mem_thickening_iff_infDist_lt (N.cyc.nonempty i)).2 hy)⟩

lemma exists_dom (t : ℕ) : ∃ Q, Dom (tsurf ω c D K t) Q := by
  obtain ⟨z₀, Pa', H⟩ := N.exists_holed t
  have hy : (Pa' ⟨0, by have := N.three; omega⟩) 0 ∈ tsurf ω c D K t := (H.ringCov _).cov.maps (mem_ball_self one_pos)
  obtain ⟨Q, hQ, -⟩ := exists_discCov_at H.isOpen H.pieces.bounded hy
  exact ⟨Q, H.isOpen, H.connY, hQ⟩

lemma crit_off (n t : ℕ) : c ∉ (fold ω c)^[n] ⁻¹' tsurf ω c D K t := fun h => h.2 (N.cyc.mapsTo.iterate n N.cyc.crit)

lemma holo_pre (n t : ℕ) : DifferentiableOn ℂ ω (fold ω c ⁻¹' ((fold ω c)^[n] ⁻¹' tsurf ω c D K t)) := N.tower.holo.mono fun z hz => by
  have h1 : fold ω c z ∈ foldDisc ω c D (t + n) := by
    show (fold ω c)^[t + n] _ ∈ D
    rw [Function.iterate_add_apply]; exact hz.1
  exact N.tower.disc_anti (Nat.zero_le _) h1

/-- The coverings of the preimages of all orders. -/
theorem exists_cover (n : ℕ) {t : ℕ} (hP : IsDiscCov P (ball 0 1) (tsurf ω c D K t)) : ∃ P', IsDiscCov P' (ball 0 1) ((fold ω c)^[n] ⁻¹' tsurf ω c D K t) ∧ ∀ z ∈ ball (0 : ℂ) 1, (fold ω c)^[n] (P' z) = P z := by
  induction n with
  | zero => exact ⟨P, hP, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨P₁, h1, h2⟩ := ih
    obtain ⟨P', h3, h4⟩ := exists_cover_fold h1 ((N.isOpen_surf t).preimage (continuous_fold.iterate n)) (N.crit_off n t) (N.holo_pre n t)
    refine ⟨P', by rw [Function.iterate_succ, preimage_comp]; exact h3, fun z hz => ?_⟩
    rw [Function.iterate_succ_apply, h4 z hz, h2 z hz]

/-- **The levels.** The islands do not depend on the surface. -/
theorem exists_level (n : ℕ) : ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k), k ≤ k' ∧ k' ≤ 2 ^ n * k ∧ (∀ a, IsCompact (I a) ∧ IsPreconnected (I a) ∧ IsPreconnected (I a)ᶜ ∧ (I a).Nontrivial ∧ MapsTo (fold ω c)^[n] (I a) (K (b a))) ∧ (∀ a a', a ≠ a' → Disjoint (I a) (I a')) ∧ (∀ i y, (fold ω c)^[n] y ∈ K i → ∃ a, b a = i ∧ y ∈ I a) ∧
    (∀ t, (fold ω c)^[n] ⁻¹' tsurf ω c D K t = foldDisc ω c D (t + n) \ ⋃ a, I a) ∧ (∀ t s, Escapes (foldDisc ω c D s \ ⋃ a, I a) (foldDisc ω c D t \ ⋃ a, I a)) ∧
      ∀ (t : ℕ) (P : ℂ → ℂ), Dom (tsurf ω c D K t) P → ∃ (P' : ℂ → ℂ) (Pa' : Fin k' → ℂ → ℂ), Level ω c (tsurf ω c D K t) P K n I b P' Pa' := by
  obtain ⟨k', I, b, hk, hk', hI, hId, hfib⟩ := exists_islands_fold (ω := ω) (c := c) N.cyc.compact N.cyc.conn N.cyc.full N.cyc.nontrivial N.cyc.disj n
  have hID : ∀ t a, I a ⊆ foldDisc ω c D t := fun t a z hz => N.over_disc (mem_iUnion.2 ⟨b a, (hI a).2.2.2.2 hz⟩) t
  have hIU : ∀ z, (fold ω c)^[n] z ∈ ⋃ i, K i ↔ z ∈ ⋃ a, I a := fun z => by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨a, -, ha⟩ := hfib i z hi
      exact mem_iUnion.2 ⟨a, ha⟩
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨b a, (hI a).2.2.2.2 ha⟩
  have hpre : ∀ t, (fold ω c)^[n] ⁻¹' tsurf ω c D K t = foldDisc ω c D (t + n) \ ⋃ a, I a := fun t => by
    ext z
    show ((fold ω c)^[t] ((fold ω c)^[n] z) ∈ D ∧ (fold ω c)^[n] z ∉ ⋃ i, K i) ↔ ((fold ω c)^[t + n] z ∈ D ∧ z ∉ ⋃ a, I a)
    rw [hIU, Function.iterate_add_apply]
  refine ⟨k', I, b, hk, hk', hI, hId, hfib, hpre, fun t s => N.tower.escapes s t (hID t), fun t P hP => ?_⟩
  obtain ⟨z₀', Pa', H'⟩ := N.tower.exists_holed (N.three.trans hk) (fun a => (hI a).1) (fun a => (hI a).2.1) (fun a => (hI a).2.2.1) (fun a => (hI a).2.2.2.1) hId (t + n) (hID _)
  obtain ⟨P', h1, h2⟩ := N.exists_cover n hP.cov
  rw [← hpre] at H'
  exact ⟨P', Pa', ⟨_, _, H'⟩, ⟨H'.isOpen, H'.connY, h1⟩, h2, fun a => (hI a).2.2.2.2, hfib⟩

end Nest

end

end MLC.Waves

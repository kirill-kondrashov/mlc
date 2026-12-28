import MlcUnconditional.RingCover
import TauCeti.Topology.Covering.Comp
import TauCeti.Topology.Covering.Factorization
import TauCeti.Topology.Covering.Clopen

/-!
# The lift of a covering of rings to the covers

Stage 3 of `docs/plans/bounded_satellites.md`. Nothing of the external project is imported.

An iterate of the map is a covering of finite degree from the ring `V' ∖ T'` to the ring `V ∖ T`. In the coordinates of the complements of `T'` and `T` these are `𝔻 ∖ H'` and `𝔻 ∖ H`.

* `isCoveringMap_cover`: `z ↦ exp (2πi z)` is a covering of `𝔻 ∖ H` by `cover H`.
* `injective_of_simplyConnected`: a covering of a simply connected space by a connected one is injective.
* **`exists_cover_lift`**: a holomorphic covering `q` of finite degree from `𝔻 ∖ H'` to `𝔻 ∖ H` lifts to a conformal map `Q` of `cover H'` onto `cover H`, with `Q (z + 1) = Q z + n` for an integer `n ≠ 0`.
* `natAbs_le_encard`: every fibre of `q` has at least `|n|` points. So `|n|` is at most the degree, which is what the area bound of the Wave Lemma uses.
-/

open Set Filter Topology Complex Metric
open scoped Real

namespace MLC.Waves

open MLC.Foundations

noncomputable section

/-- **A covering of a simply connected space by a connected one is injective.** -/
theorem injective_of_simplyConnected {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PreconnectedSpace E] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {p : E → X} (hp : IsCoveringMap p) : Function.Injective p := by
  intro a b hab
  obtain ⟨σ, ⟨hσ1, hσ2⟩, -⟩ := hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) (p a) a rfl
  have h1 : σ ∘ p = id := hp.eq_of_comp_eq (σ.continuous.comp hp.continuous) continuous_id (funext fun x => congrFun hσ2 (p x)) a hσ1
  calc a = σ (p a) := hσ1.symm
    _ = σ (p b) := by rw [hab]
    _ = b := congrFun h1 b

/-- The multiplication by `2πi`, as a homeomorphism. -/
def mulTwoPi : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (2 * π * I : ℂ) two_pi_I_ne

/-- The covering of `𝔻 ∖ H` by its cover. -/
def coverMap (H : Set ℂ) : cover H → (ball (0 : ℂ) 1 \ H : Set ℂ) := fun z => ⟨exp (2 * π * I * z), z.2⟩

theorem isCoveringMap_cover {H : Set ℂ} (h0 : (0 : ℂ) ∈ H) : IsCoveringMap (coverMap H) := by
  have h1 : IsCoveringMapOn (exp ∘ mulTwoPi) (ball (0 : ℂ) 1 \ H) := (isCoveringMapOn_exp.comp_homeomorph mulTwoPi).mono fun t ht h => ht.2 (by rw [mem_singleton_iff.1 h]; exact h0)
  exact h1.isCoveringMap_restrictPreimage

variable {r r' : ℝ} {H H' : Set ℂ} (N : InnerSet r H) (N' : InnerSet r' H') {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (ball 0 1 \ H')) (hm : MapsTo q (ball 0 1 \ H') (ball 0 1 \ H))
  (hc : IsCoveringMap (hm.restrict q _ _)) (hfin : ∀ t, ((hm.restrict q _ _) ⁻¹' {t}).Finite)

include N N' hq hc hfin

/-- **The lift of a covering of rings.** -/
theorem exists_cover_lift : ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (cover H') ∧ BijOn Q (cover H') (cover H) ∧ (∀ z ∈ cover H', exp (2 * π * I * Q z) = q (exp (2 * π * I * z))) ∧
    ∃ n : ℤ, n ≠ 0 ∧ ∀ z ∈ cover H', Q (z + 1) = Q z + n := by
  have h0 : (0 : ℂ) ∈ H := N.ball (mem_closedBall_self N.pos.le)
  have h0' : (0 : ℂ) ∈ H' := N'.ball (mem_closedBall_self N'.pos.le)
  have hS' := isSimplyConnected_cover N'
  have hS := isSimplyConnected_cover N
  -- a logarithm on the cover
  have he : DifferentiableOn ℂ (fun z : ℂ => exp (2 * π * I * z)) (cover H') := by fun_prop
  obtain ⟨L, hL, hLe⟩ := Riem.exists_log_of_isSimplyConnected (isOpen_cover N') hS' (hq.comp he fun z hz => hz) (fun z hz h => (hm hz).2 (by rw [Function.comp_apply] at h; rw [h]; exact h0))
  set Q : ℂ → ℂ := fun z => L z / (2 * π * I) with hQ
  have hQe : ∀ z ∈ cover H', exp (2 * π * I * Q z) = q (exp (2 * π * I * z)) := fun z hz => by
    simp only [hQ]
    rw [mul_div_cancel₀ _ two_pi_I_ne, hLe z hz]
    rfl
  have hQd : DifferentiableOn ℂ Q (cover H') := hL.div_const _
  have hQm : MapsTo Q (cover H') (cover H) := fun z hz => by
    change exp (2 * π * I * Q z) ∈ ball (0 : ℂ) 1 \ H
    rw [hQe z hz]
    exact hm hz
  -- it is a covering of a simply connected space
  have : SimplyConnectedSpace (cover H') := hS'
  have : SimplyConnectedSpace (cover H) := hS
  have : LocallyPathConnectedSpace (cover H) := (isOpen_cover N).locallyPathConnectedSpace
  have hcomp : IsCoveringMap (hm.restrict q _ _ ∘ coverMap H') := hc.comp (isCoveringMap_cover h0') hfin
  have hcov : IsCoveringMap (hQm.restrict Q _ _) := by
    refine IsCoveringMap.of_comp_eq hcomp (isCoveringMap_cover h0) (hQd.continuousOn.mapsToRestrict hQm) (funext fun z => Subtype.ext ?_)
    exact hQe z z.2
  have hinj : InjOn Q (cover H') := hQm.restrict_inj.1 (injective_of_simplyConnected hcov)
  have hsurj : SurjOn Q (cover H') (cover H) := (hQm.restrict_surjective_iff).1 hcov.surjective
  refine ⟨Q, hQd, ⟨hQm, hinj, hsurj⟩, hQe, ?_⟩
  -- the translation
  have hint : ∀ z ∈ cover H', ∃ n : ℤ, Q (z + 1) - Q z = n := fun z hz => by
    have h1 : exp (2 * π * I * Q (z + 1)) = exp (2 * π * I * Q z) := by
      rw [hQe z hz, hQe _ (cover_add.2 hz), mul_add, exp_add, mul_one, exp_two_pi_mul_I, mul_one]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, ?_⟩
    have h2 : 2 * π * I * Q (z + 1) = 2 * π * I * (Q z + n) := by rw [hn]; ring
    rw [mul_left_cancel₀ two_pi_I_ne h2]
    ring
  obtain ⟨z₀, hz₀⟩ := hS'.nonempty
  obtain ⟨n, hn⟩ := hint z₀ hz₀
  have hcont : ContinuousOn (fun z => Q (z + 1) - Q z) (cover H') := (hQd.continuousOn.comp (by fun_prop) fun z hz => cover_add.2 hz).sub hQd.continuousOn
  have hconst : ∀ z ∈ cover H', Q (z + 1) - Q z = n := fun z hz => by
    have h1 : IsPreconnected ((fun z => Q (z + 1) - Q z) '' cover H') := (isPreconnected_cover N').image _ hcont
    have h2 : (fun z => Q (z + 1) - Q z) '' cover H' ⊆ range fun n : ℤ => (n : ℂ) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨m, hm⟩ := hint w hw
      exact ⟨m, hm.symm⟩
    have h3 : (range fun n : ℤ => (n : ℂ)).Countable := countable_range _
    exact ((h3.mono h2).isTotallyDisconnected _ subset_rfl h1 ⟨z, hz, rfl⟩ ⟨z₀, hz₀, rfl⟩).trans hn
  refine ⟨n, ?_, fun z hz => by rw [← hconst z hz]; ring⟩
  rintro rfl
  have h1 := hconst z₀ hz₀
  rw [Int.cast_zero, sub_eq_zero] at h1
  have h2 := hinj (cover_add.2 hz₀) hz₀ h1
  simp at h2

omit N' hq hc hfin in
/-- **The translation is at most the degree**: every fibre of `q` has at least `|n|` points. -/
theorem natAbs_le_encard {Q : ℂ → ℂ} (hQ : BijOn Q (cover H') (cover H)) (hQe : ∀ z ∈ cover H', exp (2 * π * I * Q z) = q (exp (2 * π * I * z))) {n : ℤ} (hn : ∀ z ∈ cover H', Q (z + 1) = Q z + n)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1 \ H) : (n.natAbs : ℕ∞) ≤ {s | s ∈ ball (0 : ℂ) 1 \ H' ∧ q s = t}.encard := by
  have h0 : (0 : ℂ) ∈ H := N.ball (mem_closedBall_self N.pos.le)
  have ht0 : t ≠ 0 := fun h => ht.2 (h ▸ h0)
  set w₀ : ℂ := Complex.log t / (2 * π * I) with hw₀
  have hew : ∀ j : ℤ, exp (2 * π * I * (w₀ + j)) = t := fun j => by
    rw [mul_add, exp_add, hw₀, mul_div_cancel₀ _ two_pi_I_ne, exp_log ht0, mul_comm (2 * π * I : ℂ) (j : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have hw : ∀ j : ℤ, w₀ + j ∈ cover H := fun j => by
    change exp (2 * π * I * (w₀ + j)) ∈ ball (0 : ℂ) 1 \ H
    rw [hew j]
    exact ht
  choose z hz hzQ using fun j : ℤ => hQ.surjOn (hw j)
  -- translations by integers
  have hadd : ∀ m : ℕ, ∀ x ∈ cover H', x + m ∈ cover H' ∧ Q (x + m) = Q x + m * n := fun m x hx => by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      have e : x + ((m + 1 : ℕ) : ℂ) = x + m + 1 := by push_cast; ring
      rw [e]
      refine ⟨cover_add.2 ih.1, ?_⟩
      rw [hn _ ih.1, ih.2]
      push_cast
      ring
  have hinj : InjOn (fun j : ℕ => exp (2 * π * I * z j)) (Finset.range n.natAbs : Set ℕ) := by
    have key : ∀ i j : ℕ, i < n.natAbs → j < n.natAbs → ∀ m : ℕ, z i = z j + m → i = j := fun i j hi hj m h => by
      have h1 := (hadd m _ (hz j)).2
      rw [← h, hzQ, hzQ] at h1
      have h2 : (i : ℤ) = j + m * n := by
        have : ((i : ℤ) : ℂ) = ((j + m * n : ℤ) : ℂ) := by push_cast at h1 ⊢; linear_combination h1
        exact_mod_cast this
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simpa using h2
      · exfalso
        have h3 : (n.natAbs : ℤ) ≤ |(m : ℤ) * n| := by
          rw [abs_mul, Int.natCast_natAbs, Nat.abs_cast]
          exact le_mul_of_one_le_left (abs_nonneg n) (by exact_mod_cast hm0)
        have h4 : |(m : ℤ) * n| < n.natAbs := by
          rw [abs_lt]
          constructor <;> omega
        omega
    intro i hi j hj hij
    simp only [Finset.coe_range, mem_Iio] at hi hj
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hij
    have h1 : z i = z j + m := by
      have : 2 * π * I * z i = 2 * π * I * (z j + m) := by rw [hm]; ring
      exact mul_left_cancel₀ two_pi_I_ne this
    rcases le_total 0 m with h2 | h2
    · lift m to ℕ using h2
      exact key i j hi hj m (by exact_mod_cast h1)
    · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat h2
      refine (key j i hj hi k ?_).symm
      rw [h1, hk]
      push_cast
      ring
  have hsub : (fun j : ℕ => exp (2 * π * I * z j)) '' (Finset.range n.natAbs : Set ℕ) ⊆ {s | s ∈ ball (0 : ℂ) 1 \ H' ∧ q s = t} := by
    rintro _ ⟨j, -, rfl⟩
    refine ⟨hz j, ?_⟩
    simp only
    rw [← hQe _ (hz j), hzQ, hew]
  calc (n.natAbs : ℕ∞) = (Finset.range n.natAbs : Set ℕ).encard := by rw [encard_coe_eq_coe_finsetCard, Finset.card_range]
    _ = ((fun j : ℕ => exp (2 * π * I * z j)) '' (Finset.range n.natAbs : Set ℕ)).encard := hinj.encard_image.symm
    _ ≤ _ := encard_le_encard hsub

end

end MLC.Waves

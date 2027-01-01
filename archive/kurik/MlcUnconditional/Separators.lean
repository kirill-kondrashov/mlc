import MlcUnconditional.Primitive
import MlcUnconditional.EnergyPieces

/-!
# Separating functions: large copies cannot come near a nest that does not shrink

A function `u` that is `1` on a copy and `0` on the intersection of a nest, with energy `∫ |∇u|² ≤ C`, is a separating ring of modulus `≥ 1/C` in the language of capacities.

* **`log_le_energy`**: if a continuum where `u = 1` and one where `u = 0` both cross the annulus `a < |z - c| < b`, then `∫ |∇u|² ≥ log (b/a) / 2π`: every circle of the annulus meets both.
* `accumulation_at`: large copies of a family come arbitrarily near every point of a continuum in the intersection of a nest that does not shrink.
* `Separated S`: near every point of the intersection of a nest that does not shrink, the copies of `S` have separating functions of bounded energy.
* **`finite_large_of_separated`**, `shrinks_of_separated`: then only finitely many copies of `S` are large, and nests with fast levels from `S` shrink. The types may be primitive.

So what is left for the fast primitive levels is `Separated` for the primitive types: a bound for energies, in one annulus and for one copy at a time. The energy estimate over the parameter pieces
(`GraphFamily.energy_bound`) is the tool of this repository for such bounds. `Separated` is not proved here.
-/

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

/-! ## The copies near a nest that does not shrink -/

/-- A continuum that comes near a point and is not small crosses the circles about the point. -/
lemma exists_dist_eq {E : Set M} (hE : IsPreconnected E) {c p : M} (hp : p ∈ E) {a r δ : ℝ} (hpa : dist p c ≤ a) (har : a < r) (hr : 2 * r < δ) (hδ : δ ≤ diam E) : ∃ q ∈ E, dist q c = r := by
  obtain ⟨q, hq, hqr⟩ : ∃ q ∈ E, r ≤ dist q c := by
    by_contra h
    push Not at h
    have h1 := (diam_mono (fun q hq => mem_ball.2 (h q hq)) isBounded_ball).trans (diam_ball (x := c) (dist_nonneg.trans (hpa.trans har.le)))
    linarith
  exact hE.intermediate_value hp hq (by fun_prop : Continuous fun q : M => dist q c).continuousOn ⟨hpa.trans har.le, hqr⟩

/-- **Large copies come near every point of a continuum in a nest that does not shrink.** -/
theorem accumulation_at {S : Set T.P} {δ : ℝ} (hδ : 0 < δ) (hS : {i ∈ S | δ ≤ diam (T.copy [i])}.Infinite) :
    ∃ (l : ℕ → T.P) (A : Set M), A ⊆ ⋂ n, T.copy (T.pre l n) ∧ IsClosed A ∧ IsPreconnected A ∧ A.Nonempty ∧ δ ≤ diam A ∧
      (∀ a ∈ A, ∀ b ∈ A, Research.LocallyConnectedAtSet M a → Research.LocallyConnectedAtSet M b → a = b) ∧
      ∀ c ∈ A, ∀ V ∈ 𝓝 c, ∀ J : Set T.P, J.Finite → ∃ i ∈ S, i ∉ J ∧ δ ≤ diam (T.copy [i]) ∧ (T.copy [i] ∩ V).Nonempty := by
  set I := {i ∈ S | δ ≤ diam (T.copy [i])} with hI
  have hne : NeBot (cofinite ⊓ 𝓟 I) := cofinite_inf_principal_neBot_iff.2 hS
  let 𝒰 : Ultrafilter T.P := Ultrafilter.of (cofinite ⊓ 𝓟 I)
  have hle : (𝒰 : Filter T.P) ≤ cofinite ⊓ 𝓟 I := Ultrafilter.of_le _
  have hIU : ∀ᶠ i in (𝒰 : Filter T.P), i ∈ I := (hle.trans inf_le_right) (mem_principal_self I)
  have hfin : ∀ J : Set T.P, J.Finite → ∀ᶠ i in (𝒰 : Filter T.P), i ∉ J := fun J hJ => (hle.trans inf_le_left) hJ.compl_mem_cofinite
  have h𝒰 : ∀ s ∈ 𝒰, s.Infinite := fun s hs hs' => by
    obtain ⟨i, h2, h3⟩ := (Filter.nonempty_of_mem (Filter.inter_mem hs (hfin s hs')))
    exact h3 h2
  have hdiam : δ ≤ diam (limitSet 𝒰) := le_diam_limitSet (hIU.mono fun i hi => hi.2)
  choose f hf using fun w : {w : List T.P // limitSet 𝒰 ⊆ T.copy w} => exists_next h𝒰 (hδ.trans_le hdiam) w.2
  let L : ℕ → {w : List T.P // limitSet 𝒰 ⊆ T.copy w} := fun n => Nat.rec ⟨[], fun x _ => ⟨x, rfl⟩⟩ (fun _ w => ⟨w.1 ++ [f w], hf w⟩) n
  let l : ℕ → T.P := fun n => f (L n)
  have hL : ∀ n, T.pre l n = (L n).1 := fun n => by
    induction n with
    | zero => simp [TuningData.pre, L]
    | succ n ih => rw [T.pre_add, ih]; rfl
  refine ⟨l, limitSet 𝒰, subset_iInter fun n => by rw [hL]; exact (L n).2, isClosed_limitSet, isPreconnected_limitSet, limitSet_nonempty, hdiam,
    fun a ha b hb ha' hb' => eq_of_locallyConnectedAt h𝒰 ha hb ha' hb', fun c hc V hV J hJ => ?_⟩
  obtain ⟨i, ⟨h1, h2⟩, h3⟩ := ((hIU.and (hfin J hJ)).and (hc V hV)).exists
  exact ⟨i, h1.1, h2, h1.2, h3⟩

/-- **Separating functions of bounded energy.** Near every point `c` of the intersection of a nest that does not shrink, all but finitely many copies of the family that come near `c` have a `C¹`
function that is `1` on the copy and `0` on the intersection, in a disc about `c`, with an energy bounded by one constant. -/
def Separated (S : Set T.P) : Prop := ∀ l : ℕ → T.P, ¬ Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) → ∀ c ∈ ⋂ n, T.copy (T.pre l n),
  ∃ s > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ V ∈ 𝓝 c, ∃ J : Set T.P, J.Finite ∧ ∀ i ∈ S, i ∉ J → (T.copy [i] ∩ V).Nonempty → ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧
    (∀ x ∈ T.copy [i], dist x c < s → u x = 1) ∧ (∀ x ∈ ⋂ n, T.copy (T.pre l n), dist x c < s → u x = 0) ∧ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤ C

/-- **In a separated family only finitely many copies are large.** -/
theorem finite_large_of_separated {S : Set T.P} (hS : Separated S) {δ : ℝ} (hδ : 0 < δ) : {i ∈ S | δ ≤ diam (T.copy [i])}.Finite := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  by_contra h
  obtain ⟨l, A, hA, -, hAc, ⟨c, hc⟩, hAd, -, hacc⟩ := accumulation_at hδ h
  obtain ⟨s, hs, C, hC, V, hV, J, hJ, hsep⟩ := hS l (fun h' => by
    obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds hδ)).exists
    exact absurd (hAd.trans (diam_mono (hA.trans (iInter_subset _ n)) isBounded_of_compactSpace)) (not_le.2 hn)) c (hA hc)
  -- an annulus with a large ratio
  set b := min s (δ / 3) with hb
  have hb0 : 0 < b := lt_min hs (by linarith)
  set a := b * Real.exp (-(2 * π * (C.toReal + 1))) with ha
  have ha0 : 0 < a := by positivity
  have hab : a < b := by
    rw [ha]; refine mul_lt_of_lt_one_right hb0 ((Real.exp_lt_exp.2 ?_).trans_eq Real.exp_zero)
    have := Real.pi_pos; have := ENNReal.toReal_nonneg (a := C); nlinarith
  obtain ⟨i, hi, hiJ, hid, p, hp, hpV⟩ := hacc c hc (V ∩ ball c a) (inter_mem hV (ball_mem_nhds c ha0)) J hJ
  obtain ⟨u, hu, u1, u0, hE⟩ := hsep i hi hiJ ⟨p, hp, hpV.1⟩
  have hrange : ∀ r ∈ Ioo a b, r < s ∧ 2 * r < δ := fun r hr => ⟨hr.2.trans_le (min_le_left _ _), by have := hr.2.trans_le (min_le_right s (δ / 3)); linarith⟩
  have h1 := log_le_energy hu ha0 hab (c := (c : ℂ))
    (fun r hr => by
      obtain ⟨q, hq, hqr⟩ := exists_dist_eq (isPreconnected_copy [i]) hp (mem_ball.1 hpV.2).le hr.1 (hrange r hr).2 hid
      exact ⟨q, hqr, u1 q hq (hqr.trans_lt (hrange r hr).1)⟩)
    fun r hr => by
      obtain ⟨q, hq, hqr⟩ := exists_dist_eq hAc hc (a := a) (by rw [dist_self]; exact ha0.le) hr.1 (hrange r hr).2 hAd
      exact ⟨q, hqr, u0 q (hA hq) (hqr.trans_lt (hrange r hr).1)⟩
  have h2 : Real.log (b / a) / (2 * π) = C.toReal + 1 := by
    have e : b / a = Real.exp (2 * π * (C.toReal + 1)) := by rw [ha, Real.exp_neg]; field_simp
    rw [e, Real.log_exp]; have := Real.pi_pos; field_simp
  rw [h2] at h1
  have h3 := (h1.trans hE).trans_eq (ENNReal.ofReal_toReal hC).symm
  rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h3
  linarith

/-- **Nests with fast levels from a separated family shrink.** -/
theorem shrinks_of_separated {S : Set T.P} (hS : Separated S) : ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m, l m ∈ S ∧ Q (T.pre l m) k ≤ T.period (l m)) →
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := shrinks_of_finite_large fun _ hδ => finite_large_of_separated hS hδ

end MLC.Necklace

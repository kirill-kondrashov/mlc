import MLC.MilSC
import MlcUnconditional.NeutralCharts

/-!
# Two lemmas of the external project without Jaswal's proposition on nearly neutral cycles

`MilS.exists_sheet` and `LitRen.Words.word_of_par` are the only two lemmas through which Proposition 9.2 of Jaswal's preprint on nearly neutral cycles (`Quad.prop_9_2`) enters the facts on the small copies that we use (`scripts/proof_path.lean`). Here they are proved with the same statements from
`Neutral.exists_chart`. The names begin with `MLC.Free`; `Transplant.lean` puts them in the place of the old ones.
-/

open Set Metric Filter Topology Complex Function
open MLC.Quad MLC.SatRoot MLC.MilS MLC.ParamFacts MLC.FinOrb

namespace MLC.Free

/-- `MilS.exists_sheet`, by `Neutral.exists_chart`. -/
theorem MilS.exists_sheet : type_of% @MLC.MilS.exists_sheet := by
  intro c y l p _ _ _ D h1 h2
  have : NeZero p := ⟨D.pos.ne'⟩
  obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle D
  obtain ⟨ρ, hρ, Ψ, hd, hi, h4, hm⟩ := Neutral.exists_chart B (by rw [hB]; exact h1) (by rw [hB]; exact h2)
  rw [hB] at hd hi h4 hm
  have hl : l ∈ ball l ρ := mem_ball_self hρ
  have han : AnalyticAt ℂ Ψ l := hd.analyticAt (isOpen_ball.mem_nhds hl)
  refine ⟨Ψ, h4, han, Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi hl, good_of_frequently han h2 (Eventually.frequently ?_)⟩
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hl)] with x hx
  obtain ⟨W, hW⟩ := hm x hx
  have := isCycle_of_cycle W 0; rw [hW] at this; exact ⟨_, this⟩

/-- In the unit disc the function of `Neutral.exists_chart` is one multiplier chart. -/
lemma exists_multChart (hDH : Quad.Charts) {p : ℕ} [NeZero p] {l : ℂ} {ρ : ℝ} {Ψ : ℂ → ℂ} (h1 : ‖l‖ = 1) (hρ : 0 < ρ) (hd : DifferentiableOn ℂ Ψ (ball l ρ)) (hm : ∀ y ∈ ball l ρ, ∃ W : Cycle (Ψ y) p, W.mult = y) :
    ∃ ψ, MultChart p ψ ∧ EqOn Ψ ψ (ball 0 1 ∩ ball l ρ) := by
  set I : Set ℂ := ball 0 1 ∩ ball l ρ with hI
  have hIo : IsOpen I := isOpen_ball.inter isOpen_ball
  have hIc : IsPreconnected I := ((convex_ball (0 : ℂ) 1).inter (convex_ball l ρ)).isPreconnected
  obtain ⟨x₀, hx₀⟩ : I.Nonempty := by
    rw [hI, inter_comm]
    exact mem_closure_iff_nhds.1 (show l ∈ closure (ball (0 : ℂ) 1) by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, h1]) _ (isOpen_ball.mem_nhds (mem_ball_self hρ))
  obtain ⟨W, hW⟩ := hm x₀ hx₀.2
  obtain ⟨ψ, hψ, h0⟩ := hDH p (Ψ x₀) W (by rw [hW]; exact mem_ball_zero_iff.1 hx₀.1)
  rw [hW] at h0
  refine ⟨ψ, hψ, ?_⟩
  let A : Set ℂ := {x | ∀ᶠ w in 𝓝 x, Ψ w = ψ w}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  -- where the two functions agree, they agree nearby
  have key : ∀ x ∈ I, Ψ x = ψ x → x ∈ A := fun x hx he => by
    have a1 : AnalyticAt ℂ ψ x := hψ.diff.analyticAt (isOpen_ball.mem_nhds hx.1)
    have a2 : ContinuousAt Ψ x := (hd.analyticAt (isOpen_ball.mem_nhds hx.2)).continuousAt
    have h5 : deriv ψ x ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hψ.diff hψ.inj hx.1
    have h6 : map ψ (𝓝 x) = 𝓝 (ψ x) := (a1.hasStrictDerivAt).map_nhds_eq h5
    have h7 : ψ '' ball 0 1 ∈ 𝓝 (Ψ x) := by rw [he, ← h6]; exact image_mem_map (isOpen_ball.mem_nhds hx.1)
    filter_upwards [a2.preimage_mem_nhds h7, hIo.mem_nhds hx] with w ⟨u, hu, hw⟩ hwI
    obtain ⟨z, hz⟩ := multChart_cycle hψ hu
    obtain ⟨W', hW'⟩ := hm w hwI.2
    have hz' := isCycle_of_cycle W' 0
    rw [hW'] at hz'
    rw [hw] at hz
    rw [← hw, _root_.MLC.MilS.mult_unique hz hz' (mem_ball_zero_iff.1 hu) (mem_ball_zero_iff.1 hwI.1)]
  have h1 : I ⊆ A := by
    refine hIc.subset_of_closure_inter_subset hA ⟨x₀, hx₀, key x₀ hx₀ h0.symm⟩ ?_
    rintro x ⟨hx, hxI⟩
    refine key x hxI ?_
    have a1 : ContinuousAt Ψ x := (hd.analyticAt (isOpen_ball.mem_nhds hxI.2)).continuousAt
    have a2 : ContinuousAt ψ x := (hψ.diff.analyticAt (isOpen_ball.mem_nhds hxI.1)).continuousAt
    have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have b1 : Tendsto Ψ (𝓝[A] x) (𝓝 (Ψ x)) := a1.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique b1 ((a2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw using (hw.self_of_nhds).symm
  exact fun x hx => (h1 hx).self_of_nhds

open MLC.LitRen in
/-- `LitRen.Words.word_of_par`, by `Neutral.exists_chart`. -/
theorem LitRen.Words.word_of_par : type_of% @MLC.LitRen.Words.word_of_par := by
  intro T W r y l p q h hq hl
  have : NeZero p := ⟨h.pos.ne'⟩
  rcases (show q = 1 ∨ 2 ≤ q by omega) with rfl | hq2
  · have hl1 : l = 1 := by simpa using hl.pow_eq_one
    subst hl1
    obtain ⟨ψ, h1, h2⟩ := W.cluster_one h
    obtain ⟨u, h3, -, h4⟩ := W.word_of_chart h1
    exact ⟨u, by rw [h3, mul_one], (MLC.LitRen.Words.cluster_eq h2 h4).symm, fun h => by omega⟩
  · have : NeZero (p * q) := ⟨Nat.mul_ne_zero h.pos.ne' hq.ne'⟩
    have h1 : ‖l‖ = 1 := hl.norm'_eq_one hq.ne'
    have h2 : l ≠ 1 := hl.ne_one (by omega)
    obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle h
    obtain ⟨ρ, hρ, Ψ, hd, hi, h4, hm⟩ := Neutral.exists_chart B (by rw [hB]; exact h1) (by rw [hB]; exact h2)
    rw [hB] at hd hi h4 hm
    have hlρ : l ∈ ball l ρ := mem_ball_self hρ
    have han : AnalyticAt ℂ Ψ l := hd.analyticAt (isOpen_ball.mem_nhds hlρ)
    have hG : Good Ψ p l := good_of_frequently han h2 (Eventually.frequently (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hlρ)] with y hy
      obtain ⟨W', hW'⟩ := hm y hy
      have := isCycle_of_cycle W' 0; rw [hW'] at this; exact ⟨_, this⟩))
    obtain ⟨ψ', hA⟩ := (exists_attached W.leau W.charts hq2 hl han (Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi hlρ) hG).1
    rw [h4] at hA
    obtain ⟨u, h5, -, h6⟩ := W.word_of_chart hA.chart
    refine ⟨u, h5, (MLC.LitRen.Words.cluster_eq hA.root h6).symm, fun _ => ?_⟩
    obtain ⟨ψ, h7, h8⟩ := exists_multChart W.charts h1 hρ hd hm
    obtain ⟨v, h9, h10, -⟩ := W.word_of_chart h7
    refine ⟨v, h9, ?_⟩
    have a1 : ContinuousWithinAt Ψ (ball 0 1 ∩ ball l ρ) l := (hd.continuousOn l hlρ).mono inter_subset_right
    have a2 : l ∈ closure (ball (0 : ℂ) 1 ∩ ball l ρ) := by
      rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨hlρ, by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, h1]⟩
    have a3 := a1.mem_closure_image a2
    rw [h4, h8.image_eq] at a3
    exact h10 ▸ closure_mono (image_mono inter_subset_left) a3

end MLC.Free

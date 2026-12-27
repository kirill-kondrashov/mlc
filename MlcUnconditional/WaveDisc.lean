import MlcUnconditional.WaveRing
import Mlc.Foundations.FWindLogLift
import Mlc.Foundations.FDynWakeConnected

/-!
# The lift of an interval for a disc in place of the plane

Stage 3 of `docs/plans/bounded_satellites.md`, the case that the renormalizations need. Nothing of the external project is imported.

`V` is a disc around the tree `T`, `V' ⊆ V` the domain of the iterate and `T' ⊇ T` the preimage of `T`. In the round coordinate of `V ∖ T`, where `T` is at `|t| = 1` and the boundary of `V` at `|t| = r`, the ring `V' ∖ T'` is the image of a map `θ` (`RingMap`). The disc `|t| ≤ r` and the part of `V` outside `V'` form a compact connected set `H`; the rest,
outside `H` and the image of `θ`, is `|t| ≥ 1` and the part of `T'` outside `T`.

* `isPreconnected_exp_preimage`: the points `z` with `exp (2πi z)` in a connected open set around `0` form a connected set.
* `outRadius θ ρ H`: the radius of the preimage under `θ`, `ρ` on `H` and `1` on the rest; it is continuous.
* **`exists_lift_of_ring`**: the `Lift`, with area `7 D h`, where `h` is the height of the strip, so `1/h` is the width of `V ∖ T`.
* **`width_above_le_of_disc`**: the Wave Lemma: the arcs above each side have width at most `56 D / h + 3 h`.
-/

open Set Filter Topology MeasureTheory Complex Metric
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Foundations

noncomputable section

/-- **The preimage of a connected open set under `z ↦ exp (2πi z)`** is connected, if it contains a connected set `Q` with all its translates: every point is joined to `Q` by a lift of a path. -/
theorem isPreconnected_exp_preimage_of {Y : Set ℂ} (hYo : IsOpen Y) (hY : IsPreconnected Y) (hY0 : (0 : ℂ) ∉ Y) {Q : Set ℂ} (hQc : IsPreconnected Q) {x₀ : ℂ} (hx₀Q : x₀ ∈ Q) (hQS : ∀ z ∈ Q, exp (2 * π * I * z) ∈ Y)
    (hQim : ∀ z, exp (2 * π * I * z) = exp (2 * π * I * x₀) → z ∈ Q) : IsPreconnected {z : ℂ | exp (2 * π * I * z) ∈ Y} := by
  have hp := hQS x₀ hx₀Q
  have hYp : IsPathConnected Y := hYo.isConnected_iff_isPathConnected.1 ⟨⟨_, hp⟩, hY⟩
  refine isPreconnected_of_forall x₀ fun z hz => ?_
  obtain ⟨γ, hγ⟩ := hYp.joinedIn (exp (2 * π * I * z)) hz _ hp
  obtain ⟨L, hL0, hL⟩ : ∃ L : C(unitInterval, ℂ), L 0 = 2 * π * I * z ∧ ∀ t, exp (L t) = γ t := by
    obtain ⟨L, hL⟩ := Wind.exists_continuous_log γ.toContinuousMap fun t h0 => hY0 (h0 ▸ hγ t)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (show exp (2 * π * I * z) = exp (L 0) by rw [hL 0]; exact γ.source.symm)
    refine ⟨⟨fun t => L t + n * (2 * π * I), L.continuous.add continuous_const⟩, hn.symm, fun t => ?_⟩
    change exp (L t + n * (2 * π * I)) = γ t
    rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, hL t]
    rfl
  set δ : unitInterval → ℂ := fun t => L t / (2 * π * I) with hδ
  have hδc : Continuous δ := L.continuous.div_const _
  have hδe : ∀ t, exp (2 * π * I * δ t) = γ t := fun t => by rw [hδ]; simp only; rw [mul_div_cancel₀ _ two_pi_I_ne, hL]
  have h0 : δ 0 = z := by simp only [hδ, hL0]; rw [mul_div_cancel_left₀ _ two_pi_I_ne]
  have h1 : δ 1 ∈ Q := hQim _ (by rw [hδe, γ.target])
  refine ⟨range δ ∪ Q, union_subset ?_ hQS, .inr hx₀Q, .inl ⟨0, h0⟩, IsPreconnected.union _ ⟨1, rfl⟩ h1 (isPreconnected_range hδc) hQc⟩
  rintro _ ⟨t, rfl⟩
  rw [mem_ofPred_eq, hδe]
  exact hγ t

/-- **The preimage of a connected open set around `0`** under `z ↦ exp (2πi z)` is connected: every point of it is joined to the points of large height. -/
theorem isPreconnected_exp_preimage {X : Set ℂ} (hXo : IsOpen X) (hXc : IsPreconnected X) {r : ℝ} (hr : 0 < r) (hrX : closedBall (0 : ℂ) r ⊆ X) : IsPreconnected {z : ℂ | exp (2 * π * I * z) ∈ X} := by
  have hpi := Real.two_pi_pos
  -- the points of large height
  set y₀ : ℝ := -(Real.log r / (2 * π)) with hy₀
  have hQiff : ∀ z : ℂ, y₀ ≤ z.im ↔ ‖exp (2 * π * I * z)‖ ≤ r := fun z => by
    rw [norm_exp_two_pi, ← Real.le_log_iff_exp_le hr, hy₀, neg_le, le_div_iff₀ hpi]
    constructor <;> intro h <;> linarith
  have hx₀ : y₀ ≤ ((y₀ : ℂ) * I).im := by simp
  have h := isPreconnected_exp_preimage_of (hXo.sdiff isClosed_singleton) (Quadratic.IsPreconnected.diff_singleton_of_isOpen hXo hXc 0) (fun h => h.2 rfl) (Q := {z | y₀ ≤ z.im}) (convex_halfSpace_im_ge y₀).isPreconnected hx₀
    (fun z hz => ⟨hrX (mem_closedBall_zero_iff.2 ((hQiff z).1 hz)), exp_ne_zero _⟩) (fun z hz => (hQiff z).2 (by rw [hz]; exact (hQiff _).1 hx₀))
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨hz, exp_ne_zero _⟩, fun hz => hz.1⟩

/-! ### The radius -/

/-- The radius of the preimage under `θ` in the ring, `ρ` on `H`, and `1` on the rest. -/
def outRadius (θ : ℂ → ℂ) (ρ : ℝ) (H : Set ℂ) (t : ℂ) : ℝ := by
  classical
  exact if t ∈ H then ρ else if t ∈ θ '' ring ρ then ‖Function.invFunOn θ (ring ρ) t‖ else 1

/-- **The inner set of a ring map**: `H` is a compact connected set in the unit disc, around the disc of radius `r`, off the image of `θ`; the points `θ s` tend to `H` as `|s| → ρ`, and to the rest as `|s| → 1`. The last two conditions are stated as closedness of the sublevel and the superlevel sets of the radius. -/
structure Inner (ρ : ℝ) (θ : ℂ → ℂ) (r : ℝ) (H : Set ℂ) : Prop where
  pos : 0 < r
  ball : closedBall (0 : ℂ) r ⊆ H
  sub : ∀ t ∈ H, ‖t‖ < 1
  closed : IsClosed H
  conn : IsPreconnected H
  disj : Disjoint H (θ '' ring ρ)
  low : ∀ c, ρ < c → c < 1 → IsClosed (H ∪ θ '' {s | ρ < ‖s‖ ∧ ‖s‖ ≤ c})
  high : ∀ c, ρ < c → c < 1 → IsClosed ((H ∪ θ '' ring ρ)ᶜ ∪ θ '' {s | c ≤ ‖s‖ ∧ ‖s‖ < 1})

section Radius

variable {ρ r : ℝ} {θ Λ : ℂ → ℂ} {H : Set ℂ} (T : RingMap ρ θ Λ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (N : Inner ρ θ r H)

lemma outRadius_of_mem {t : ℂ} (ht : t ∈ H) : outRadius θ ρ H t = ρ := by rw [outRadius, ite_eq_left ht]

include T N in
lemma outRadius_image {s : ℂ} (hs : s ∈ ring ρ) : outRadius θ ρ H (θ s) = ‖s‖ := by
  have h1 : θ s ∉ H := fun h => disjoint_left.1 N.disj h ⟨s, hs, rfl⟩
  rw [outRadius, ite_eq_right h1, ite_eq_left ⟨s, hs, rfl⟩, T.inj.leftInvOn_invFunOn hs]

lemma outRadius_of_notMem {t : ℂ} (h1 : t ∉ H) (h2 : t ∉ θ '' ring ρ) : outRadius θ ρ H t = 1 := by rw [outRadius, ite_eq_right h1, ite_eq_right h2]

include T N in
/-- The three cases. -/
lemma outRadius_cases (t : ℂ) : (t ∈ H ∧ outRadius θ ρ H t = ρ) ∨ (∃ s ∈ ring ρ, θ s = t ∧ outRadius θ ρ H t = ‖s‖) ∨ (t ∉ H ∧ t ∉ θ '' ring ρ ∧ outRadius θ ρ H t = 1) := by
  by_cases h1 : t ∈ H
  · exact .inl ⟨h1, outRadius_of_mem h1⟩
  by_cases h2 : t ∈ θ '' ring ρ
  · obtain ⟨s, hs, rfl⟩ := h2
    exact .inr (.inl ⟨s, hs, rfl, outRadius_image T N hs⟩)
  · exact .inr (.inr ⟨h1, h2, outRadius_of_notMem h1 h2⟩)

include T N hρ1 in
lemma le_outRadius (t : ℂ) : ρ ≤ outRadius θ ρ H t ∧ outRadius θ ρ H t ≤ 1 := by
  rcases outRadius_cases T N t with ⟨-, h⟩ | ⟨s, hs, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
  exacts [⟨le_rfl, hρ1.le⟩, ⟨hs.1.le, hs.2.le⟩, ⟨hρ1.le, le_rfl⟩]

include T N in
lemma outRadius_le_iff {c : ℝ} (hc : ρ < c) (hc1 : c < 1) {t : ℂ} : outRadius θ ρ H t ≤ c ↔ t ∈ H ∪ θ '' {s | ρ < ‖s‖ ∧ ‖s‖ ≤ c} := by
  constructor
  · intro h
    rcases outRadius_cases T N t with ⟨h1, -⟩ | ⟨s, hs, hst, h2⟩ | ⟨-, -, h2⟩
    · exact .inl h1
    · exact .inr ⟨s, ⟨hs.1, h2 ▸ h⟩, hst⟩
    · linarith
  · rintro (h | ⟨s, hs, rfl⟩)
    · rw [outRadius_of_mem h]; exact hc.le
    · rw [outRadius_image T N ⟨hs.1, hs.2.trans_lt hc1⟩]; exact hs.2

include T N in
lemma le_outRadius_iff {c : ℝ} (hc : ρ < c) (hc1 : c < 1) {t : ℂ} : c ≤ outRadius θ ρ H t ↔ t ∈ (H ∪ θ '' ring ρ)ᶜ ∪ θ '' {s | c ≤ ‖s‖ ∧ ‖s‖ < 1} := by
  constructor
  · intro h
    rcases outRadius_cases T N t with ⟨-, h2⟩ | ⟨s, hs, hst, h2⟩ | ⟨h1, h2, -⟩
    · linarith
    · exact .inr ⟨s, ⟨h2 ▸ h, hs.2⟩, hst⟩
    · exact .inl fun h' => h'.elim h1 h2
  · rintro (h | ⟨s, hs, rfl⟩)
    · rw [outRadius_of_notMem (fun h' => h (.inl h')) fun h' => h (.inr h')]; exact hc1.le
    · rw [outRadius_image T N ⟨hc.trans_le hs.1, hs.2⟩]; exact hs.1

include T N hρ1 in
lemma continuous_outRadius : Continuous (outRadius θ ρ H) := by
  have hb := le_outRadius T hρ1 N
  -- the open superlevel and sublevel sets
  have h1 : ∀ c, ρ < c → c < 1 → IsOpen {t | c < outRadius θ ρ H t} := fun c hc hc1 => by
    have : {t | c < outRadius θ ρ H t} = (H ∪ θ '' {s | ρ < ‖s‖ ∧ ‖s‖ ≤ c})ᶜ := by
      ext t; rw [mem_compl_iff, ← outRadius_le_iff T N hc hc1, not_le]; rfl
    rw [this]; exact (N.low c hc hc1).isOpen_compl
  have h2 : ∀ c, ρ < c → c < 1 → IsOpen {t | outRadius θ ρ H t < c} := fun c hc hc1 => by
    have : {t | outRadius θ ρ H t < c} = ((H ∪ θ '' ring ρ)ᶜ ∪ θ '' {s | c ≤ ‖s‖ ∧ ‖s‖ < 1})ᶜ := by
      ext t; rw [mem_compl_iff, ← le_outRadius_iff T N hc hc1, not_le]; rfl
    rw [this]; exact (N.high c hc hc1).isOpen_compl
  refine OrderTopology.continuous_iff.2 fun c => ⟨?_, ?_⟩
  · change IsOpen {t | c < outRadius θ ρ H t}
    rcases lt_or_ge c 1 with hc1 | hc1
    · rcases lt_trichotomy c ρ with hc | rfl | hc
      · rw [show {t | c < outRadius θ ρ H t} = univ from eq_univ_of_forall fun t => hc.trans_le (hb t).1]
        exact isOpen_univ
      · have : {t | c < outRadius θ c H t} = Hᶜ := by
          ext t
          constructor
          · intro h ht
            rw [mem_ofPred_eq, outRadius_of_mem ht] at h
            exact lt_irrefl _ h
          · intro ht
            rcases outRadius_cases T N t with ⟨h, -⟩ | ⟨s, hs, -, h⟩ | ⟨-, -, h⟩
            · exact absurd h ht
            · rw [mem_ofPred_eq, h]; exact hs.1
            · rw [mem_ofPred_eq, h]; exact hc1
        rw [this]
        exact N.closed.isOpen_compl
      · exact h1 c hc hc1
    · rw [show {t | c < outRadius θ ρ H t} = ∅ from eq_empty_of_forall_notMem fun t ht => absurd ((hb t).2.trans hc1) (not_le.2 ht)]
      exact isOpen_empty
  · change IsOpen {t | outRadius θ ρ H t < c}
    rcases le_or_gt c ρ with hc | hc
    · rw [show {t | outRadius θ ρ H t < c} = ∅ from eq_empty_of_forall_notMem fun t ht => absurd (hc.trans (hb t).1) (not_le.2 ht)]
      exact isOpen_empty
    rcases lt_trichotomy c 1 with hc1 | rfl | hc1
    · exact h2 c hc hc1
    · have : {t | outRadius θ ρ H t < 1} = ⋃ d : Ioo ρ 1, {t | outRadius θ ρ H t < d} := by
        ext t
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          obtain ⟨d, hd1, hd2⟩ := exists_between (max_lt h hρ1)
          exact ⟨⟨d, (le_max_right _ _).trans_lt hd1, hd2⟩, (le_max_left _ _).trans_lt hd1⟩
        · rintro ⟨d, hd⟩
          exact hd.trans d.2.2
      rw [this]
      exact isOpen_iUnion fun d => h2 d d.2.1 d.2.2
    · rw [show {t | outRadius θ ρ H t < c} = univ from eq_univ_of_forall fun t => (hb t).2.trans_lt hc1]
      exact isOpen_univ

include T N hρ1 in
/-- The sublevel sets above `ρ` are connected. -/
lemma isPreconnected_outRadius_lt {c : ℝ} (hc : ρ < c) (hc1 : c < 1) : IsPreconnected {t | outRadius θ ρ H t < c} := by
  set R : Set ℂ := {s | ρ < ‖s‖ ∧ ‖s‖ < c} with hR
  have hRs : R ⊆ ring ρ := fun s hs => ⟨hs.1, hs.2.trans hc1⟩
  have hθ : ContinuousOn θ (ring ρ) := by
    refine ContinuousOn.congr (f := fun s => s * exp (Λ s)) ?_ fun s hs => (T.log s hs).symm
    exact continuousOn_id.mul (T.logHolo.continuousOn.cexp)
  have hX : {t | outRadius θ ρ H t < c} = H ∪ θ '' R := by
    ext t
    constructor
    · intro h
      rcases outRadius_cases T N t with ⟨h1, -⟩ | ⟨s, hs, hst, h2⟩ | ⟨-, -, h2⟩
      · exact .inl h1
      · exact .inr ⟨s, ⟨hs.1, h2 ▸ h⟩, hst⟩
      · rw [mem_ofPred_eq, h2] at h; linarith
    · rintro (h | ⟨s, hs, rfl⟩)
      · rw [mem_ofPred_eq, outRadius_of_mem h]; exact hc
      · rw [mem_ofPred_eq, outRadius_image T N (hRs hs)]; exact hs.2
  have hRp : IsPreconnected (θ '' R) := by
    refine IsPreconnected.image ?_ _ (hθ.mono hRs)
    have h1 : R = (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioo ρ c ×ˢ univ) := by
      ext s
      constructor
      · intro hs
        exact ⟨(‖s‖, arg s), ⟨⟨hs.1, hs.2⟩, mem_univ _⟩, norm_mul_exp_arg_mul_I s⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, -⟩, rfl⟩
        have : ‖(x : ℂ) * exp (y * I)‖ = x := by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (T.nonneg.trans_lt hx.1)]
        exact ⟨by rw [this]; exact hx.1, by rw [this]; exact hx.2⟩
    rw [h1]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have hXo : IsOpen {t | outRadius θ ρ H t < c} := isOpen_lt (continuous_outRadius T hρ1 N) continuous_const
  rw [hX] at hXo ⊢
  -- some point of `H` is a limit of the image of the ring; otherwise `H` is open and closed
  by_cases hlim : ∃ p ∈ H, p ∈ closure (θ '' R)
  · obtain ⟨p, hp, hpc⟩ := hlim
    have h1 : IsPreconnected (insert p (θ '' R)) := hRp.subset_closure (subset_insert _ _) (insert_subset hpc subset_closure)
    have h2 := IsPreconnected.union p hp (mem_insert p (θ '' R)) N.conn h1
    rwa [union_insert, insert_eq_of_mem (show p ∈ H ∪ θ '' R from .inl hp)] at h2
  · push Not at hlim
    have hHo : IsOpen H := by
      have : H = (H ∪ θ '' R) \ closure (θ '' R) := by
        ext p
        exact ⟨fun h => ⟨.inl h, hlim p h⟩, fun h => h.1.resolve_right fun h' => h.2 (subset_closure h')⟩
      rw [this]
      exact hXo.sdiff isClosed_closure
    have hne : H.Nonempty := ⟨0, N.ball (mem_closedBall_self N.pos.le)⟩
    have huniv := (isClopen_iff.1 ⟨N.closed, hHo⟩).resolve_left hne.ne_empty
    have := N.sub 1 (huniv ▸ mem_univ _)
    simp at this

end Radius

/-- **The lift for a disc.** `h` is the height of the strip, so the inner radius of the ring is `ρ = exp (-2π h / D)`. -/
theorem exists_lift_of_ring {ρ r : ℝ} {θ Λ : ℂ → ℂ} {H : Set ℂ} (T : RingMap ρ θ Λ) (N : Inner ρ θ r H) {D : ℕ} (hD : 0 < D) {κ h a b a₁ b₁ a₂ b₂ : ℝ} (hκ : 0 < κ) (hκh : κ < h) (hab : b ≤ a + 1)
    (hρ : ρ = Real.exp (-(2 * π * (h / D))))
    (land₁ : ∀ τ ∈ Ioo a₁ b₁, ∃ t ∈ Ioo a b, Tendsto (line Λ D) (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)))
    (land₂ : ∀ τ ∈ Ioo a₂ b₂, ∃ t ∈ Ioo a b, Tendsto (line Λ D) (𝓝[strip h] (τ : ℂ)) (𝓝 (t : ℂ)))
    (hull : 1 ≤ max b₁ b₂ - min a₁ a₂) : Nonempty (Lift κ h (7 * (D * h)) a b a₁ b₁ a₂ b₂) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hpi := Real.two_pi_pos
  have hh : 0 < h := hκ.trans hκh
  have hρ0 : 0 < ρ := hρ ▸ Real.exp_pos _
  have hρ1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hq : 0 < D / (2 * π) := div_pos hD' hpi
  set m := outRadius θ ρ H with hm
  have hb := le_outRadius T hρ1 N
  -- the height `κ` is the radius `c`
  set c : ℝ := Real.exp (-(2 * π * (κ / D))) with hc
  have hcρ : ρ < c := by
    rw [hρ, hc, Real.exp_lt_exp, neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hκh hD') hpi
  have hc1 : c < 1 := by rw [hc, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hiff : ∀ t, κ < -(D / (2 * π)) * Real.log (m t) ↔ m t < c := fun t => by
    have hmt : 0 < m t := hρ0.trans_le (hb t).1
    rw [hc, ← Real.log_lt_iff_lt_exp hmt]
    have h3 : 2 * π * (κ / D) = κ / (D / (2 * π)) := by field_simp
    rw [h3, lt_neg, div_lt_iff₀ hq]
    constructor <;> intro h <;> linarith
  have hset : {z | z ∈ upper ∧ κ < -(D / (2 * π)) * Real.log (m (exp (2 * π * I * z)))} = {z : ℂ | exp (2 * π * I * z) ∈ {t | m t < c}} := by
    ext z
    constructor
    · exact fun hz => (hiff _).1 hz.2
    · intro hz
      refine ⟨?_, (hiff _).2 hz⟩
      have h1 : ‖exp (2 * π * I * z)‖ < 1 := by
        rcases outRadius_cases T N (exp (2 * π * I * z)) with ⟨h1, -⟩ | ⟨s, hs, hst, -⟩ | ⟨-, -, h2⟩
        · exact N.sub _ h1
        · rw [← hst]; exact T.lt s hs
        · rw [mem_ofPred_eq, mem_ofPred_eq, hm, h2] at hz; linarith
      rw [norm_exp_two_pi, Real.exp_lt_one_iff, neg_lt_zero] at h1
      exact (pos_iff_pos_of_mul_pos h1).1 hpi
  have hrX : closedBall (0 : ℂ) r ⊆ {t | m t < c} := fun t ht => by rw [mem_ofPred_eq, hm, outRadius_of_mem (N.ball ht)]; exact hcρ
  refine exists_lift_of_radius T hD hκh hab hρ.le (continuous_outRadius T hρ1 N).continuousOn (fun t _ => hρ0.trans_le (hb t).1) (fun s hs => outRadius_image T N hs) (fun t _ h1 h2 => ?_) (fun t ht => ?_) ?_ ?_ land₁ land₂ hull
  · rw [← hρ] at h1
    rcases outRadius_cases T N t with ⟨-, h⟩ | ⟨s, hs, hst, -⟩ | ⟨-, -, h⟩
    · exact absurd h1 (by rw [h]; exact lt_irrefl _)
    · exact ⟨s, hs, hst⟩
    · exact absurd h2 (by rw [h]; exact lt_irrefl _)
  · refine outRadius_of_notMem (fun h => (N.sub t h).ne ht) ?_
    rintro ⟨s, hs, rfl⟩
    exact (T.lt s hs).ne ht
  · rw [hset]
    exact isPreconnected_exp_preimage (isOpen_lt (continuous_outRadius T hρ1 N) continuous_const) (isPreconnected_outRadius_lt T hρ1 N hcρ hc1) N.pos hrX
  · set y : ℝ := max (κ + 1) (-(Real.log r / (2 * π))) with hy
    have hyκ : κ < y := (lt_add_one κ).trans_le (le_max_left _ _)
    have him : ((y : ℂ) * I).im = y := by simp
    refine ⟨(y : ℂ) * I, by rw [upper, mem_ofPred_eq, him]; exact hκ.trans hyκ, (hiff _).2 (hrX (mem_closedBall_zero_iff.2 ?_)), by rw [him]; exact hyκ⟩
    rw [norm_exp_two_pi, ← Real.le_log_iff_exp_le N.pos, him]
    have h1 : -(Real.log r / (2 * π)) * (2 * π) ≤ y * (2 * π) := mul_le_mul_of_nonneg_right (le_max_right _ _) hpi.le
    have h2 : -(Real.log r / (2 * π)) * (2 * π) = -Real.log r := by field_simp
    linarith

/-- **The Wave Lemma for a disc.** The arcs above each side have width at most `56 D / h + 3 h`, where `1 / h` is the width of `V ∖ T`: a wide wave above a side makes this width large. -/
theorem width_above_le_of_disc {ι : Type*} [Finite ι] {ρ r : ℝ} {θ Λ : ℂ → ℂ} {H : Set ℂ} (T : RingMap ρ θ Λ) (N : Inner ρ θ r H) {D : ℕ} (hD : 0 < D) {h : ℝ} (hh : 0 < h) (hρ : ρ = Real.exp (-(2 * π * (h / D))))
    {a b s t : ι → ℝ} {α β : ι → ι} (hab : ∀ i, a i < b i) (hab' : ∀ i, b i ≤ a i + 1)
    (land₁ : ∀ i, ∀ τ ∈ Ioo (a (α i) + s i) (b (α i) + s i), ∃ x ∈ Ioo (a i) (b i), Tendsto (line Λ D) (𝓝[strip h] (τ : ℂ)) (𝓝 (x : ℂ)))
    (land₂ : ∀ i, ∀ τ ∈ Ioo (a (β i) + t i) (b (β i) + t i), ∃ x ∈ Ioo (a i) (b i), Tendsto (line Λ D) (𝓝[strip h] (τ : ℂ)) (𝓝 (x : ℂ)))
    (hull : ∀ i, 1 ≤ max (b (α i) + s i) (b (β i) + t i) - min (a (α i) + s i) (a (β i) + t i)) (i : ι) :
    width (above (h / 2) (a i) (b i)) ≤ ENNReal.ofReal (56 * D / h + 3 * h) := by
  have hw := wave_lemma (κ := h / 2) (h := h) (A := 7 * (D * h)) (by positivity) hab (fun i => exists_lift_of_ring T N hD (by positivity) (by linarith) (hab' i) hρ (land₁ i) (land₂ i) (hull i)) i
  refine hw.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  field_simp
  ring

end

end MLC.Waves

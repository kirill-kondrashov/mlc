import MlcUnconditional.Separators
import Mlc.Research.YoccozCut
import Mlc.Research.YoccozTools
import MlcUnconditional.ReturnCount

/-!
# The energy bound for a family of parameter domains

`GraphFamily.energy_bound` is for the parameter pieces of one centre. Here is the same estimate for any family of parameter domains `V i` with times `τ i`, with one constant.

* `ParaFamily 𝒯 V τ D`: `𝒯` is open in `ℂ²`; `V i` is open, and closed where the graph of `F_i(x) = f_x^{τ i}(x)` is in `𝒯`; `Φ_M(x)^(2^{τ i}) = w` has at most `D` solutions in `V i ∖ M`; every
  component of the fibre of `𝒯` over a parameter of `M` has a point off the filled Julia set.
* **`ParaFamily.energy_bound`**, `ParaFamily.energy_bound_compact`: `∫ |F_i'|² ≤ C` near a compact subset of `𝒯` over `M`, with `C` independent of `i`.
* **`ParaFamily.exists_separator`**: so there are functions `u_i`, `1` where the graph of `F_i` is in the compact set, `0` off `V i`, with energy `≤ C`.
* `paraFamily_of_pieces`: the parameter pieces of many centres are such a family, if the numbers of critical returns are bounded.
* `Domains S`: near a nest that does not shrink the copies of `S` have such domains. **`shrinks_of_domains`**: then nests with fast levels from `S` shrink.

So what is left for the fast primitive levels has no estimate in it: `Domains` is a statement on the position of the critical orbit in finitely many moving regions, and on the number of angles.
The proofs follow `Mlc/Research/YoccozEnergy.lean`.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

open Quadratic

noncomputable section

variable {ι : Type*} {𝒯 : Set (ℂ × ℂ)} {V : ι → Set ℂ} {τ : ι → ℕ} {D : ℕ}

/-- **A family of parameter domains** `V i` with the maps `F_i(x) = f_x^{τ i}(x)` to the moving region `𝒯`. -/
structure ParaFamily (𝒯 : Set (ℂ × ℂ)) (V : ι → Set ℂ) (τ : ι → ℕ) (D : ℕ) : Prop where
  open_region : IsOpen 𝒯
  open_domain : ∀ i, IsOpen (V i)
  closed : ∀ i, ∀ x ∈ closure (V i), (x, critF (τ i) x) ∈ 𝒯 → x ∈ V i
  one_le : 1 ≤ D
  count : ∀ i w, {x ∈ V i | x ∉ MandelbrotSet ∧ PhiMExt x ^ 2 ^ τ i = w}.encard ≤ D
  exterior : ∀ c z, c ∈ MandelbrotSet → (c, z) ∈ 𝒯 → ∃ z₁ ∈ connectedComponentIn {z | (c, z) ∈ 𝒯} z, 0 < green_function c z₁

namespace ParaFamily

variable (F : ParaFamily 𝒯 V τ D)
include F

lemma isOpen_region (i : ι) (x z : ℂ) (ε R : ℝ) : IsOpen (V i ∩ (ball x ε ∩ critF (τ i) ⁻¹' ball z R)) :=
  (F.open_domain i).inter (isOpen_ball.inter (isOpen_ball.preimage (differentiable_critF _).continuous))

/-- The energy near a point off the filled Julia set. -/
theorem energy_bound_exterior {c₁ z₁ : ℂ} (hc₁ : c₁ ∈ MandelbrotSet) (hz₁ : 0 < green_function c₁ z₁) :
    ∃ ε > 0, ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∫⁻ x in V i ∩ (ball c₁ ε ∩ critF (τ i) ⁻¹' ball z₁ R), ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C := by
  obtain ⟨ε, hε, R, hR, L, hL, T, HB⟩ := exists_deriv_bound hc₁ hz₁
  refine ⟨ε, hε, R, hR, ENNReal.ofReal (2 * L ^ 2) * (volume (ball c₁ ε) + D * volume (closedBall (0 : ℂ) T)), ?_, fun i => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_closedBall_lt_top.ne⟩)
  set U := V i ∩ (ball c₁ ε ∩ critF (τ i) ⁻¹' ball z₁ R) with hU
  have hUo : IsOpen U := F.isOpen_region _ _ _ _ _
  set Hk : ℂ → ℂ := fun x => PhiMExt x ^ 2 ^ τ i with hHk
  have hHd : DifferentiableOn ℂ Hk U := fun x hx => ((phiMExt_differentiableAt (HB (τ i) x hx.2.1 hx.2.2).1).pow _).differentiableWithinAt
  have hsub : ∀ w, {x | x ∈ U ∧ Hk x = w} ⊆ {x ∈ V i | x ∉ MandelbrotSet ∧ PhiMExt x ^ 2 ^ τ i = w} := fun w x hx => ⟨hx.1.1, (HB (τ i) x hx.1.2.1 hx.1.2.2).1, hx.2⟩
  have harea := lintegral_deriv_sq_le hUo hHd (d := D) (fun w => (encard_le_encard (hsub w)).trans (F.count i w)) (T := closedBall 0 T) measurableSet_closedBall
    (fun x hx => by rw [mem_closedBall, dist_zero_right]; exact (HB (τ i) x hx.2.1 hx.2.2).2.1)
  have hUb : U ⊆ ball c₁ ε := fun x hx => hx.2.1
  calc ∫⁻ x in U, ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ ∫⁻ x in U, ENNReal.ofReal (2 * L ^ 2) * (1 + ENNReal.ofReal (‖deriv Hk x‖ ^ 2)) := by
        refine setLIntegral_mono' hUo.measurableSet fun x hx => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : ‖deriv (critF (τ i)) x‖ ^ 2 ≤ (L * (1 + ‖deriv Hk x‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (HB (τ i) x hx.2.1 hx.2.2).2.2 2
        nlinarith [sq_nonneg (1 - ‖deriv Hk x‖), mul_nonneg (sq_nonneg L) (sq_nonneg (1 - ‖deriv Hk x‖))]
    _ = ENNReal.ofReal (2 * L ^ 2) * (volume U + ∫⁻ x in U, ENNReal.ofReal (‖deriv Hk x‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, setLIntegral_one]
    _ ≤ _ := by gcongr

/-- Condition (P) for a closed box in `𝒯`. -/
theorem boxProper {i : ι} {c₁ z : ℂ} {ε R : ℝ} (hbox : ∀ x ∈ closedBall c₁ ε, ∀ w ∈ closedBall z R, (x, w) ∈ 𝒯) : BoxProper (V i) (critF (τ i)) c₁ z ε R := by
  intro x hx hcl
  have h1 : critF (τ i) x ∈ closedBall z R := by
    have := closure_mono (inter_subset_right (s := V i)) hcl
    rwa [(isClosed_closedBall.preimage (differentiable_critF _).continuous).closure_eq] at this
  exact F.closed i x (closure_mono inter_subset_left hcl) (hbox x hx _ h1)

/-- **The energy near any point of `𝒯` over `M`**, with one constant for the family. -/
theorem energy_bound {c₁ z₀ : ℂ} (hc₁ : c₁ ∈ MandelbrotSet) (hz₀ : (c₁, z₀) ∈ 𝒯) :
    ∃ ε > 0, ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∫⁻ x in V i ∩ (ball c₁ ε ∩ critF (τ i) ⁻¹' ball z₀ R), ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C := by
  set G : Set ℂ := {z | ∃ ε > 0, ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∫⁻ x in V i ∩ (ball c₁ ε ∩ critF (τ i) ⁻¹' ball z R), ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C} with hG
  have hGo : IsOpen G := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, R, hR, C, hC, hb⟩
    refine ⟨R / 2, half_pos hR, fun z' hz' => ⟨ε, hε, R / 2, half_pos hR, C, hC, fun i => le_trans (lintegral_mono_set ?_) (hb i)⟩⟩
    rintro x ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [mem_preimage, mem_ball] at h3 ⊢
    rw [mem_ball] at hz'
    linarith [dist_triangle (critF (τ i) x) z' z]
  obtain ⟨z₁, hz₁P, hz₁G⟩ := F.exterior c₁ z₀ hc₁ hz₀
  have hz₀' : z₀ ∈ {z | (c₁, z) ∈ 𝒯} := hz₀
  have hsub : connectedComponentIn {z | (c₁, z) ∈ 𝒯} z₀ ⊆ G := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hGo ⟨z₁, hz₁P, F.energy_bound_exterior hc₁ hz₁G⟩ ?_
    rintro z ⟨hzcl, hzP⟩
    have hzD : (c₁, z) ∈ 𝒯 := (connectedComponentIn_subset {z | (c₁, z) ∈ 𝒯} z₀) hzP
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 F.open_region _ hzD
    obtain ⟨z', ⟨ε, hε, R, hR, C, hC, hb⟩, hz'⟩ := Metric.mem_closure_iff.1 hzcl (δ / 8) (by linarith)
    set ε₁ := min (δ / 2) (ε / 2) with hε₁
    have hε₁0 : 0 < ε₁ := lt_min (by linarith) (by linarith)
    have hbox : ∀ x ∈ closedBall c₁ ε₁, ∀ w ∈ closedBall z' (δ / 2), (x, w) ∈ 𝒯 := by
      intro x hx w hw
      refine hball ?_
      have hx' : dist x c₁ < δ := (mem_closedBall.1 hx).trans_lt ((min_le_left _ _).trans_lt (by linarith))
      rw [mem_ball, Prod.dist_eq]
      refine max_lt hx' ?_
      have h1 := mem_closedBall.1 hw
      have h2 := dist_triangle w z' z
      rw [dist_comm z' z] at h2
      show dist w z < δ
      linarith
    obtain ⟨C', hC', HE⟩ := energy_box c₁ z' (ε := ε₁) (ε' := ε₁ / 2) (R := δ / 2) (R' := δ / 4) (δ := R) (by linarith) (by linarith) (by linarith) (by linarith) hR
    refine ⟨ε₁ / 2, by linarith, δ / 8, by linarith, ENNReal.ofReal C' * (1 + C), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩), fun i => ?_⟩
    have h1 := HE (V i) (critF (τ i)) (F.open_domain i) (differentiable_critF _).differentiableOn (F.boxProper hbox)
    calc _ ≤ ∫⁻ x in V i ∩ (ball c₁ (ε₁ / 2) ∩ critF (τ i) ⁻¹' ball z' (δ / 4)), ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) := by
          refine lintegral_mono_set ?_
          rintro x ⟨q1, q2, q3⟩
          refine ⟨q1, q2, ?_⟩
          rw [mem_preimage, mem_ball] at q3 ⊢
          linarith [dist_triangle (critF (τ i) x) z z']
      _ ≤ _ := h1
      _ ≤ _ := by
          gcongr
          refine le_trans (lintegral_mono_set ?_) (hb i)
          rintro x ⟨q1, q2, q3⟩
          exact ⟨q1, ball_subset_ball ((min_le_right _ _).trans (by linarith)) q2, q3⟩
  exact hsub (mem_connectedComponentIn hz₀')

/-- The energy over a neighbourhood of a compact subset of `𝒯` over `M`. -/
theorem energy_bound_compact {A : Set (ℂ × ℂ)} (hA : IsCompact A) (hAD : ∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q ∈ 𝒯) :
    ∃ O : Set (ℂ × ℂ), IsOpen O ∧ A ⊆ O ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∫⁻ x in {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O}, ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C := by
  refine hA.induction_on (p := fun A => ∃ O : Set (ℂ × ℂ), IsOpen O ∧ A ⊆ O ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ i, ∫⁻ x in {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O}, ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C) ⟨∅, isOpen_empty, subset_rfl, 0, ENNReal.zero_ne_top, fun i => by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨O, hO, htO, hC⟩
    exact ⟨O, hO, hst.trans htO, hC⟩
  · rintro s t ⟨O, hO, hsO, C, hC, h1⟩ ⟨O', hO', htO, C', hC', h2⟩
    refine ⟨O ∪ O', hO.union hO', union_subset_union hsO htO, C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun i => ?_⟩
    have e : {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O ∪ O'} = {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O} ∪ {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O'} := by
      ext x; simp only [mem_ofPred_eq, mem_union]; tauto
    rw [e]
    exact (lintegral_union_le _ _ _).trans (add_le_add (h1 i) (h2 i))
  · rintro ⟨c₁, z₀⟩ hq
    obtain ⟨q1, q3⟩ := hAD _ hq
    obtain ⟨ε, hε, R, hR, C, hC, hb⟩ := F.energy_bound q1 q3
    exact ⟨ball c₁ ε ×ˢ ball z₀ R, mem_nhdsWithin_of_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hε, mem_ball_self hR⟩), _, isOpen_ball.prod isOpen_ball, subset_rfl, C, hC, hb⟩

/-- **Separating functions with one bound for the energy.** -/
theorem exists_separator {A : Set (ℂ × ℂ)} (hA : IsCompact A) (hAD : ∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q ∈ 𝒯) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ x ∈ V i, (x, critF (τ i) x) ∈ A → u x = 1) ∧ (∀ x ∉ V i, u x = 0) ∧ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤ C := by
  obtain ⟨O, hO, hAO, C, hC, hb⟩ := F.energy_bound_compact hA hAD
  obtain ⟨K₂, hK₂, hK₁₂, hK₂O⟩ := exists_compact_between hA (hO.inter F.open_region) (subset_inter hAO fun q hq => (hAD q hq).2)
  obtain ⟨φ, hφ, hφr, hφs, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hA.isClosed hK₁₂
  have hφt : tsupport φ ⊆ K₂ := closure_minimal (by rw [hφs]; exact interior_subset) hK₂.isClosed
  have hφc : HasCompactSupport φ := hK₂.of_isClosed_subset (isClosed_tsupport φ) hφt
  obtain ⟨K, hK⟩ := (hφc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  -- the parameters of the support are in a ball `T`; the function is cut to it
  obtain ⟨r, hr⟩ := (hK₂.image continuous_fst).isBounded.subset_ball 0
  have hbd : ∀ i, ∀ x ∈ closure (V i ∩ ball 0 r), (x, critF (τ i) x) ∈ tsupport φ → x ∈ V i ∩ ball 0 r := fun i x hx h =>
    ⟨F.closed i x (closure_mono inter_subset_left hx) (hK₂O (hφt h)).2, hr ⟨_, hφt h, rfl⟩⟩
  have hD : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine ⟨ENNReal.ofReal (2 * K ^ 2) * (volume (ball (0 : ℂ) r) + C) * (1 : ℕ), ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, hC⟩)) (ENNReal.natCast_ne_top _),
    fun i => ⟨cutV φ (V i ∩ ball 0 r) (τ i), contDiff_cutV ((F.open_domain i).inter isOpen_ball) hφ (hbd i), fun x hx hxA => ?_, fun x hx => cutV_of_not_mem fun h => hx h.1, ?_⟩⟩
  · have hxr : x ∈ V i ∩ ball 0 r := ⟨hx, hr ⟨_, interior_subset (hK₁₂ hxA), rfl⟩⟩
    rw [cutV_of_mem hxr]
    exact (hφ1 _).1 hxA
  · refine lintegral_cutV_le ((F.open_domain i).inter isOpen_ball) hφ hK (hbd i) hO (fun q hq => (hK₂O (hφt hq)).1) inter_subset_right le_rfl ?_
    rw [Nat.cast_one, mul_one]
    have hsub : {x | x ∈ V i ∩ ball 0 r ∧ (x, critF (τ i) x) ∈ O} ⊆ {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O} := fun x hx => ⟨hx.1.1, hx.2⟩
    exact (lintegral_mono_set hsub).trans (hb i)

end ParaFamily

/-- **The parameter pieces of many centres are such a family**, if the numbers of critical returns (`critCount`) have one bound. With `critCount_le` of `ReturnCount.lean` this is a condition on the first time
after which the critical orbit of the centre leaves a periodic nest. -/
theorem paraFamily_of_pieces {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (F : GraphFamily W Γ Θ) (hW : RayClosed W) {ρ : ℝ} (hρ : 0 < ρ) {N B : ℕ} {x : ι → ℂ} (hxM : ∀ i, x i ∈ MandelbrotSet)
    (hxW : ∀ i, x i ∈ W) (hx : ∀ i n, (x i, x i) ∈ famDom Γ ρ n) (hB : ∀ i, critCount (F.base (hxW i) hρ) N (τ i) (x i) ≤ B) :
    ParaFamily {q | q.1 ∈ W ∧ q ∈ famDom Γ ρ N} (fun i => famParaPiece Γ ρ W (N + τ i) (x i)) τ (2 ^ B) where
  open_region := isOpen_iff_mem_nhds.2 fun q hq =>
    ((continuous_fst.tendsto q).eventually (F.isOpen.mem_nhds hq.1)).and (F.mem_famDom_eventually hq.1 (z₀ := q.2) hq.2)
  open_domain i := F.isOpen_famParaPiece _
  closed i y hy h := F.mem_famParaPiece_of_closure hy ⟨h.1, critF_mem_famDom.1 h.2⟩
  one_le := Nat.one_le_two_pow
  count i w := (F.encard_famParaPiece_le_critCount hW hρ (hxM i) (hxW i) (hx i) N (τ i) w).trans (by exact_mod_cast Nat.pow_le_pow_right two_pos (hB i))
  exterior := by
    rintro c z hc ⟨hcW, hz⟩
    set P := F.base hcW hρ with hP
    have hzD : z ∈ P.domain N := hz
    have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
    obtain ⟨φ, s, hs, -, -, hmem⟩ := F.point c hcW ρ hρ (by rw [hG0]; exact hρ) ((fc c)^[N] z) hzD
    have hmem : dynRay c φ s ∈ P.piece 0 ((fc c)^[N] z) := hmem
    rw [← P.image_piece_iterate hzD] at hmem
    obtain ⟨y, hy, e⟩ := hmem
    have e2 : {z | (c, z) ∈ {q : ℂ × ℂ | q.1 ∈ W ∧ q ∈ famDom Γ ρ N}} = P.domain N := by ext u; exact ⟨fun h => h.2, fun h => ⟨hcW, h⟩⟩
    refine ⟨y, by rw [e2]; exact hy, ?_⟩
    have h1 := PuzzleBase.green_iterate (c := c) N y
    rw [e, green_dynRay hs] at h1
    have h2 := Real.log_pos ((one_le_eG c).trans_lt hs)
    rw [h1] at h2
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h2

/-- **The domains that are needed at a point `c` of the intersection of the nest `l`.** All but finitely many copies `i` of the family that come near `c` have parameter domains `V i`
and times `τ i`, which form one `ParaFamily` for a moving region `𝒯`; over the copy, near `c`, the graph of `F_i` is in one compact subset `A` of `𝒯`; and the intersection of the nest does not meet `V i` near `c`. -/
def DomainsAt (S : Set T.P) (l : ℕ → T.P) (c : M) : Prop :=
  ∃ s > 0, ∃ W ∈ 𝓝 c, ∃ J : Set T.P, J.Finite ∧ ∃ (𝒯 : Set (ℂ × ℂ)) (V : {i // i ∈ S ∧ i ∉ J ∧ (T.copy [i] ∩ W).Nonempty} → Set ℂ) (τ : {i // i ∈ S ∧ i ∉ J ∧ (T.copy [i] ∩ W).Nonempty} → ℕ) (D : ℕ)
    (A : Set (ℂ × ℂ)), ParaFamily 𝒯 V τ D ∧ IsCompact A ∧ (∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q ∈ 𝒯) ∧
    (∀ i, ∀ x ∈ T.copy [i.1], dist x c < s → (x : ℂ) ∈ V i ∧ ((x : ℂ), critF (τ i) x) ∈ A) ∧ ∀ i, ∀ x ∈ ⋂ n, T.copy (T.pre l n), dist x c < s → (x : ℂ) ∉ V i

/-- The domains exist at all nests that do not shrink. -/
def Domains (S : Set T.P) : Prop := ∀ l : ℕ → T.P, ¬ Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) → ∀ c ∈ ⋂ n, T.copy (T.pre l n), DomainsAt S l c

/-- The domains give separating functions. -/
theorem separated_of_domains {S : Set T.P} (h : Domains S) : Separated S := fun l hl c hc => by
  obtain ⟨s, hs, W, hW, J, hJ, 𝒯, V, τ, D, A, F, hA, hAD, h1, h2⟩ := h l hl c hc
  obtain ⟨C, hC, hu⟩ := F.exists_separator hA hAD
  refine ⟨s, hs, C, hC, W, hW, J, hJ, fun i hi hiJ hiW => ?_⟩
  obtain ⟨u, u1, u2, u3, u4⟩ := hu ⟨i, hi, hiJ, hiW⟩
  exact ⟨u, u1, fun x hx hxs => u2 x (h1 _ x hx hxs).1 (h1 _ x hx hxs).2, fun x hx hxs => u3 x (h2 _ x hx hxs), u4⟩

/-- **Nests with fast levels from a family with such domains shrink.** -/
theorem shrinks_of_domains {S : Set T.P} (hS : Domains S) : ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m, l m ∈ S ∧ Q (T.pre l m) k ≤ T.period (l m)) →
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := shrinks_of_separated (separated_of_domains hS)

end

end MLC.Necklace

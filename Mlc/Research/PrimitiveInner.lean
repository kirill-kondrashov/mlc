import Mlc.Research.PrimitivePoints
import Mlc.Research.InnerCycle

/-!
# The inner part of `M` at a primitive root of any period

Let `c₀` be the root of a primitive component of period `n`, with the parameter rays `θ`, `θ'` and their wake `W` (`PrimRoot`). **`M ∩ cl W` has
arbitrarily small connected neighbourhoods at `c₀`** (`PrimRoot.inner_nhd`), if the dynamical rays `θ`, `θ'` land together for `c ∈ M ∩ W` near `c₀`. This
is `airplane_inner_nhd` for any period.

Proof. For `c ∈ M ∩ W` near `c₀` the map `f_c^n` has two fixed points near `z₀`; one is on the cycle of the common landing point `w`, the other one is
`y(c)` (`OtherFix`). Let `μ(c)` be the multiplier of `y(c)` (`otherMul`). Let `τ = μ` where `|μ| ≤ 1`, `τ` the root of unity of the rays at `y` elsewhere,
and `τ = 1` off `W` (`otherMap`). Then `τ` is continuous, `τ = 1` on `M ∩ cl W` only at `c₀`, and `{|τ - 1| < δ}` is connected
(`isPreconnected_of_localOpen`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c₀ z₀ w y : ℂ} {n : ℕ} {θ θ' R r : ℝ} {m : ℤ}

/-! ## The maps `μ` and `τ` -/

open Classical in
/-- The multiplier of the other point, and `1` off the wake. -/
def otherMul (c₀ z₀ : ℂ) (n : ℕ) (θ θ' R : ℝ) (c : ℂ) : ℂ :=
  if h : ∃ y, OtherFix c₀ z₀ n θ θ' R c y then deriv ((fc c)^[n]) h.choose else 1

open Classical in
/-- `τ`: the multiplier of the other point if its modulus is at most `1`, otherwise the root of unity of its rays; and `1` off the wake. -/
def otherMap (c₀ z₀ : ℂ) (n : ℕ) (θ θ' R : ℝ) (c : MandelbrotSet) : ℂ :=
  if h : ∃ y, OtherFix c₀ z₀ n θ θ' R c y then cycleMap (fun _ => h.choose) n c else 1

lemma otherMul_of_not_mem {c : ℂ} (h : c ∉ wake θ θ' c₀) : otherMul c₀ z₀ n θ θ' R c = 1 := dite_eq_right fun ⟨_, hy⟩ => h hy.1

lemma otherMap_of_not_mem {c : MandelbrotSet} (h : (c : ℂ) ∉ wake θ θ' c₀) : otherMap c₀ z₀ n θ θ' R c = 1 :=
  dite_eq_right fun ⟨_, hy⟩ => h hy.1

namespace PrimLocal

variable (L : PrimLocal c₀ z₀ n θ θ' R r) (hn : 1 ≤ n) {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r)
include L hn hc

lemma mul_eq (W : WakePt c₀ n θ θ' c w) (hy : OtherFix c₀ z₀ n θ θ' R c y) : otherMul c₀ z₀ n θ θ' R c = deriv ((fc c)^[n]) y := by
  have hex : ∃ y, OtherFix c₀ z₀ n θ θ' R c y := ⟨y, hy⟩
  have hne : (c : ℂ) ≠ c₀ := fun e => PrimRoot.not_mem_wake (e ▸ W.wake)
  rw [otherMul, dite_eq_left hex, L.other_unique hn hc W hne hex.choose_spec hy]

lemma map_eq (W : WakePt c₀ n θ θ' c w) {ζ : ℂ → ℂ} (hy : OtherFix c₀ z₀ n θ θ' R c (ζ c)) : otherMap c₀ z₀ n θ θ' R c = cycleMap ζ n c := by
  have hex : ∃ y, OtherFix c₀ z₀ n θ θ' R c y := ⟨_, hy⟩
  have hne : (c : ℂ) ≠ c₀ := fun e => PrimRoot.not_mem_wake (e ▸ W.wake)
  rw [otherMap, dite_eq_left hex, L.other_unique hn hc W hne hex.choose_spec hy]; rfl

lemma map_of_le (W : WakePt c₀ n θ θ' c w) (h : ‖otherMul c₀ z₀ n θ θ' R c‖ ≤ 1) : otherMap c₀ z₀ n θ θ' R c = otherMul c₀ z₀ n θ θ' R c := by
  obtain ⟨y, hy⟩ := L.exists_other hn hc W fun e => PrimRoot.not_mem_wake (e ▸ W.wake)
  rw [L.mul_eq hn hc W hy] at h ⊢
  rw [L.map_eq hn hc W (ζ := fun _ => y) hy, cycleMap_of_le (ζ := fun _ => y) (n := n) h]

/-- **`τ ≠ 1` on `M ∩ W`.** -/
lemma map_ne_one (W : WakePt c₀ n θ θ' c w) : otherMap c₀ z₀ n θ θ' R c ≠ 1 := by
  have hne : (c : ℂ) ≠ c₀ := fun e => PrimRoot.not_mem_wake (e ▸ W.wake)
  obtain ⟨y, hy⟩ := L.exists_other hn hc W hne
  rw [L.map_eq hn hc W (ζ := fun _ => y) hy]
  intro e
  by_cases h : ‖deriv ((fc c)^[n]) y‖ ≤ 1
  · rw [cycleMap_of_le (ζ := fun _ => y) (n := n) h] at e; exact L.mult_ne c hc hne y hy.2.2.1 e
  · have := cycleRoot_cycleMap (ζ := fun _ => y) (n := n) (not_le.1 h) hy.2.2.1 (L.period hn hc hy.2.1 hy.2.2.1)
    rw [e] at this; exact L.root c hc w W y hy (not_le.1 h) this

omit hn in
lemma eventually_wakePt (hO : IsOpen (wake θ θ' c₀)) (hcW : (c : ℂ) ∈ wake θ θ' c₀) :
    ∀ᶠ c' : MandelbrotSet in 𝓝 c, (c' : ℂ) ∈ ball c₀ r ∧ ∃ w, WakePt c₀ n θ θ' c' w := by
  filter_upwards [(continuous_subtype_val.tendsto c).eventually ((isOpen_ball.eventually_mem hc).and (hO.eventually_mem hcW))] with c' h
  exact ⟨h.1, L.point c' h.1 c'.2 h.2⟩

variable (hO : IsOpen (wake θ θ' c₀)) (hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j) (hcW : (c : ℂ) ∈ wake θ θ' c₀)
include hO hθ hcW

lemma continuousAt : ContinuousAt (otherMap c₀ z₀ n θ θ' R) c ∧ ContinuousAt (fun c : MandelbrotSet => otherMul c₀ z₀ n θ θ' R c) c ∧
    (1 < ‖otherMul c₀ z₀ n θ θ' R c‖ → ∀ᶠ c' in 𝓝 c, otherMap c₀ z₀ n θ θ' R c' = otherMap c₀ z₀ n θ θ' R c) := by
  have hne : (c : ℂ) ≠ c₀ := fun e => PrimRoot.not_mem_wake (e ▸ hcW)
  obtain ⟨w, W⟩ := L.point c hc c.2 hcW
  obtain ⟨y, hy⟩ := L.exists_other hn hc W hne
  obtain ⟨ζ, rfl, h2, h3, h4⟩ := L.continuation hn hc W hne hO hθ hy
  have h5 := (continuous_subtype_val.tendsto c).eventually h4
  have hev := L.eventually_wakePt hc hO hcW
  have h3' : ∀ᶠ c' in 𝓝 (c : ℂ), (fc c')^[n] (ζ c') = ζ c' ∧ Function.minimalPeriod (fc c') (ζ c') = n := by
    filter_upwards [h3, isOpen_ball.eventually_mem hc] with c' h h' using ⟨h.1, L.period hn h' h.2 h.1⟩
  refine ⟨(continuousAt_cycleMap h2.continuousAt h3').congr ?_, ?_, fun h => ?_⟩
  · filter_upwards [hev, h5] with c' ⟨hc', w', W'⟩ h6 using (L.map_eq hn hc' W' (h6 c'.2)).symm
  · refine (ContinuousAt.comp (g := fun c' => deriv ((fc c')^[n]) (ζ c')) (analyticAt_multiplier n h2).continuousAt
      continuous_subtype_val.continuousAt).congr ?_
    filter_upwards [hev, h5] with c' ⟨hc', w', W'⟩ h6 using (L.mul_eq hn hc' W' (h6 c'.2)).symm
  · filter_upwards [hev, h5, cycleMap_eventually_eq h2.continuousAt h3' (by rwa [← L.mul_eq hn hc W hy])] with c' ⟨hc', w', W'⟩ h6 h7
    rw [L.map_eq hn hc' W' (h6 c'.2), h7, L.map_eq hn hc W hy]

/-- **`τ` is locally open** at the points where `|μ| ≤ 1`. -/
lemma map_open (h1 : ‖otherMul c₀ z₀ n θ θ' R c‖ ≤ 1) {s : Set MandelbrotSet} (hs : s ∈ 𝓝 c) :
    otherMap c₀ z₀ n θ θ' R '' (s ∩ {c | ‖otherMul c₀ z₀ n θ θ' R c‖ ≤ 1}) ∈ 𝓝[closedBall 0 1] otherMap c₀ z₀ n θ θ' R c := by
  have hne : (c : ℂ) ≠ c₀ := fun e => PrimRoot.not_mem_wake (e ▸ hcW)
  obtain ⟨w, W⟩ := L.point c hc c.2 hcW
  obtain ⟨y, hy⟩ := L.exists_other hn hc W hne
  obtain ⟨ζ, rfl, h2, h3, h4⟩ := L.continuation hn hc W hne hO hθ hy
  set lam : ℂ → ℂ := fun c' => deriv ((fc c')^[n]) (ζ c') with hlam
  obtain ⟨O, hO', hOc⟩ := mem_nhds_subtype _ _ _ |>.1 hs
  obtain ⟨ρ, hρ, H⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually_analyticAt.and (h3.and (h4.and
    ((eventually_mem_set.2 hO').and ((isOpen_ball.eventually_mem hc).and (hO.eventually_mem hcW))))))
  have hcρ : (c : ℂ) ∈ ball (c : ℂ) ρ := mem_ball_self hρ
  have hopen : ∀ s ⊆ ball (c : ℂ) ρ, IsOpen s → IsOpen (lam '' s) :=
    (AnalyticOnNhd.is_constant_or_isOpen (fun c' hc' => analyticAt_multiplier n (H c' hc').1) (convex_ball _ _).isPreconnected).resolve_left
      fun ⟨v, hv⟩ => by
        -- the multiplier is near `1`, so a value belongs to finitely many parameters
        have hv1 : ‖v - 1‖ < 1 := by
          rw [← hv c hcρ]; exact L.mult c hc _ (H c hcρ).2.1.2 (H c hcρ).2.1.1
        have hv0 : v ≠ 0 := by rintro rfl; norm_num at hv1
        have hv2 : ‖v‖ < 2 := by
          calc ‖v‖ = ‖(v - 1) + 1‖ := by rw [sub_add_cancel]
            _ ≤ ‖v - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ < 2 := by rw [norm_one]; linarith
        have h2n : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
        exact (infinite_of_mem_nhds _ (ball_mem_nhds (c : ℂ) hρ)) ((finite_multiplier hn hv0 (hv2.trans_le h2n).ne).subset fun c' hc' =>
          ⟨ζ c', (H c' hc').2.1.1, hv c' hc'⟩)
  have e0 : otherMap c₀ z₀ n θ θ' R c = lam c := by rw [L.map_of_le hn hc W h1, L.mul_eq hn hc W hy]
  rw [e0, mem_nhdsWithin]
  refine ⟨lam '' ball (c : ℂ) ρ, hopen _ Subset.rfl isOpen_ball, mem_image_of_mem _ hcρ, ?_⟩
  rintro _ ⟨⟨c', hc', rfl⟩, h5⟩
  have h5 : ‖lam c'‖ ≤ 1 := by simpa using h5
  have hc'M := mem_mandelbrot_of_norm_le isOpen_ball hopen (fun c hc h => mem_mandelbrot_of_attracting hn (H c hc).2.1.1 h) hc' h5
  obtain ⟨-, -, a1, a2, a3, a4⟩ := H c' hc'
  obtain ⟨w', W'⟩ := L.point c' a3 hc'M a4
  have e1 := L.mul_eq (c := ⟨c', hc'M⟩) hn a3 W' (a1 hc'M)
  have h6 : ‖otherMul c₀ z₀ n θ θ' R c'‖ ≤ 1 := by rw [e1]; exact h5
  exact ⟨⟨c', hc'M⟩, ⟨hOc a2, h6⟩, by rw [L.map_of_le (c := ⟨c', hc'M⟩) hn a3 W' h6]; exact e1⟩

end PrimLocal

/-! ## Continuity at `c₀` -/

namespace PrimLocal

variable (L : PrimLocal c₀ z₀ n θ θ' R r) (hn : 1 ≤ n) {b₀ : MandelbrotSet} (hb : (b₀ : ℂ) = c₀)
include L hn hb

/-- `μ(c)` is near `1` for `c` near `c₀`. -/
lemma continuousAt_mul_root : ContinuousAt (fun c : MandelbrotSet => otherMul c₀ z₀ n θ θ' R c) b₀ := by
  have h0 : otherMul c₀ z₀ n θ θ' R b₀ = 1 := by rw [hb]; exact otherMul_of_not_mem PrimRoot.not_mem_wake
  refine Metric.continuousAt_iff'.2 fun η hη => ?_
  filter_upwards [(continuous_subtype_val.tendsto b₀).eventually (by
    rw [hb]; exact (L.tendsto η hη).and (isOpen_ball.eventually_mem (mem_ball_self L.r_pos)))] with c ⟨h1, hc⟩
  rw [h0, dist_eq_norm]
  by_cases hcW : (c : ℂ) ∈ wake θ θ' c₀
  · obtain ⟨w, W⟩ := L.point c hc c.2 hcW
    obtain ⟨y, hy⟩ := L.exists_other hn hc W fun e => PrimRoot.not_mem_wake (e ▸ hcW)
    rw [L.mul_eq hn hc W hy]; exact h1 y hy.2.1 hy.2.2.1
  · rw [otherMul_of_not_mem hcW, sub_self, norm_zero]; exact hη

lemma continuousAt_map_root : ContinuousAt (otherMap c₀ z₀ n θ θ' R) b₀ := by
  have h0 : otherMul c₀ z₀ n θ θ' R b₀ = 1 := by rw [hb]; exact otherMul_of_not_mem PrimRoot.not_mem_wake
  have h0' : otherMap c₀ z₀ n θ θ' R b₀ = 1 := otherMap_of_not_mem (by rw [hb]; exact PrimRoot.not_mem_wake)
  have hμ := L.continuousAt_mul_root hn hb
  have hR : ContinuousAt (fun c : MandelbrotSet => rootRadius n (otherMul c₀ z₀ n θ θ' R c)) b₀ :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul ((continuousAt_const.max hμ.norm).log (by positivity)))
  have hR0 : rootRadius n (otherMul c₀ z₀ n θ θ' R b₀) = 0 := by simp [rootRadius, h0]
  have hg : Tendsto (fun c : MandelbrotSet => 2 * rootRadius n (otherMul c₀ z₀ n θ θ' R c) + ‖otherMul c₀ z₀ n θ θ' R c - 1‖) (𝓝 b₀) (𝓝 0) := by
    have h1 := hR.tendsto.const_mul 2
    have h2 := (hμ.tendsto.sub_const 1).norm
    rw [hR0, mul_zero] at h1
    rw [h0, sub_self, norm_zero] at h2
    simpa using h1.add h2
  rw [ContinuousAt, h0', tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hg
  filter_upwards [(continuous_subtype_val.tendsto b₀).eventually (isOpen_ball.eventually_mem (by rw [hb]; exact mem_ball_self L.r_pos)),
    hR.eventually_lt continuousAt_const (by rw [hR0]; exact one_pos)] with c hc h3
  have hR1 : 0 ≤ rootRadius n (otherMul c₀ z₀ n θ θ' R c) := Real.sqrt_nonneg _
  by_cases hcW : (c : ℂ) ∈ wake θ θ' c₀
  · obtain ⟨w, W⟩ := L.point c hc c.2 hcW
    have h4 : ‖otherMap c₀ z₀ n θ θ' R c - otherMul c₀ z₀ n θ θ' R c‖ ≤ 2 * rootRadius n (otherMul c₀ z₀ n θ θ' R c) := by
      by_cases h : ‖otherMul c₀ z₀ n θ θ' R c‖ ≤ 1
      · rw [L.map_of_le hn hc W h, sub_self, norm_zero]; positivity
      · obtain ⟨y, hy⟩ := L.exists_other hn hc W fun e => PrimRoot.not_mem_wake (e ▸ hcW)
        have hd := L.mul_eq hn hc W hy
        have hrep : 1 < ‖deriv ((fc c)^[n]) y‖ := by rw [← hd]; exact not_le.1 h
        have h5 := (cycleRoot_cycleMap (ζ := fun _ => y) (n := n) hrep hy.2.2.1 (L.period hn hc hy.2.1 hy.2.2.1)).norm_sub_le c.2 hy.2.2.1 hrep
          (by rw [← hd]; exact h3.le)
        rwa [← hd, ← L.map_eq hn hc W (ζ := fun _ => y) hy] at h5
    calc _ = ‖(otherMap c₀ z₀ n θ θ' R c - otherMul c₀ z₀ n θ θ' R c) + (otherMul c₀ z₀ n θ θ' R c - 1)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  · rw [otherMap_of_not_mem hcW, sub_self, norm_zero]; positivity

end PrimLocal

/-! ## The inner neighbourhood -/

/-- **The inner part of `M` at a primitive root**: `M ∩ cl W` has arbitrarily small connected neighbourhoods `N` at `c₀`, and `N` is a neighbourhood in `M`
of each of its other points. The hypothesis `H`: the rays `θ`, `θ'` land together for `c ∈ M ∩ W` near `c₀`, if they land at repelling points. -/
theorem PrimRoot.inner_nhd (D : PrimRoot c₀ z₀ n θ θ' m) (H : ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet → c ∈ wake θ θ' c₀ → ∀ w w', Lands c θ w →
    Lands c θ' w' → 1 < ‖deriv ((fc c)^[n]) w‖ → 1 < ‖deriv ((fc c)^[n]) w'‖ → w = w') {ε : ℝ} (hε : 0 < ε) :
    ∃ N ⊆ MandelbrotSet ∩ closure (wake θ θ' c₀), c₀ ∈ N ∧ IsPreconnected N ∧ N ⊆ ball c₀ ε ∧
    (∃ O, IsOpen O ∧ c₀ ∈ O ∧ O ∩ (MandelbrotSet ∩ closure (wake θ θ' c₀)) ⊆ N) ∧
    ∀ x ∈ N, x ≠ c₀ → ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ MandelbrotSet ⊆ N := by
  have : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.1 isCompact_mandelbrot
  obtain ⟨R, r, L⟩ := D.exists_local H
  have hn := D.hn
  have hO := D.isOpen_wake
  have hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j := ⟨m, D.per⟩
  set innerMap := otherMap c₀ z₀ n θ θ' R with hmap
  set innerMul := otherMul c₀ z₀ n θ θ' R with hmul
  set b₀ : MandelbrotSet := ⟨c₀, D.mem⟩ with hb₀
  have hb : (b₀ : ℂ) = c₀ := rfl
  set ρ := min (r / 2) (ε / 2) with hρd
  have hρ : 0 < ρ := lt_min (half_pos L.r_pos) (half_pos hε)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self L.r_pos)
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  set K : Set MandelbrotSet := {c | dist c b₀ ≤ ρ ∧ (c : ℂ) ∈ closure (wake θ θ' c₀)} with hK
  have hK1 : IsClosed {c : MandelbrotSet | dist c b₀ ≤ ρ} := isClosed_le (continuous_id.dist continuous_const) continuous_const
  have hK2 : IsClosed {c : MandelbrotSet | (c : ℂ) ∈ closure (wake θ θ' c₀)} := isClosed_closure.preimage continuous_subtype_val
  have hKcl : IsClosed K := hK1.inter hK2
  have hKr : ∀ c ∈ K, (c : ℂ) ∈ ball c₀ r := fun c hc => lt_of_le_of_lt hc.1 hρr
  have hKW : ∀ c ∈ K, c ≠ b₀ → (c : ℂ) ∈ wake θ θ' c₀ := fun c hc hne => by
    by_contra h
    exact hne (Subtype.ext (frontier_wake_inter_mandelbrot D.para D.para' ⟨⟨hc.2, by rwa [hO.interior_eq]⟩, c.2⟩))
  have hb₀K : b₀ ∈ K := ⟨by rw [dist_self]; exact hρ.le, root_mem_closure_wake D.para D.lt D.len⟩
  have hτ0 : innerMap b₀ = 1 := otherMap_of_not_mem PrimRoot.not_mem_wake
  have hμ0 : innerMul b₀ = 1 := otherMul_of_not_mem PrimRoot.not_mem_wake
  have hτc : ContinuousOn innerMap K := fun c hc => by
    by_cases h : c = b₀
    · rw [h]; exact (L.continuousAt_map_root hn hb).continuousWithinAt
    · exact (L.continuousAt hn (hKr c hc) hO hθ (hKW c hc h)).1.continuousWithinAt
  have hμc : ContinuousOn (fun c : MandelbrotSet => innerMul c) K := fun c hc => by
    by_cases h : c = b₀
    · rw [h]; exact (L.continuousAt_mul_root hn hb).continuousWithinAt
    · exact (L.continuousAt hn (hKr c hc) hO hθ (hKW c hc h)).2.1.continuousWithinAt
  have hfib : ∀ c ∈ K, innerMap c = 1 → c = b₀ := fun c hc e => by
    by_contra h
    obtain ⟨w, W⟩ := L.point c (hKr c hc) c.2 (hKW c hc h)
    exact L.map_ne_one hn (hKr c hc) W e
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ c ∈ K, dist (innerMap c) 1 < δ → dist c b₀ < ρ := by
    have h1 : IsClosed (innerMap '' (K ∩ {c : MandelbrotSet | dist c b₀ = ρ})) :=
      ((hKcl.inter (isClosed_eq (continuous_id.dist continuous_const) continuous_const)).isCompact.image_of_continuousOn
        (hτc.mono inter_subset_left)).isClosed
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 h1.isOpen_compl 1 (by
      rintro ⟨c, ⟨hc, h2⟩, e⟩
      have h2 : dist c b₀ = ρ := h2
      rw [hfib c hc e, dist_self] at h2
      exact hρ.ne h2)
    exact ⟨δ, hδ, fun c h2 h3 => lt_of_le_of_ne h2.1 fun h4 => h h3 ⟨c, ⟨h2, h4⟩, rfl⟩⟩
  set N : Set MandelbrotSet := {c | c ∈ K ∧ dist (innerMap c) 1 < δ} with hN
  have hNK : N ⊆ K := fun c hc => hc.1
  have hb₀N : b₀ ∈ N := ⟨hb₀K, by rw [hτ0, dist_self]; exact hδ⟩
  have hNo : ∀ c ∈ N, c ≠ b₀ → N ∈ 𝓝 c := fun c hc hne => by
    have hcW := hKW c hc.1 hne
    filter_upwards [((continuous_id.dist continuous_const).continuousAt).eventually_lt (continuousAt_const (y := ρ)) (hsmall c hc.1 hc.2),
      (continuous_subtype_val.tendsto c).eventually (hO.eventually_mem hcW),
      ((L.continuousAt hn (hKr c hc.1) hO hθ hcW).1.dist continuousAt_const).eventually_lt continuousAt_const hc.2] with c' a1 a2 a3
    exact ⟨⟨le_of_lt a1, subset_closure a2⟩, a3⟩
  have hNc : IsPreconnected N := by
    refine isPreconnected_of_localOpen (D := {c | c ∈ K ∧ ‖innerMul c‖ ≤ 1}) hKcl hNK hb₀N hτc (fun c hc => ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩)
      norm_one.le hδ hNo hfib (hμc.norm.preimage_isClosed_of_isClosed hKcl isClosed_Iic) (fun c hc => hc.1) (fun c hc => ?_) (fun c hc hcD => ?_)
      fun c hc hcD hne s hs => ?_
    · by_cases h : c = b₀
      · rw [h, hτ0, norm_one]
      · obtain ⟨w, W⟩ := L.point c (hKr c hc.1) c.2 (hKW c hc.1 h)
        rw [hmap, L.map_of_le hn (hKr c hc.1) W hc.2]; exact hc.2
    · have h1 : 1 < ‖innerMul c‖ := by by_contra h; exact hcD ⟨hc.1, not_lt.1 h⟩
      have hne : c ≠ b₀ := by rintro rfl; rw [hμ0, norm_one] at h1; exact lt_irrefl _ h1
      exact (L.continuousAt hn (hKr c hc.1) hO hθ (hKW c hc.1 hne)).2.2 h1
    · refine mem_of_superset (L.map_open hn (hKr c hc.1) hO hθ (hKW c hc.1 hne) hcD.2 (inter_mem hs (hNo c hc hne))) (image_mono ?_)
      exact fun x hx => ⟨hx.1.1, hx.1.2.1, hx.2⟩
  refine ⟨Subtype.val '' N, ?_, ⟨b₀, hb₀N, rfl⟩, hNc.image _ continuous_subtype_val.continuousOn, ?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩; exact ⟨c.2, hc.1.2⟩
  · rintro _ ⟨c, hc, rfl⟩; exact lt_of_le_of_lt hc.1.1 hρε
  · obtain ⟨O, hO, hOc⟩ := mem_nhds_subtype _ _ _ |>.1 (inter_mem (ball_mem_nhds b₀ hρ)
      (((L.continuousAt_map_root hn hb).dist continuousAt_const).eventually_lt (continuousAt_const (y := δ))
        (by rw [← hmap, hτ0, dist_self]; exact hδ)))
    obtain ⟨V, hVO, hV, hbV⟩ := _root_.mem_nhds_iff.1 hO
    exact ⟨V, hV, hbV, fun x hx => ⟨⟨x, hx.2.1⟩, ⟨⟨le_of_lt (hOc (hVO hx.1)).1, hx.2.2⟩, (hOc (hVO hx.1)).2⟩, rfl⟩⟩
  · rintro _ ⟨c, hc, rfl⟩ hne
    obtain ⟨O, hO, hOc⟩ := mem_nhds_subtype _ _ _ |>.1 (hNo c hc fun e => hne (congrArg Subtype.val e))
    obtain ⟨V, hVO, hV, hbV⟩ := _root_.mem_nhds_iff.1 hO
    exact ⟨V, hV, hbV, fun x hx => ⟨⟨x, hx.2⟩, hOc (hVO hx.1), rfl⟩⟩

end

end MLC.Quadratic

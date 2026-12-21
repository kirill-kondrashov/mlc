import Mathlib
import Mlc.Foundations.FDynPreperiodicLanding

/-!
# A local inverse of `f_c^k` near a non-critical point, uniform in the parameter

Let `(f_{c₀}^k)'(w₀) ≠ 0` and `z₀ = f_{c₀}^k(w₀)`. For `c` near `c₀` the map `f_c^k` is injective on a disk
`B̄(w₀, ρ)` with a lower bound `μ` for its difference quotients (`iterate_injective_near`). This file adds
surjectivity onto a fixed disk around `z₀`, and continuity of the inverse in both variables:

* `ball_subset_image_of_expanding`: an open continuous map `F` with `μ |x − w₀| ≤ |F x − F w₀|` on
  `B̄(w₀, ρ)` covers the disk `B(F w₀, μρ)` by the image of `B(w₀, ρ)` (a clopen argument in the disk:
  the image of the sphere stays at distance `≥ μρ`).
* `iterate_local_inverse`: there is `g : ℂ → ℂ → ℂ` with `f_c^k (g c y) = y`, `g c y ∈ B(w₀, ρ)` for
  `c ∈ B(c₀, δ)`, `y ∈ B(z₀, r)`, continuous in `(c, y)`; with the expansion this `g` is the unique
  preimage in `B̄(w₀, ρ)` (`iterate_local_inverse_unique`).

This is the inverse branch along which the rays of `f_c` will be continued below the critical level for
`c ∉ M` (Douady–Hubbard; Milnor, *Periodic orbits, external rays and the Mandelbrot set*). No improvement
on the literature.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

/-- **An expanding open map covers a disk.** If `F` is open and continuous and
`μ |x − w₀| ≤ |F x − F w₀|` on `B̄(w₀, ρ)`, then `F(B(w₀, ρ)) ⊇ B(F w₀, μρ)`. -/
lemma ball_subset_image_of_expanding {F : ℂ → ℂ} (hF : IsOpenMap F) (hc : Continuous F) {w0 : ℂ}
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (hexp : ∀ x, ‖x - w0‖ ≤ ρ → μ * ‖x - w0‖ ≤ ‖F x - F w0‖) :
    ball (F w0) (μ * ρ) ⊆ F '' ball w0 ρ := by
  have hsub : closure (F '' ball w0 ρ) ⊆ F '' closedBall w0 ρ :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall w0 ρ).image hc).isClosed
  refine (convex_ball (F w0) (μ * ρ)).isPreconnected.subset_of_closure_inter_subset
    (hF _ isOpen_ball) ⟨F w0, mem_ball_self (by positivity), w0, mem_ball_self hρ, rfl⟩ ?_
  rintro y ⟨hycl, hyV⟩
  obtain ⟨x, hx, rfl⟩ := hsub hycl
  refine ⟨x, ?_, rfl⟩
  rw [mem_ball, dist_eq_norm]
  rcases (mem_closedBall_iff_norm.1 hx).lt_or_eq with h | h
  · exact h
  · exfalso
    have h1 := hexp x h.le
    rw [h] at h1
    have h2 : ‖F x - F w0‖ < μ * ρ := by simpa [dist_eq_norm] using hyV
    linarith

/-- Uniform closeness of `f_c^k` and `f_{c'}^k` on a compact disk for nearby parameters. -/
lemma iterate_uniform_near (k : ℕ) (c w0 : ℂ) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ c' : ℂ, ‖c' - c‖ < η → ∀ x : ℂ, ‖x - w0‖ ≤ ρ →
      ‖(fc c')^[k] x - (fc c)^[k] x‖ < ε := by
  have hK : IsCompact (closedBall c 1 ×ˢ closedBall w0 ρ) :=
    (isCompact_closedBall c 1).prod (isCompact_closedBall w0 ρ)
  have hU := hK.uniformContinuousOn_of_continuous (continuous_iterate_joint k).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hU
  obtain ⟨η, hη, H⟩ := hU ε hε
  refine ⟨min η 1, lt_min hη one_pos, fun c' hc' x hx => ?_⟩
  have hc'1 : ‖c' - c‖ < 1 := lt_of_lt_of_le hc' (min_le_right _ _)
  have hmem : (c', x) ∈ closedBall c 1 ×ˢ closedBall w0 ρ :=
    ⟨mem_closedBall_iff_norm.2 hc'1.le, mem_closedBall_iff_norm.2 hx⟩
  have hmem' : (c, x) ∈ closedBall c 1 ×ˢ closedBall w0 ρ :=
    ⟨mem_closedBall_self zero_le_one, mem_closedBall_iff_norm.2 hx⟩
  have hd : dist (c', x) (c, x) < η := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_lt (lt_of_lt_of_le hc' (min_le_left _ _)) hη
  have := H _ hmem _ hmem' hd
  rwa [dist_eq_norm] at this

open scoped Classical in
/-- The chosen preimage in the disk `B(w₀, ρ)` (if any). -/
def localInv (k : ℕ) (w0 : ℂ) (ρ : ℝ) (c y : ℂ) : ℂ :=
  if h : ∃ x : ℂ, ‖x - w0‖ < ρ ∧ (fc c)^[k] x = y then h.choose else w0

lemma localInv_spec {k : ℕ} {w0 : ℂ} {ρ : ℝ} {c y : ℂ}
    (h : ∃ x : ℂ, ‖x - w0‖ < ρ ∧ (fc c)^[k] x = y) :
    ‖localInv k w0 ρ c y - w0‖ < ρ ∧ (fc c)^[k] (localInv k w0 ρ c y) = y := by
  unfold localInv
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- **A local inverse of `f_c^k`, uniform in `c`.** If `(f_{c₀}^k)'(w₀) ≠ 0` there are `μ, ρ, δ, r > 0`
such that for `|c − c₀| < δ` the map `f_c^k` expands by `μ` on `B̄(w₀, ρ)`, and every `y ∈ B(z₀, r)`,
`z₀ = f_{c₀}^k(w₀)`, has a preimage `g c y ∈ B(w₀, ρ)`, continuous in `(c, y)`. -/
theorem iterate_local_inverse {c0 w0 : ℂ} {k : ℕ} (hd : deriv ((fc c0)^[k]) w0 ≠ 0) :
    ∃ μ > 0, ∃ ρ > 0, ∃ δ > 0, ∃ r > 0,
      (∀ c : ℂ, ‖c - c0‖ < δ → ∀ x y : ℂ, ‖x - w0‖ ≤ ρ → ‖y - w0‖ ≤ ρ →
        μ * ‖x - y‖ ≤ ‖(fc c)^[k] x - (fc c)^[k] y‖) ∧
      (∀ c : ℂ, ‖c - c0‖ < δ → ∀ y : ℂ, ‖y - (fc c0)^[k] w0‖ < r →
        ‖localInv k w0 ρ c y - w0‖ < ρ ∧ (fc c)^[k] (localInv k w0 ρ c y) = y) ∧
      ContinuousOn (fun q : ℂ × ℂ => localInv k w0 ρ q.1 q.2) (ball c0 δ ×ˢ ball ((fc c0)^[k] w0) r) := by
  obtain ⟨μ, hμ, ρ, hρ, δ0, hδ0, hinj⟩ := iterate_injective_near hd
  set z0 := (fc c0)^[k] w0 with hz0
  have hμρ : 0 < μ * ρ / 2 := by positivity
  -- `f_c^k(w₀)` stays near `z₀`
  obtain ⟨δ1, hδ1, H1⟩ := iterate_uniform_near k c0 w0 0 hμρ
  set δ := min δ0 δ1 with hδdef
  have hδ : 0 < δ := lt_min hδ0 hδ1
  have hexists : ∀ c : ℂ, ‖c - c0‖ < δ → ∀ y : ℂ, ‖y - z0‖ < μ * ρ / 2 →
      ∃ x : ℂ, ‖x - w0‖ < ρ ∧ (fc c)^[k] x = y := by
    intro c hc y hy
    have hc0 : ‖c - c0‖ < δ0 := lt_of_lt_of_le hc (min_le_left _ _)
    have hc1 : ‖c - c0‖ < δ1 := lt_of_lt_of_le hc (min_le_right _ _)
    have hw := H1 c hc1 w0 (by simp)
    have hyb : y ∈ ball ((fc c)^[k] w0) (μ * ρ) := by
      rw [mem_ball, dist_eq_norm]
      calc ‖y - (fc c)^[k] w0‖ = ‖(y - z0) - ((fc c)^[k] w0 - z0)‖ := by congr 1; ring
        _ ≤ ‖y - z0‖ + ‖(fc c)^[k] w0 - z0‖ := norm_sub_le _ _
        _ < μ * ρ / 2 + μ * ρ / 2 := add_lt_add hy hw
        _ = μ * ρ := by ring
    obtain ⟨x, hx, hxy⟩ := ball_subset_image_of_expanding (isOpenMap_iterate_fc c k)
      (continuous_iterate_fc c k) hρ hμ (fun x hx => hinj c hc0 x w0 hx (by simp [hρ.le])) hyb
    exact ⟨x, by simpa [dist_eq_norm] using hx, hxy⟩
  refine ⟨μ, hμ, ρ, hρ, δ, hδ, μ * ρ / 2, hμρ,
    fun c hc => hinj c (lt_of_lt_of_le hc (min_le_left _ _)),
    fun c hc y hy => localInv_spec (hexists c hc y hy), ?_⟩
  -- continuity
  rw [Metric.continuousOn_iff]
  rintro ⟨c, y⟩ ⟨hc, hy⟩ ε hε
  rw [mem_ball, dist_eq_norm] at hc hy
  have hμε : 0 < μ * ε / 2 := by positivity
  obtain ⟨η, hη, Hη⟩ := iterate_uniform_near k c w0 ρ hμε
  refine ⟨min η (μ * ε / 2), lt_min hη hμε, ?_⟩
  rintro ⟨c', y'⟩ ⟨hc', hy'⟩ hdist
  rw [mem_ball, dist_eq_norm] at hc' hy'
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
  have hcc : ‖c' - c‖ < η := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hyy : ‖y' - y‖ < μ * ε / 2 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  obtain ⟨hx, hfx⟩ := localInv_spec (hexists c hc y hy)
  obtain ⟨hx', hfx'⟩ := localInv_spec (hexists c' hc' y' hy')
  set x := localInv k w0 ρ c y
  set x' := localInv k w0 ρ c' y'
  have hexp := hinj c (lt_of_lt_of_le hc (min_le_left _ _)) x' x hx'.le hx.le
  have hclose := Hη c' hcc x' hx'.le
  rw [hfx'] at hclose
  rw [hfx] at hexp
  have : ‖(fc c)^[k] x' - y‖ ≤ ‖(fc c)^[k] x' - y'‖ + ‖y' - y‖ := by
    calc ‖(fc c)^[k] x' - y‖ = ‖((fc c)^[k] x' - y') + (y' - y)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  rw [norm_sub_rev ((fc c)^[k] x') y'] at this
  show dist x' x < ε
  rw [dist_eq_norm]
  have h2 : ‖y' - (fc c)^[k] x'‖ < μ * ε / 2 := hclose
  nlinarith

/-- The local inverse is the only preimage in the disk. -/
lemma iterate_local_inverse_unique {c : ℂ} {k : ℕ} {w0 : ℂ} {μ ρ : ℝ} (hμ : 0 < μ)
    (hexp : ∀ x y : ℂ, ‖x - w0‖ ≤ ρ → ‖y - w0‖ ≤ ρ → μ * ‖x - y‖ ≤ ‖(fc c)^[k] x - (fc c)^[k] y‖)
    {x y : ℂ} (hx : ‖x - w0‖ ≤ ρ) (hy : ‖y - w0‖ ≤ ρ) (hxy : (fc c)^[k] x = (fc c)^[k] y) :
    x = y := by
  have := hexp x y hx hy
  rw [hxy, sub_self, norm_zero] at this
  have h0 : ‖x - y‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end

end MLC.Quadratic

import MlcUnconditional.BottcherConj
import MlcUnconditional.NearIdentity
import Mlc.Foundations.FDynMandelbrotConnected

/-!
# Caps

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "One level". No code of Kurik, no result of Jaswal.

* **`exists_caps`**: for `τ > 0` there is one `k < 1` such that for all `x`, `y` in the Mandelbrot set there is a quasiconformal diffeomorphism with the bound `k` that agrees with the conjugacy of the basins on `{G ≥ τ}` and takes `x` to `y`.
-/

open Set Filter Topology Metric Complex

namespace MLC.Qc

open MLC.Quadratic

/-- A cap for a near parameter. -/
theorem exists_cap_near {x : ℂ} (hx : x ∈ MandelbrotSet) {τ : ℝ} (hτ : 0 < τ) : ∀ᶠ y in 𝓝 x, y ∈ MandelbrotSet → ∃ h : ℂ → ℂ, IsDiffeo h (1 / 3) ∧ (∀ z, τ ≤ green_function x z → h z = bconj x y z) ∧ h x = y := by
  have hGc : Continuous (green_function x) := continuous_green_function x
  set A : Set ℂ := {z | τ ≤ green_function x z} with hA
  set B : Set ℂ := {z | green_function x z ≤ τ / 2} with hB
  have hAc : IsClosed A := isClosed_le continuous_const hGc
  have hBc : IsClosed B := isClosed_le hGc continuous_const
  have hAB : Disjoint A B := disjoint_left.2 fun z (h1 : τ ≤ green_function x z) (h2 : green_function x z ≤ τ / 2) => by linarith
  have hb : Bornology.IsBounded (A ∪ B)ᶜ := (MLC.Waves.isBounded_sublevel (c := x) τ).subset fun z hz => by
    by_contra h
    have h1 : τ ≤ green_function x z := not_lt.1 h
    exact hz (.inl h1)
  obtain ⟨l, L, hL0, l1, l2, l3, l4, l5⟩ := exists_plane_cutoff hAc hBc hAB hb
  -- the domain of the holomorphic part
  set W : Set ℂ := {z | τ / 4 < green_function x z} with hW
  have hWo : IsOpen W := isOpen_lt continuous_const hGc
  have hWK : W ⊆ (K x)ᶜ := fun z (hz : τ / 4 < green_function x z) h => by
    rw [(green_function_eq_zero_iff_mem_K x z).2 h] at hz; linarith
  obtain ⟨r, hr, hrW⟩ : ∃ r > 0, ∀ z, l z ≠ 0 → ball z r ⊆ W := by
    have hC : IsCompact Wᶜ := Metric.isCompact_of_isClosed_isBounded hWo.isClosed_compl ((MLC.Waves.isBounded_sublevel (c := x) τ).subset fun z hz => by
      have h1 : green_function x z ≤ τ / 4 := not_lt.1 hz
      show green_function x z < τ
      linarith)
    have hF : IsClosed {z | τ / 2 ≤ green_function x z} := isClosed_le continuous_const hGc
    obtain ⟨r, hr, hd⟩ := (disjoint_left.2 fun z hz (h2 : τ / 2 ≤ green_function x z) => by
      have h1 : green_function x z ≤ τ / 4 := not_lt.1 hz
      linarith : Disjoint Wᶜ {z | τ / 2 ≤ green_function x z}).exists_thickenings hC hF
    refine ⟨r, hr, fun z hz w hw => ?_⟩
    by_contra hwW
    have hz2 : z ∈ {z | τ / 2 ≤ green_function x z} := by
      by_contra h
      have h1 : green_function x z ≤ τ / 2 := (not_le.1 h).le
      exact hz (l4 z h1)
    exact disjoint_left.1 hd (mem_thickening_iff.2 ⟨w, hwW, by rw [dist_comm]; exact hw⟩) (self_subset_thickening hr _ hz2)
  -- the size
  set M : ℝ := L + 2 / r with hM
  have hM0 : 0 < M := by positivity
  set e : ℝ := 1 / (8 * M) with he
  have he0 : 0 < e := by positivity
  filter_upwards [bconj_near hx (show 0 < τ / 4 by positivity) he0, ball_mem_nhds x he0] with y h1 h2 hy
  set u : ℂ → ℂ := fun z => bconj x y z - z - (y - x) with hu
  have hud : DifferentiableOn ℂ u W := (((differentiableOn_bconj hx hy).mono hWK).sub differentiableOn_id).sub_const _
  have hue : ∀ z ∈ W, ‖u z‖ ≤ 2 * e := fun z hz => by
    have a1 := h1 hy z (le_of_lt hz)
    have a2 : ‖y - x‖ < e := by rw [mem_ball, dist_eq_norm] at h2; exact h2
    calc ‖u z‖ ≤ ‖bconj x y z - z‖ + ‖y - x‖ := norm_sub_le _ _
      _ ≤ 2 * e := by linarith
  obtain ⟨c1, c2⟩ := smooth_term l1 l2 l5 hr hWo hrW hud (by positivity) hue
  set v : ℂ → ℂ := fun z => (l z : ℂ) * u z + (y - x) with hv
  have v1 : ContDiff ℝ 1 v := c1.add contDiff_const
  have v2 : ∀ z, ‖fderiv ℝ v z‖ ≤ 1 / 4 := fun z => by
    rw [hv, fderiv_add_const]
    have h3 : M * (1 / (8 * M)) = 1 / 8 := by field_simp
    have h4 : ‖fderiv ℝ (fun z => (l z : ℂ) * u z) z‖ ≤ 2 * e * M := c2 z
    rw [he] at h4
    linarith
  refine ⟨fun z => z + v z, isDiffeo_of_small v1 v2, fun z hz => ?_, ?_⟩
  · simp only [hv, hu, l3 z hz, ofReal_one]; ring
  · have h0 : green_function x x = 0 := by
      have h4 := green_function_functional_eq x 0
      rw [(green_function_eq_zero_iff_mem_K x 0).2 (zero_mem_K hx), mul_zero, fc_eq, zero_pow two_ne_zero, zero_add] at h4
      exact h4
    have h5 : l x = 0 := l4 x (by show green_function x x ≤ τ / 2; rw [h0]; positivity)
    simp only [hv, h5, ofReal_zero]; ring

lemma IsDiffeo.mono {h : ℂ → ℂ} {k k' : ℝ} (hh : IsDiffeo h k) (hk : k ≤ k') (hk' : k' < 1) : IsDiffeo h k' :=
  ⟨hh.contDiff, hh.homeo, hh.nonneg.trans hk, hk', hh.ne, fun z => (hh.le z).trans (by gcongr)⟩

/-- **Caps with one constant.** -/
theorem exists_caps {τ : ℝ} (hτ : 0 < τ) : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x ∈ MandelbrotSet, ∀ y ∈ MandelbrotSet, ∃ h : ℂ → ℂ, IsDiffeo h k ∧ (∀ z, τ ≤ green_function x z → h z = bconj x y z) ∧ h x = y := by
  -- the constants are numbered
  let κ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have k0 : ∀ n, 0 ≤ κ n := fun n => sub_nonneg.2 (by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)])
  have k1 : ∀ n, κ n < 1 := fun n => sub_lt_self _ (by positivity)
  have km : ∀ {m n}, m ≤ n → κ m ≤ κ n := fun {m n} h => by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by linarith)) 1
  have kex : ∀ k : ℝ, k < 1 → ∃ n, k ≤ κ n := fun k hk => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hk)
    refine ⟨n, ?_⟩
    have : 1 / ((n : ℝ) + 2) ≤ 1 / (n + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    show k ≤ 1 - 1 / ((n : ℝ) + 2)
    linarith
  have hnK : ∀ {x z : ℂ}, τ ≤ green_function x z → z ∉ K x := fun {x z} hz h => by
    rw [(green_function_eq_zero_iff_mem_K x z).2 h] at hz; linarith
  obtain ⟨n, hn⟩ := exists_uniform_of_chain isCompact_mandelbrot isConnected_mandelbrot_set.isPreconnected (P := fun n x y => ∃ h : ℂ → ℂ, IsDiffeo h (κ n) ∧ (∀ z, τ ≤ green_function x z → h z = bconj x y z) ∧ h x = y)
    (fun {m n x y} hmn ⟨h, a, b⟩ => ⟨h, a.mono (km hmn) (k1 n), b⟩)
    (fun x hx => by
      obtain ⟨n, hn⟩ := kex (1 / 3) (by norm_num)
      refine ⟨n, eventually_nhdsWithin_iff.2 ?_⟩
      filter_upwards [exists_cap_near hx hτ] with y hy hyM
      obtain ⟨h, a, b⟩ := hy hyM
      exact ⟨h, a.mono hn (k1 n), b⟩)
    (fun n => ⟨n, fun x hx y hy ⟨h, a, b, c⟩ => by
      set g : ℂ → ℂ := ⇑(a.homeo.homeomorph h).symm with hg
      have hgh : ∀ z, g (h z) = z := fun z => (a.homeo.homeomorph h).symm_apply_apply z
      refine ⟨g, a.inverse fun w => (a.homeo.homeomorph h).apply_symm_apply w, fun z hz => ?_, by rw [← c, hgh]⟩
      have h1 : z = h (bconj y x z) := by
        rw [b _ (by rw [green_bconj hy hx (hnK hz)]; exact hz), bconj_bconj hy hx (hnK hz), bconj_self hy (hnK hz)]
      conv_lhs => rw [h1]
      exact hgh _⟩)
    (fun n n' => by
      obtain ⟨m, hm⟩ := kex _ (compBound_lt (k0 n) (k1 n) (k0 n') (k1 n'))
      refine ⟨m, fun x hx y hy z _ ⟨h, a, b, c⟩ ⟨h', a', b', c'⟩ => ⟨h' ∘ h, (a'.comp a).mono hm (k1 m), fun w hw => ?_, by rw [Function.comp_apply, c, c']⟩⟩
      rw [Function.comp_apply, b w hw, b' _ (by rw [green_bconj hx hy (hnK hw)]; exact hw), bconj_bconj hx hy (hnK hw)])
  exact ⟨κ n, k0 n, k1 n, hn⟩

end MLC.Qc

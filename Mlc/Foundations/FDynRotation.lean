import Mlc.Foundations.FDynCyclicRank
import Mlc.Foundations.FDynGapWindow

/-!
# Doubling rotates the angles of `Θ`

Assume `0` is in the domain of depth `1` (the critical piece is cut) and that the rays at `α` have no antipodal
pair. By `Θ_in_closed_half_circle` the lifts `L` of `Θ` in a window `[b, b + 1/2]` form a finite set, and each
lift `t` has exactly one lift of `2t` in the window. Doubling on `L` is increasing on `t ≤ cut` and on
`cut < t`, with `cut = (⌈b - 1/2⌉ + b + 1/2) / 2`, and sends the upper part below the lower part: this is
`rank_rotation` applied to the lifts.

* `doubling_rotates_ranks`: there are `cut` and `p` such that for `t, t' ∈ L` with `t' ≡ 2t (mod 1)`,
  `rank t' + (if t ≤ cut then 0 else #L) = rank t + p` (and every `t ∈ L` has such a `t' ∈ L`): doubling acts on the ranks of the angles of `Θ` (in the
  half circle) as a rotation by `p` (mod `#L`); every angle of `Θ` has a lift in `L`.

By hand: this is the rotation number of the cycle of rays at `α` (Goldberg), here obtained from the half circle
of `critical_sector_half_circle` and the cyclic monotonicity of doubling, with no combinatorial input on the
cycle. It is not shown that `p / #L` is the rotation number of `α` for the Mandelbrot parameter, and no
improvement on the literature is claimed.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

lemma RayData.OnΘ.add_int {d : RayData c ψ} {θ : ℝ} (hθ : d.OnΘ θ) (m : ℤ) : d.OnΘ (θ + m) := by
  obtain ⟨q, hq, k, rfl⟩ := hθ
  exact ⟨q, hq, k + m, by push_cast; ring⟩

lemma RayData.OnΘ.double {d : RayData c ψ} {x : ℝ} (hx : d.OnΘ x) : d.OnΘ (2 * x) := by
  obtain ⟨θ, hθ, k, rfl⟩ := hx
  obtain ⟨θ', hθ', m, hm⟩ := d.doubling θ hθ
  exact ⟨θ', hθ', 2 * k - m, by push_cast; linarith⟩

/-- **Doubling rotates the ranks of the angles of `Θ` in a half circle window.** -/
theorem doubling_rotates_ranks (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1)
    (hna : ∀ θ ∈ d.Θ, ∀ θ' ∈ d.Θ, ∀ k : ℤ, (θ' : ℝ) ≠ θ + 1 / 2 + k) :
    ∃ (b : ℝ) (L : Finset ℝ), (∀ r, r ∈ L ↔ r ∈ Icc b (b + 1 / 2) ∧ d.OnΘ r) ∧
      (∀ θ ∈ d.Θ, ∃ k : ℤ, (θ : ℝ) + k ∈ L) ∧
      (∀ t ∈ L, ∃ t' ∈ L, ∃ m : ℤ, t' = 2 * t + m) ∧
      ∃ (cut : ℝ) (p : ℕ), ∀ t ∈ L, ∀ t' ∈ L, (∃ m : ℤ, t' = 2 * t + m) →
        rank L t' + (if t ≤ cut then 0 else L.card) = rank L t + p := by
  classical
  obtain ⟨b, hb⟩ := Θ_in_closed_half_circle h d hρ h0
  -- the finite set of lifts in the window
  set F : Finset ℝ := d.Θ.image (fun θ : ℚ => (θ : ℝ) + ⌈b - (θ : ℝ)⌉) with hF
  set L : Finset ℝ := F.filter (fun r => r ∈ Icc b (b + 1 / 2) ∧ d.OnΘ r) with hL
  have hmemL : ∀ r, r ∈ L ↔ r ∈ Icc b (b + 1 / 2) ∧ d.OnΘ r := by
    intro r
    simp only [hL, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro ⟨hr, hOn⟩
      refine ⟨?_, hr, hOn⟩
      obtain ⟨θ, hθ, k, hk⟩ := hOn
      refine Finset.mem_image.2 ⟨θ, hθ, ?_⟩
      have h1 : ⌈b - (θ : ℝ)⌉ ≤ k := Int.ceil_le.2 (by linarith [hr.1])
      have h2 : (k : ℝ) < ⌈b - (θ : ℝ)⌉ + 1 := by
        have := Int.le_ceil (b - (θ : ℝ)); linarith [hr.2]
      have h2' : k < ⌈b - (θ : ℝ)⌉ + 1 := by exact_mod_cast h2
      have : k = ⌈b - (θ : ℝ)⌉ := by omega
      rw [← this]; exact hk
  -- the window lift of the double
  set n0 : ℤ := ⌈b - 1 / 2⌉ with hn0
  set cut : ℝ := ((n0 : ℝ) + b + 1 / 2) / 2 with hcut
  set σ : ℝ → ℝ := fun t => 2 * t - ⌈2 * t - b - 1 / 2⌉ with hσ
  have hceil : ∀ t ∈ L, (t ≤ cut → ⌈2 * t - b - 1 / 2⌉ = n0) ∧
      (cut < t → ⌈2 * t - b - 1 / 2⌉ = n0 + 1) := by
    intro t ht
    obtain ⟨hw, -⟩ := (hmemL t).1 ht
    have hlow : n0 ≤ ⌈2 * t - b - 1 / 2⌉ := Int.ceil_mono (by linarith [hw.1])
    have hup : ⌈2 * t - b - 1 / 2⌉ ≤ n0 + 1 := by
      have : ⌈2 * t - b - 1 / 2⌉ ≤ ⌈b - 1 / 2 + 1⌉ := Int.ceil_mono (by linarith [hw.2])
      rwa [Int.ceil_add_one] at this
    constructor
    · intro hc
      have : ⌈2 * t - b - 1 / 2⌉ ≤ n0 := Int.ceil_le.2 (by simp only [hcut] at hc; linarith)
      omega
    · intro hc
      have : n0 < ⌈2 * t - b - 1 / 2⌉ := by
        rw [Int.lt_ceil]; simp only [hcut] at hc; linarith
      omega
  have hσlow : ∀ t ∈ L, t ≤ cut → σ t = 2 * t - n0 := fun t ht hc => by
    simp only [hσ]; rw [(hceil t ht).1 hc]
  have hσhigh : ∀ t ∈ L, cut < t → σ t = 2 * t - n0 - 1 := fun t ht hc => by
    simp only [hσ]; rw [(hceil t ht).2 hc]; push_cast; ring
  -- `σ t` is the only lift of `2t` in the window
  have huniq : ∀ t ∈ L, ∀ t' ∈ L, (∃ m : ℤ, t' = 2 * t + m) → t' = σ t := by
    intro t ht t' ht' ⟨m, hm⟩
    obtain ⟨hw', -⟩ := (hmemL t').1 ht'
    have : ⌈2 * t - b - 1 / 2⌉ = -m := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith [hw'.1, hw'.2]
    simp only [hσ]; rw [this]; push_cast; linarith
  have hmap : ∀ t ∈ L, σ t ∈ L := by
    intro t ht
    obtain ⟨hw, hOn⟩ := (hmemL t).1 ht
    obtain ⟨θ', hθ', k, hk⟩ := hOn.double
    obtain ⟨j, hj⟩ := hb θ' hθ'
    have hOn' : d.OnΘ ((θ' : ℝ) + j) := ⟨θ', hθ', j, rfl⟩
    have hmem : (θ' : ℝ) + j ∈ L := (hmemL _).2 ⟨hj, hOn'⟩
    have := huniq t ht _ hmem ⟨j - k, by push_cast; linarith⟩
    rw [← this]; exact hmem
  have hmono_low : ∀ u ∈ L, ∀ v ∈ L, u ≤ cut → v ≤ cut → (σ u < σ v ↔ u < v) := by
    intro u hu v hv h1 h2
    rw [hσlow u hu h1, hσlow v hv h2]; constructor <;> intro h <;> linarith
  have hmono_high : ∀ u ∈ L, ∀ v ∈ L, cut < u → cut < v → (σ u < σ v ↔ u < v) := by
    intro u hu v hv h1 h2
    rw [hσhigh u hu h1, hσhigh v hv h2]; constructor <;> intro h <;> linarith
  have hcross : ∀ u ∈ L, ∀ v ∈ L, u ≤ cut → cut < v → σ v < σ u := by
    intro u hu v hv h1 h2
    obtain ⟨hwu, hOnu⟩ := (hmemL u).1 hu
    obtain ⟨hwv, hOnv⟩ := (hmemL v).1 hv
    rw [hσlow u hu h1, hσhigh v hv h2]
    by_contra hge
    push Not at hge
    have heq : v = u + 1 / 2 := by linarith [hwu.1, hwu.2, hwv.1, hwv.2]
    obtain ⟨θ, hθ, k, hk⟩ := hOnu
    obtain ⟨θ', hθ', k', hk'⟩ := hOnv
    exact hna θ hθ θ' hθ' (k - k') (by push_cast; linarith)
  refine ⟨b, L, hmemL, fun θ hθ => ?_, fun t ht => ⟨σ t, hmap t ht, -⌈2 * t - b - 1 / 2⌉, by
    simp only [hσ]; push_cast; ring⟩, cut, (L.filter (cut < ·)).card, fun t ht t' ht' hm => ?_⟩
  · obtain ⟨k, hk⟩ := hb θ hθ
    exact ⟨k, (hmemL _).2 ⟨hk, θ, hθ, k, rfl⟩⟩
  rw [huniq t ht t' ht' hm]
  exact rank_rotation hmap hmono_low hmono_high hcross ht

end

end MLC.Quadratic

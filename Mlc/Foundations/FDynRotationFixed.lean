import Mlc.Foundations.FDynRotationIter
import Mlc.Foundations.FDynPuzzleSimple
import Mlc.Foundations.FDynPreperiodicLanding

/-!
# A fixed ray at `α` forces all rays at `α` to be fixed

Doubling acts on the ranks of the rays at `α` as a rotation by `p` (mod `#L`, `doubling_rotates_ranks`). A ray of
angle `0` (mod `1`) is fixed, so the rotation is trivial, and every angle of `Θ` is fixed by doubling, i.e. an
integer.

* `RayData.no_antipodal`: for `c ∈ M` and `α ≠ 0` no two angles of `Θ` are antipodal (`ψ` is odd, so the rays
  `θ` and `θ + 1/2` land at `α` and `-α`).
* `RayData.integer_of_integer`: if `0` is in the domain of depth `1`, there is no antipodal pair and one angle of
  `Θ` is an integer, then all are.
* `dynRay_periodic_landing_integer`: for `c ∈ M`, if the ray `0` of `f_c` lands at `α ≠ 0`, `α ≠ c`, then a
  periodic ray of rational angle `φ` landing at `α` has `φ ∈ ℤ`.

By hand: this is the classical fact that all rays landing at a periodic point have the same period (Goldberg-Milnor),
in its simplest instance (one fixed ray), obtained from the half circle of `critical_sector_half_circle`. No
improvement on the literature.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- **No antipodal pair at `α ≠ 0`.** The rays `θ` and `θ + 1/2` are opposite (`ψ` is odd), so they land at
`α` and `-α`. -/
theorem RayData.no_antipodal (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (d : RayData c ψ)
    (hα : d.α ≠ 0) : ∀ θ ∈ d.Θ, ∀ θ' ∈ d.Θ, ∀ k : ℤ, (θ' : ℝ) ≠ θ + 1 / 2 + k := by
  intro θ hθ θ' hθ' k heq
  have h2 : Tendsto (extRay ψ (θ' : ℝ)) (𝓝[>] 0) (𝓝 (-d.α)) := by
    refine (d.land θ hθ).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    show -extRay ψ (θ : ℝ) s = extRay ψ (θ' : ℝ) s
    rw [heq, extRay_add_int, h.extRay_add_half hc _ hs]
  have := tendsto_nhds_unique (d.land θ' hθ') h2
  exact hα (by linear_combination this / 2)

/-- **One integer angle at `α` makes all angles at `α` integers.** The integer angle is fixed by doubling, so
the rotation of the ranks is trivial and doubling fixes every lift in the window. -/
theorem RayData.integer_of_integer (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1)
    (hna : ∀ θ ∈ d.Θ, ∀ θ' ∈ d.Θ, ∀ k : ℤ, (θ' : ℝ) ≠ θ + 1 / 2 + k) {θ₀ : ℚ} (hθ₀ : θ₀ ∈ d.Θ)
    (hint : ∃ n : ℤ, (θ₀ : ℝ) = n) : ∀ θ ∈ d.Θ, ∃ n : ℤ, (θ : ℝ) = n := by
  obtain ⟨b, L, -, hlift, hcl, cut, p, hrot⟩ := doubling_rotates_ranks h d hρ h0 hna
  have hrank_lt : ∀ t ∈ L, rank L t < L.card := fun t ht =>
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t, ht, lt_irrefl t⟩)
  have hrank_mono : ∀ u ∈ L, ∀ v, u < v → rank L u < rank L v := by
    intro u hu v huv
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨u, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans huv⟩
    · simp [Finset.mem_filter, hu, huv]
    · simp
  have hinj : ∀ u ∈ L, ∀ v ∈ L, rank L u = rank L v → u = v := by
    intro u hu v hv he
    rcases lt_trichotomy u v with h' | h' | h'
    · exact absurd he (hrank_mono u hu v h').ne
    · exact h'
    · exact absurd he.symm (hrank_mono v hv u h').ne
  obtain ⟨k₀, hk₀⟩ := hlift θ₀ hθ₀
  obtain ⟨n₀, hn₀⟩ := hint
  have hp := hrot _ hk₀ _ hk₀ ⟨-(n₀ + k₀), by rw [hn₀]; push_cast; ring⟩
  have hp' : p = 0 ∨ p = L.card := by split_ifs at hp <;> omega
  intro θ hθ
  obtain ⟨k, hk⟩ := hlift θ hθ
  obtain ⟨t', ht', m, hm⟩ := hcl _ hk
  have hr := hrot _ hk t' ht' ⟨m, hm⟩
  have h1 := hrank_lt _ hk
  have h2 := hrank_lt t' ht'
  have he : rank L t' = rank L ((θ : ℝ) + k) := by split_ifs at hr <;> omega
  have := hinj t' ht' _ hk he
  exact ⟨-m - k, by push_cast; linarith⟩

/-- The dynamical ray `γ_c(ϑ, ·)` as `s → 1⁺` lands where `extRay (ψ_c) ϑ` does as `s → 0⁺`. -/
lemma tendsto_extRay_of_dynRay {ϑ : ℝ} {z : ℂ}
    (h : Tendsto (fun s : ℝ => dynRay c ϑ s) (𝓝[>] 1) (𝓝 z)) :
    Tendsto (extRay (psiU c) ϑ) (𝓝[>] 0) (𝓝 z) := by
  have hexp : Tendsto Real.exp (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_exp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [Real.exp_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.one_lt_exp_iff.2 hs
  refine (h.comp hexp).congr' (Eventually.of_forall fun s => ?_)
  exact (extRay_eq_dynRay c ϑ s).symm

/-- **A periodic ray landing at the landing point of the ray `0` has an integer angle.** For `c ∈ M`, if the ray
`0` of `f_c` lands at `α ≠ 0` with `α ≠ c`, and the ray of rational angle `φ`, `2^p φ ≡ φ`, lands at `α`, then
`φ ∈ ℤ`. -/
theorem dynRay_periodic_landing_integer (hc : c ∈ MandelbrotSet) {α : ℂ} (hα : α ≠ 0) (hcα : c ≠ α)
    (h0 : Tendsto (fun s : ℝ => dynRay c 0 s) (𝓝[>] 1) (𝓝 α)) {φ : ℚ} {p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ p * φ = φ + m) (hφ : Tendsto (fun s : ℝ => dynRay c φ s) (𝓝[>] 1) (𝓝 α)) :
    ∃ n : ℤ, (φ : ℝ) = n := by
  classical
  have h := isInvBottcher_psiU hc
  have hfix : fc c α = α := by
    have := iterate_landing hc 1 h0 (by simpa using h0)
    simpa using this
  -- every ray of the cycle of `φ` lands at `α`
  have hcyc : ∀ j : ℕ, Tendsto (fun s : ℝ => dynRay c (2 ^ j * φ) s) (𝓝[>] 1) (𝓝 α) := by
    intro j
    obtain ⟨z, hz, -⟩ := dynRay_lands_periodic hc hp (ϑ := 2 ^ j * (φ : ℝ)) (m := 2 ^ j * m)
      (by push_cast; rw [mul_left_comm, hm]; ring)
    have := iterate_landing hc j hφ hz
    rw [Function.iterate_fixed hfix] at this
    rwa [← this] at hz
  let d : RayData c (psiU c) :=
    { α := α
      fixed := hfix
      Θ := insert 0 ((Finset.range p).image fun j => (2 : ℚ) ^ j * φ)
      nonempty := Finset.insert_nonempty _ _
      land := by
        intro θ hθ
        rcases Finset.mem_insert.1 hθ with rfl | hθ
        · simpa using tendsto_extRay_of_dynRay h0
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hθ
          push_cast
          exact tendsto_extRay_of_dynRay (hcyc j)
      doubling := by
        intro θ hθ
        rcases Finset.mem_insert.1 hθ with rfl | hθ
        · exact ⟨0, Finset.mem_insert_self _ _, 0, by simp⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hθ
          rw [Finset.mem_range] at hj
          rcases Nat.lt_or_ge (j + 1) p with hj1 | hj1
          · refine ⟨2 ^ (j + 1) * φ, Finset.mem_insert_of_mem
              (Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2 hj1, rfl⟩), 0, ?_⟩
            push_cast; ring
          · have hjp : j + 1 = p := by omega
            refine ⟨φ, Finset.mem_insert_of_mem
              (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩), -m, ?_⟩
            push_cast
            rw [← hjp] at hm
            rw [pow_succ] at hm
            linarith }
  have hρ : (0 : ℝ) < 1 := one_pos
  have hcK : c ∈ K c := by
    have := fc_mem_K_iff.2 (zero_mem_K hc)
    simpa [fc] using this
  have hd0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1 := by
    refine PuzzleBase.mem_domain_of_mem_K _ (zero_mem_K hc) ?_
    simp only [Function.iterate_one, fc, zero_pow two_ne_zero, zero_add]
    rintro (hα' | hray)
    · exact hcα hα'
    · simp only [mem_iUnion] at hray
      obtain ⟨θ, hθ, s, hs, hsc⟩ := hray
      have hG := d.green_rayG h hθ hs
      rw [hsc, (green_function_eq_zero_iff_mem_K c c).2 hcK] at hG
      rw [← hG, rayG_zero] at hsc
      exact hcα hsc.symm
  have hna := d.no_antipodal h hc hα
  have := d.integer_of_integer h hρ hd0 hna (θ₀ := 0) (Finset.mem_insert_self _ _) ⟨0, by simp⟩ φ
    (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩))
  exact this

end

end MLC.Quadratic

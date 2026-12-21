import Mlc.Foundations.FDynRotationFixed

/-!
# A ray of period `q` at `α` forces period `q` on all periodic rays at `α`

Doubling acts on the ranks of the rays at `α` as a rotation (`doubling_rotates_ranks_iter`). If one angle of `Θ`
is fixed by the `q`-th doubling, the `q`-th power of the rotation is trivial, so the `q`-th doubling fixes every
angle of `Θ` (mod `1`).

* `RayData.OnΘ.pow_mul`: `Θ` mod `1` is closed under the `n`-th doubling.
* `RayData.period_of_period`: if `0` is in the domain of depth `1`, there is no antipodal pair and one angle of
  `Θ` satisfies `2^q θ₀ ≡ θ₀`, then so do all angles of `Θ`.
* `dynRay_periodic_landing_period`: for `c ∈ M` and a fixed point `α ≠ 0`, `α ≠ c`, if a ray of rational angle
  `θ₀` with `2^q θ₀ ≡ θ₀` lands at `α`, then every periodic ray of rational angle `φ` landing at `α` has
  `2^q φ ≡ φ`.

The case `q = 1`, `θ₀ = 0` is `dynRay_periodic_landing_integer`.

By hand: the classical fact that all rays landing at a periodic point have the same period (Goldberg-Milnor), at a
fixed point, from the half circle of `critical_sector_half_circle`. No improvement on the literature.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- `Θ` mod `1` is closed under the `n`-th doubling. -/
lemma RayData.OnΘ.pow_mul {d : RayData c ψ} {x : ℝ} (hx : d.OnΘ x) (n : ℕ) : d.OnΘ (2 ^ n * x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := ih.double
    rwa [show (2 : ℝ) * (2 ^ n * x) = 2 ^ (n + 1) * x by ring] at this

lemma rank_lt_card {L : Finset ℝ} {t : ℝ} (ht : t ∈ L) : rank L t < L.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t, ht, lt_irrefl t⟩)

lemma rank_injOn {L : Finset ℝ} {u v : ℝ} (hu : u ∈ L) (hv : v ∈ L) (he : rank L u = rank L v) :
    u = v := by
  have hmono : ∀ u ∈ L, ∀ v, u < v → rank L u < rank L v := by
    intro u hu v huv
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨u, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans huv⟩
    · simp [Finset.mem_filter, hu, huv]
    · simp
  rcases lt_trichotomy u v with h' | h' | h'
  · exact absurd he (hmono u hu v h').ne
  · exact h'
  · exact absurd he.symm (hmono v hv u h').ne

/-- **One angle at `α` fixed by the `q`-th doubling makes all angles at `α` fixed by it.** -/
theorem RayData.period_of_period (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain 1)
    (hna : ∀ θ ∈ d.Θ, ∀ θ' ∈ d.Θ, ∀ k : ℤ, (θ' : ℝ) ≠ θ + 1 / 2 + k) {θ₀ : ℚ} (hθ₀ : θ₀ ∈ d.Θ) {q : ℕ}
    (hq : ∃ n : ℤ, (2 : ℝ) ^ q * θ₀ = θ₀ + n) : ∀ θ ∈ d.Θ, ∃ n : ℤ, (2 : ℝ) ^ q * θ = θ + n := by
  obtain ⟨b, L, hmem, hlift, p, hit⟩ := doubling_rotates_ranks_iter h d hρ h0 hna
  obtain ⟨k₀, hk₀⟩ := hlift θ₀ hθ₀
  obtain ⟨n₀, hn₀⟩ := hq
  have hz : q * p ≡ 0 [MOD L.card] := by
    have := hit q _ hk₀ _ hk₀ ⟨k₀ - n₀ - 2 ^ q * k₀, by push_cast; linear_combination -hn₀⟩
    have h' : rank L ((θ₀ : ℝ) + k₀) + q * p ≡ rank L ((θ₀ : ℝ) + k₀) + 0 [MOD L.card] := by
      simpa using this.symm
    exact Nat.ModEq.add_left_cancel' _ h'
  intro θ hθ
  obtain ⟨k, hk⟩ := hlift θ hθ
  have hOn : d.OnΘ (2 ^ q * ((θ : ℝ) + k)) := ((hmem _).1 hk).2.pow_mul q
  obtain ⟨θ', hθ', k', hk'⟩ := hOn
  obtain ⟨k'', hk''⟩ := hlift θ' hθ'
  have hr := hit q _ hk _ hk'' ⟨k'' - k', by push_cast; linarith⟩
  have he : rank L ((θ' : ℝ) + k'') = rank L ((θ : ℝ) + k) := by
    have h2 : rank L ((θ' : ℝ) + k'') ≡ rank L ((θ : ℝ) + k) [MOD L.card] := by
      have := hr.trans (Nat.ModEq.add_left _ hz)
      simpa using this
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt (rank_lt_card hk''), Nat.mod_eq_of_lt (rank_lt_card hk)] at h2
  have := rank_injOn hk'' hk he
  exact ⟨k - 2 ^ q * k - (k'' - k'), by push_cast; linarith⟩

/-- Every ray of the cycle of a periodic ray landing at a fixed point lands there. -/
lemma dynRay_cycle_lands (hc : c ∈ MandelbrotSet) {α : ℂ} (hfix : fc c α = α) {φ : ℚ} {p : ℕ} (hp : 1 ≤ p)
    {m : ℤ} (hm : (2 : ℝ) ^ p * φ = φ + m) (hφ : Tendsto (fun s : ℝ => dynRay c φ s) (𝓝[>] 1) (𝓝 α))
    (j : ℕ) : Tendsto (fun s : ℝ => dynRay c (2 ^ j * φ) s) (𝓝[>] 1) (𝓝 α) := by
  obtain ⟨z, hz, -⟩ := dynRay_lands_periodic hc hp (ϑ := 2 ^ j * (φ : ℝ)) (m := 2 ^ j * m)
    (by push_cast; rw [mul_left_comm, hm]; ring)
  have := iterate_landing hc j hφ hz
  rw [Function.iterate_fixed hfix] at this
  rwa [← this] at hz

/-- The doubling of an angle of the cycle of a periodic angle is in the cycle. -/
lemma cycle_doubling {φ : ℚ} {p : ℕ} (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * φ = φ + m) {θ : ℚ}
    (hθ : θ ∈ (Finset.range p).image fun j => (2 : ℚ) ^ j * φ) :
    ∃ θ' ∈ (Finset.range p).image (fun j => (2 : ℚ) ^ j * φ), ∃ k : ℤ, (θ' : ℝ) = 2 * θ + k := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hθ
  rw [Finset.mem_range] at hj
  rcases Nat.lt_or_ge (j + 1) p with hj1 | hj1
  · refine ⟨2 ^ (j + 1) * φ, Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2 hj1, rfl⟩, 0, ?_⟩
    push_cast; ring
  · have hjp : j + 1 = p := by omega
    refine ⟨φ, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩, -m, ?_⟩
    push_cast
    rw [← hjp, pow_succ] at hm
    linarith

/-- **A periodic ray at a fixed point has the period of the other rays there.** For `c ∈ M` and a fixed point
`α ≠ 0`, `α ≠ c`: if the ray of rational angle `θ₀`, `2^q θ₀ ≡ θ₀`, lands at `α`, and the periodic ray of rational
angle `φ` lands at `α`, then `2^q φ ≡ φ`. -/
theorem dynRay_periodic_landing_period (hc : c ∈ MandelbrotSet) {α : ℂ} (hα : α ≠ 0) (hcα : c ≠ α)
    (hfix : fc c α = α) {θ₀ : ℚ} {q : ℕ} (hq : 1 ≤ q) {n₀ : ℤ} (hn₀ : (2 : ℝ) ^ q * θ₀ = θ₀ + n₀)
    (h₀ : Tendsto (fun s : ℝ => dynRay c θ₀ s) (𝓝[>] 1) (𝓝 α)) {φ : ℚ} {p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ p * φ = φ + m) (hφ : Tendsto (fun s : ℝ => dynRay c φ s) (𝓝[>] 1) (𝓝 α)) :
    ∃ n : ℤ, (2 : ℝ) ^ q * φ = φ + n := by
  classical
  have h := isInvBottcher_psiU hc
  set A := (Finset.range q).image fun j => (2 : ℚ) ^ j * θ₀ with hA
  set B := (Finset.range p).image fun j => (2 : ℚ) ^ j * φ with hB
  have hland : ∀ {ϑ : ℚ} {r : ℕ} (hr : 1 ≤ r) {k : ℤ}, (2 : ℝ) ^ r * ϑ = ϑ + k →
      Tendsto (fun s : ℝ => dynRay c ϑ s) (𝓝[>] 1) (𝓝 α) →
      ∀ θ ∈ (Finset.range r).image (fun j => (2 : ℚ) ^ j * ϑ),
        Tendsto (extRay (psiU c) (θ : ℝ)) (𝓝[>] 0) (𝓝 α) := by
    intro ϑ r hr k hk hl θ hθ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hθ
    push_cast
    exact tendsto_extRay_of_dynRay (dynRay_cycle_lands hc hfix hr hk hl j)
  have hφB : φ ∈ B := Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  let d : RayData c (psiU c) :=
    { α := α
      fixed := hfix
      Θ := A ∪ B
      nonempty := ⟨φ, Finset.mem_union_right _ hφB⟩
      land := by
        intro θ hθ
        rcases Finset.mem_union.1 hθ with hθ | hθ
        · exact hland hq hn₀ h₀ θ hθ
        · exact hland hp hm hφ θ hθ
      doubling := by
        intro θ hθ
        rcases Finset.mem_union.1 hθ with hθ | hθ
        · obtain ⟨θ', hθ', k, hk⟩ := cycle_doubling hq hn₀ hθ
          exact ⟨θ', Finset.mem_union_left _ hθ', k, hk⟩
        · obtain ⟨θ', hθ', k, hk⟩ := cycle_doubling hp hm hθ
          exact ⟨θ', Finset.mem_union_right _ hθ', k, hk⟩ }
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
  have hθ₀ : θ₀ ∈ d.Θ :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩)
  exact d.period_of_period h hρ hd0 (d.no_antipodal h hc hα) hθ₀ ⟨n₀, hn₀⟩ φ
    (Finset.mem_union_right _ hφB)

end

end MLC.Quadratic

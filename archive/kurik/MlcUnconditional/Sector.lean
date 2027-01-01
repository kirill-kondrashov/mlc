import MLC.TnAA

/-!
# A return into one sector of a part of the star

`Dyn.local_fixed` of the external proof (`MLC/StarRotB.lean`, Apache License 2.0): if `u` near a fixed point `y` of `P^n` and `P^n(u)` are in one sector of the star
of *all* rays at `y`, then `P^n` fixes a ray at `y`. Here the star is replaced by any set `Z` that contains the rays `2^{nj} θ₀` at `y`. The puzzle of a finite graph
needs this form, because the graph need not contain all the rays at its points. The proof is the one of the external file with this change.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.StarRot.Dyn

variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ}

/-- **If `u` near `y` and `P^n(u)` lie in one component of the complement of `Z`, and `Z` contains the rays `2^{nj} θ₀` at `y`, then `P^n` fixes a ray at `y`.** -/
theorem local_fixed_of_subset (X : Dyn r K P g) {y : ℂ} {n : ℕ} (hJ : Fib.Janiszewski) (hy : y ∈ K) (hn : P^[n] y = y) (hinj : ∃ U ∈ 𝓝 y, InjOn P^[n] U) {θ₀ : ℝ}
    (hθ₀ : Ld r θ₀ y) (hper : ∃ m : ℕ, 0 < m ∧ ∃ a : ℤ, 2 ^ m * θ₀ - θ₀ = a) {Z : Set ℂ} (hZ : ∀ j : ℕ, ry r y ((2 ^ n) ^ j * θ₀) ⊆ Z) :
    ∃ N ∈ 𝓝 y, ∀ u ∈ N, u ∈ K → u ≠ y → P^[n] u ∈ connectedComponentIn Zᶜ u → ∃ θ, Ld r θ y ∧ ∃ k : ℤ, 2 ^ n * θ = θ + k := by
  obtain ⟨m, hm, a, h1⟩ := hper
  obtain ⟨U, hU, hinj⟩ := hinj
  have hPc : Continuous P^[n] := X.Pc.iterate n
  let q : ℕ → ℝ := fun j => (2 ^ n) ^ j * θ₀
  have qs : ∀ j, q (j + 1) = 2 ^ n * q j := fun j => by simp only [q]; ring
  have ql : ∀ j, Ld r (q j) y := fun j => by
    induction j with
    | zero => simpa [q] using hθ₀
    | succ j ih => rw [qs]; have := X.ld_iter ih n; rwa [hn] at this
  have hp : ∀ j : ℕ, ∃ b : ℤ, (2 ^ m) ^ j * θ₀ = θ₀ + b := fun j => by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨a + 2 ^ m * b, by rw [pow_succ', mul_assoc, hb]; push_cast; linear_combination h1⟩
  -- the orbit of `θ₀` is periodic
  have qm : ∀ j, ∃ b : ℤ, q (j + m) = q j + b := fun j => by
    obtain ⟨b, hb⟩ := hp n
    refine ⟨(2 ^ n) ^ j * b, ?_⟩
    simp only [q]
    rw [pow_add, mul_assoc, ← pow_mul 2 n m, mul_comm n m, pow_mul 2 m n, hb]; push_cast; ring
  let S : Set ℂ := ⋃ j ∈ Finset.range m, ry r y (q j)
  have hS : IsClosed S := isClosed_biUnion_finset fun j _ => X.ry_closed (ql j)
  have hSq : ∀ j, ry r y (q j) ⊆ S := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases lt_or_ge j m with h | h
      · exact subset_biUnion_of_mem (u := fun j => ry r y (q j)) (Finset.mem_coe.2 (Finset.mem_range.2 h))
      · obtain ⟨b, hb⟩ := qm (j - m)
        rw [Nat.sub_add_cancel h] at hb
        rw [hb, X.ry_add]; exact ih _ (by omega)
  have hSs : S ⊆ Z := iUnion₂_subset fun j _ => hZ j
  have hyS : y ∈ S := hSq 0 (Or.inl rfl)
  let G : Set ℂ := P^[n] ⁻¹' S
  have hG : IsClosed G := hS.preimage hPc
  have hSG : ∀ j, ry r y (q j) ⊆ G := fun j => by
    rintro z (rfl | ⟨t, ht, rfl⟩)
    · show P^[n] z ∈ S; rw [hn]; exact hyS
    · show P^[n] (r (q j) t) ∈ S
      rw [X.step_iter n _ _ ht, ← qs]
      have ht' : (0 : ℝ) < t := ht
      exact hSq (j + 1) (Or.inr ⟨2 ^ n * t, show (0 : ℝ) < 2 ^ n * t by positivity, rfl⟩)
  have hSG' : S ⊆ G := iUnion₂_subset fun j _ => hSG j
  let Θ : Set ℝ := {θ | ∃ j, ∃ b : ℤ, θ = q j + b}
  -- near `y` the set `G` consists of rays at `y`
  have hloc : ∀ᶠ h in 𝓝 y, h ∈ G → h ≠ y → ∃ θ ∈ Θ, ∃ t, 0 < t ∧ h = r θ t := by
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range m, r (q (j + (m - 1))) t ∈ U := (Filter.eventually_all_finset _).2 fun j _ => (ql _).eventually hU
    obtain ⟨δ, hδ, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    have hδ' : (0 : ℝ) < δ := hδ
    have h4 : ∀ᶠ h in 𝓝 y, g (P^[n] h) < 2 ^ n * δ := by
      refine ((X.gc.comp hPc).tendsto y).eventually (gt_mem_nhds ?_)
      simp only [Function.comp, hn, X.gK y hy]; positivity
    filter_upwards [hU, h4] with h h5 h6 h7 h8
    obtain ⟨j, hj, h9⟩ := mem_iUnion₂.1 (show P^[n] h ∈ S from h7)
    rcases h9 with h9 | ⟨t, ht, h9⟩
    · exact absurd (hinj h5 (mem_of_mem_nhds hU) (h9.trans hn.symm)) h8
    · have ht' : (0 : ℝ) < t := ht
      rw [← h9, X.gr _ _ ht'] at h6
      have h10 : t / 2 ^ n ∈ Ioo 0 δ := ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
      refine ⟨q (j + (m - 1)), ⟨j + (m - 1), 0, by simp⟩, t / 2 ^ n, h10.1, hinj h5 (h3 h10 j hj) ?_⟩
      obtain ⟨b, hb⟩ := qm j
      rw [X.step_iter n _ _ h10.1, ← qs, show j + (m - 1) + 1 = j + m by omega, hb, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0), X.add _ _ ht', ← h9]
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 hloc
  refine ⟨ball y ρ, ball_mem_nhds y hρ, fun u hu huK huy hcu => ?_⟩
  have huG : u ∉ G := fun h => by obtain ⟨θ, -, t, ht, h3⟩ := h2 u hu h huy; exact X.esc θ t ht (h3 ▸ huK)
  have hΘl : ∀ θ ∈ Θ, Ld r θ y := by rintro _ ⟨j, b, rfl⟩; exact X.ld_add b (ql j)
  have hΘS : ∀ θ ∈ Θ, ry r y θ ⊆ S := by rintro _ ⟨j, b, rfl⟩; rw [X.ry_add]; exact hSq j
  obtain ⟨T, hT⟩ := X.inf (ball y ρ) isBounded_ball
  obtain ⟨θ, hθ, h3⟩ := X.near hG (ρ := ρ) (Θ := Θ) (fun h h3 h4 h5 => h2 h h4 h3 h5) (fun θ hθ t ht => hSG' (hΘS θ hθ (Or.inr ⟨t, ht, rfl⟩))) (θ₀ := θ₀)
    ⟨0, 0, by simp [q]⟩ hθ₀ ⟨max T 1, by positivity, hT _ _ (le_max_left _ _) (by positivity)⟩ hu huG huy
  refine ⟨θ, hΘl θ hθ, ?_⟩
  by_contra! hne
  have hθ' : 2 ^ n * θ ∈ Θ := by
    obtain ⟨j, b, rfl⟩ := hθ
    exact ⟨j + 1, 2 ^ n * b, by rw [qs]; push_cast; ring⟩
  obtain ⟨ε, hε, h4⟩ := X.sep_near hJ (hΘl θ hθ) (hΘl _ hθ') (X.ray_ne hy) hne
  obtain ⟨δ, t, hδ, hδε, ht, h5⟩ := h3 (ε / 2 ^ n) (by positivity)
  have hp1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hstar : u ∈ Zᶜ := by
    by_contra h; rw [connectedComponentIn_eq_empty h] at hcu; exact hcu
  have h6 : |2 ^ n * δ| < ε := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]; rwa [lt_div_iff₀' (by positivity)] at hδε
  have huC : u ∈ connectedComponentIn Gᶜ u := mem_connectedComponentIn huG
  refine h4 δ (2 ^ n * δ) (hδε.trans_le (div_le_self hε.le hp1)) h6 (by have := mul_self_pos.2 hδ; nlinarith [mul_pos (lt_of_lt_of_le one_pos hp1) this]) t (2 ^ n * t) ht (by positivity)
    (connectedComponentIn Gᶜ u ∪ connectedComponentIn Zᶜ u ∪ P^[n] '' connectedComponentIn Gᶜ u)
    (IsPreconnected.union (P^[n] u) (Or.inr hcu) ⟨u, huC, rfl⟩ (IsPreconnected.union u huC (mem_connectedComponentIn hstar) isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn)
      (isPreconnected_connectedComponentIn.image _ hPc.continuousOn))
    (Or.inl (Or.inl h5)) (Or.inr ⟨_, h5, by rw [X.step_iter n _ _ ht]; congr 1; ring⟩) ?_
  have h7 : ry r y θ ∪ ry r y (2 ^ n * θ) ⊆ S := union_subset (hΘS θ hθ) (hΘS _ hθ')
  rintro z ((hz | hz) | ⟨z, hz, rfl⟩) hz'
  · exact connectedComponentIn_subset _ _ hz (hSG' (h7 hz'))
  · exact connectedComponentIn_subset _ _ hz (hSs (h7 hz'))
  · exact connectedComponentIn_subset _ _ hz (h7 hz')

end MLC.StarRot.Dyn

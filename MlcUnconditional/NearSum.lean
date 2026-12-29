import MlcUnconditional.NearIdentity
import MlcUnconditional.JoinInner

/-!
# The identity plus small holomorphic terms with cutoffs

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the map `Θ` in the lemma on markings near a parameter. No code of Kurik, no result of Jaswal.

* `Cutoff A W l`: a smooth function `l` with values in `[0, 1]` and a bounded derivative, `1` on `A`, with support well inside of `W`; `exists_cutoff_of`.
* **`eventually_near_identity`**: if holomorphic functions `u i y` on `W i` tend to `0` uniformly, the maps `z + ∑ l i z * u i y z` are quasiconformal diffeomorphisms near the identity.
-/

open Set Filter Topology Metric Complex

namespace MLC.Qc

/-- A cutoff function for a closed set in an open set. -/
structure Cutoff (A W : Set ℂ) (l : ℂ → ℝ) : Prop where
  isOpen : IsOpen W
  smooth : ContDiff ℝ 1 l
  mem : ∀ z, l z ∈ Icc (0 : ℝ) 1
  one : ∀ z ∈ A, l z = 1
  bound : ∃ L, ∀ z, ‖fderiv ℝ l z‖ ≤ L
  room : ∃ r > 0, ∀ z, l z ≠ 0 → ball z r ⊆ W

lemma Cutoff.zero {A W : Set ℂ} {l : ℂ → ℝ} (h : Cutoff A W l) {z : ℂ} (hz : z ∉ W) : l z = 0 := by
  by_contra h0
  obtain ⟨r, hr, h1⟩ := h.room
  exact hz (h1 z h0 (mem_ball_self hr))

/-- **A cutoff function exists**, if `A` is compact, or if `Wᶜ` is compact and the complement of `A` is bounded. -/
theorem exists_cutoff_of {A W : Set ℂ} (hA : IsClosed A) (hW : IsOpen W) (hAW : A ⊆ W) (hc : IsCompact A ∨ IsCompact Wᶜ ∧ Bornology.IsBounded Aᶜ) : ∃ l : ℂ → ℝ, Cutoff A W l := by
  have hdis : Disjoint A Wᶜ := disjoint_left.2 fun z hz h => h (hAW hz)
  obtain ⟨d, hd, hd'⟩ : ∃ d > 0, Disjoint (thickening d A) (thickening d Wᶜ) := by
    rcases hc with h | ⟨h, -⟩
    · exact hdis.exists_thickenings h hW.isClosed_compl
    · obtain ⟨d, hd, h1⟩ := hdis.symm.exists_thickenings h hA; exact ⟨d, hd, h1.symm⟩
  set r := d / 2 with hr
  have hr0 : 0 < r := by positivity
  have hball : ∀ z ∈ thickening r A, ball z r ⊆ W := fun z hz w hw => by
    by_contra hwW
    obtain ⟨a, ha, h1⟩ := mem_thickening_iff.1 hz
    refine disjoint_left.1 hd' (mem_thickening_iff.2 ⟨a, ha, ?_⟩) (self_subset_thickening hd _ hwW)
    calc dist w a ≤ dist w z + dist z a := dist_triangle _ _ _
      _ < r + r := add_lt_add hw h1
      _ = d := by rw [hr]; ring
  have hb : Bornology.IsBounded (A ∪ (thickening r A)ᶜ)ᶜ := by
    rcases hc with h | ⟨-, h⟩
    · exact h.isBounded.thickening.subset fun z hz => by by_contra h'; exact hz (.inr h')
    · exact h.subset fun z hz h' => hz (.inl h')
  obtain ⟨l, L, -, l1, l2, l3, l4, l5⟩ := exists_plane_cutoff hA isOpen_thickening.isClosed_compl (disjoint_left.2 fun z hz h => h (self_subset_thickening hr0 _ hz)) hb
  exact ⟨l, hW, l1, l2, l3, ⟨L, l5⟩, r, hr0, fun z hz => hball z (by by_contra h; exact hz (l4 z h))⟩

/-- **Near the identity.** -/
theorem eventually_near_identity {X : Type*} {f : Filter X} {ι : Type*} [Fintype ι] {A W : ι → Set ℂ} {l : ι → ℂ → ℝ} (hl : ∀ i, Cutoff (A i) (W i) (l i)) {u : ι → X → ℂ → ℂ}
    (hu : ∀ i, ∀ᶠ y in f, DifferentiableOn ℂ (u i y) (W i)) (h0 : ∀ i, ∀ e > 0, ∀ᶠ y in f, ∀ z ∈ W i, ‖u i y z‖ ≤ e) {e : ℝ} (he : 0 < e) :
    ∀ᶠ y in f, IsDiffeo (fun z => z + ∑ i, (l i z : ℂ) * u i y z) (1 / 3) ∧ ∀ z, ‖∑ i, (l i z : ℂ) * u i y z‖ ≤ e := by
  choose L hL using fun i => (hl i).bound
  choose r hr hrW using fun i => (hl i).room
  have hL0 : ∀ i, 0 ≤ L i := fun i => (norm_nonneg _).trans (hL i 0)
  set n : ℝ := Fintype.card ι + 1 with hn
  have hn0 : 0 < n := by positivity
  set d : ι → ℝ := fun i => min (e / n) (1 / (4 * n * (L i + 2 / r i))) with hd
  have hM : ∀ i, 0 < L i + 2 / r i := fun i => by have := hL0 i; have := hr i; positivity
  have hd0 : ∀ i, 0 < d i := fun i => lt_min (by positivity) (by have := hM i; positivity)
  filter_upwards [eventually_all.2 hu, eventually_all.2 fun i => h0 i (d i) (hd0 i)] with y h1 h2
  have key : ∀ i, ContDiff ℝ 1 (fun z => (l i z : ℂ) * u i y z) ∧ ∀ z, ‖fderiv ℝ (fun z => (l i z : ℂ) * u i y z) z‖ ≤ 1 / (4 * n) := fun i => by
    obtain ⟨a, b⟩ := smooth_term (hl i).smooth (hl i).mem (hL i) (hr i) (hl i).isOpen (hrW i) (h1 i) (hd0 i).le (h2 i)
    refine ⟨a, fun z => (b z).trans ?_⟩
    have := hM i
    calc d i * (L i + 2 / r i) ≤ 1 / (4 * n * (L i + 2 / r i)) * (L i + 2 / r i) := by gcongr; exact min_le_right _ _
      _ = 1 / (4 * n) := by field_simp
  have card : (Fintype.card ι : ℝ) ≤ n := by rw [hn]; linarith
  refine ⟨isDiffeo_of_small (ContDiff.sum fun i _ => (key i).1) fun z => ?_, fun z => ?_⟩
  · have e1 : fderiv ℝ (fun z => ∑ i, (l i z : ℂ) * u i y z) z = ∑ i, fderiv ℝ (fun z => (l i z : ℂ) * u i y z) z :=
      (HasFDerivAt.fun_sum fun i _ => (((key i).1.differentiable one_ne_zero) z).hasFDerivAt).fderiv
    rw [e1]
    calc ‖∑ i, fderiv ℝ (fun z => (l i z : ℂ) * u i y z) z‖ ≤ ∑ _i : ι, 1 / (4 * n) := norm_sum_le_of_le _ fun i _ => (key i).2 z
      _ = Fintype.card ι * (1 / (4 * n)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ n * (1 / (4 * n)) := by gcongr
      _ = 1 / 4 := by field_simp
  · calc ‖∑ i, (l i z : ℂ) * u i y z‖ ≤ ∑ _i : ι, e / n := norm_sum_le_of_le _ fun i _ => by
          by_cases hz : z ∈ W i
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hl i).mem z).1]
            calc l i z * ‖u i y z‖ ≤ 1 * (e / n) := mul_le_mul ((hl i).mem z).2 ((h2 i z hz).trans (min_le_left _ _)) (norm_nonneg _) zero_le_one
              _ = e / n := one_mul _
          · rw [(hl i).zero hz, ofReal_zero, zero_mul, norm_zero]; positivity
      _ = Fintype.card ι * (e / n) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ n * (e / n) := by gcongr
      _ = e := by field_simp

end MLC.Qc

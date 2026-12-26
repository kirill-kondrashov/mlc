import Mlc.Foundations.FWindHurwitz
import Mlc.Foundations.FWindLogLift
import Mlc.Foundations.FWindJordan
import Mlc.Foundations.FRiemMontel
import Mlc.Foundations.FDynPuzzle

/-!
# Inverse branches of `f_c^n` on open sets without simple connectedness, and their limits

* `no_two_limits`: a holomorphic self-map `g` of a connected open set `A` with locally bounded iterates does not attract two points of `A`
  to two different points of the complement (Montel and Hurwitz).
* `windingNumber_eq_zero_of_image`: let `F` be a continuous open map of the plane and `κ` a loop. If `F(p)` is in a connected unbounded
  set that misses `F ∘ κ`, the winding number of `κ` around `p` is `0`: a bounded component `C` of the complement of `κ` that contains `p`
  has an open bounded image, whose frontier is in `F ∘ κ`, so the unbounded set would be in `F(C)`.
* `exists_inverse_branch`: **the branch of `f_c^n`** on a connected open set `A`, with a given value at one point. The hypothesis is that
  for `j < n` the critical value `f_c^j(c)` can be joined to infinity off every loop in `A`. The branch is a chain of `n` square roots.
* `eqOn_of_iterate_eq`: two continuous lifts by `f_c^n` that agree at one point agree on a connected set, if one of them has no precritical
  value.
-/

open Complex Filter Topology Set MLC.Foundations.Wind

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

/-- **A holomorphic self-map does not attract two points to two different points of the complement.** -/
theorem no_two_limits {A : Set ℂ} (hA : IsOpen A) (hAc : IsPreconnected A) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g A) (hgA : MapsTo g A A)
    (hb : MLC.Foundations.Riem.LocallyUniformlyBoundedOn (fun m => g^[m]) A) {x y w w' : ℂ} (hx : x ∈ A) (hy : y ∈ A) (hw : w ∉ A)
    (h1 : Tendsto (fun m => g^[m] x) atTop (𝓝 w)) (h2 : Tendsto (fun m => g^[m] y) atTop (𝓝 w')) : w = w' := by
  have hd : ∀ m, DifferentiableOn ℂ g^[m] A := fun m => by
    induction m with
    | zero => exact differentiableOn_id
    | succ m ih => rw [Function.iterate_succ']; exact hg.comp ih (hgA.iterate m)
  obtain ⟨h, φ, hφ, hlim, -⟩ := MLC.Foundations.Riem.montel hA hd hb
  have hpt : ∀ z ∈ A, Tendsto (fun m => g^[φ m] z) atTop (𝓝 (h z)) := fun z hz => hlim.tendsto_at hz
  have e1 : h x = w := tendsto_nhds_unique (hpt x hx) (h1.comp hφ.tendsto_atTop)
  have e2 : h y = w' := tendsto_nhds_unique (hpt y hy) (h2.comp hφ.tendsto_atTop)
  have hconv : TendstoLocallyUniformlyOn (fun m z => g^[φ m] z - w) (fun z => h z - w) atTop A := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hlim ⊢
    simpa only [dist_sub_right] using hlim
  rcases hurwitz_ne_zero hA hAc (fun m => (hd (φ m)).sub_const w)
    (fun m z hz e => hw (sub_eq_zero.1 e ▸ hgA.iterate (φ m) hz)) hconv with h0 | h0
  · rw [← e2]; exact (sub_eq_zero.1 (h0 y hy)).symm
  · exact absurd (sub_eq_zero.2 e1) (h0 x hx)

/-- **The winding number around a point whose image is joined to infinity off the image of the loop.** -/
theorem windingNumber_eq_zero_of_image {F : ℂ → ℂ} (hFc : Continuous F) (hFo : IsOpenMap F) (κ : C(𝕀, ℂ)) (hloop : κ 0 = κ 1) {E : Set ℂ}
    (hE : IsPreconnected E) (hEb : ¬ Bornology.IsBounded E) (hEκ : ∀ t, F (κ t) ∉ E) {p : ℂ} (hp : F p ∈ E) : windingNumber κ p = 0 := by
  have hO : IsOpen (range κ)ᶜ := (isCompact_range κ.continuous).isClosed.isOpen_compl
  have hpO : p ∈ (range κ)ᶜ := by rintro ⟨t, rfl⟩; exact hEκ t hp
  set C := connectedComponentIn (range κ)ᶜ p with hC
  have hCo : IsOpen C := hO.connectedComponentIn
  by_cases hCb : Bornology.IsBounded C
  · exfalso
    have hcpt : IsCompact (F '' closure C) := hCb.isCompact_closure.image hFc
    have hfr : ∀ z ∈ closure C, z ∉ C → z ∈ range κ := by
      intro z hz hzC
      by_contra hzO
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hz _ hO.connectedComponentIn (mem_connectedComponentIn hzO)
      refine hzC ?_
      rw [hC, connectedComponentIn_eq hq2, ← connectedComponentIn_eq hq1]
      exact mem_connectedComponentIn hzO
    have hcov : E ⊆ F '' C ∪ (F '' closure C)ᶜ := by
      intro y hy
      by_cases h : y ∈ F '' closure C
      · obtain ⟨z, hz, rfl⟩ := h
        by_cases hzC : z ∈ C
        · exact Or.inl ⟨z, hzC, rfl⟩
        · obtain ⟨t, rfl⟩ := hfr z hz hzC
          exact absurd hy (hEκ t)
      · exact Or.inr h
    have hsub : E ⊆ F '' C := hE.subset_left_of_subset_union (hFo _ hCo) hcpt.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono subset_closure)) hcov ⟨_, hp, mem_image_of_mem _ (mem_connectedComponentIn hpO)⟩
    exact hEb (hcpt.isBounded.subset (hsub.trans (image_mono subset_closure)))
  · exact windingNumber_eq_zero_of_not_isBounded κ hloop isPreconnected_connectedComponentIn hCb
      (fun z hz t e => connectedComponentIn_subset _ _ hz ⟨t, e⟩) (mem_connectedComponentIn hpO)

/-- **The branch of `f_c^n` on `A` with the value `y₀` at `x₀`.** -/
theorem exists_inverse_branch {c : ℂ} {A : Set ℂ} (hA : IsOpen A) (hAc : IsConnected A) {x₀ : ℂ} (hx₀ : x₀ ∈ A) (n : ℕ)
    (hE : ∀ j < n, ∀ κ : C(𝕀, ℂ), (∀ t, κ t ∈ A) → ∃ E : Set ℂ, IsPreconnected E ∧ ¬ Bornology.IsBounded E ∧ (fc c)^[j] c ∈ E ∧ ∀ t, κ t ∉ E) :
    ∀ y₀, (fc c)^[n] y₀ = x₀ → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g A ∧ (∀ z ∈ A, (fc c)^[n] (g z) = z) ∧ g x₀ = y₀ := by
  induction n with
  | zero => exact fun y₀ hy => ⟨id, differentiableOn_id, fun z _ => rfl, hy.symm⟩
  | succ n ih =>
    intro y₀ hy
    rw [Function.iterate_succ_apply] at hy
    obtain ⟨h, hd, hfh, hh₀⟩ := ih (fun j hj => hE j (by omega)) _ hy
    have hne : ∀ z ∈ A, h z - c ≠ 0 := by
      intro z hz e
      obtain ⟨E, -, -, h1, h2⟩ := hE n (by omega) (ContinuousMap.const _ z) fun _ => hz
      refine h2 0 ?_
      have := hfh z hz
      rw [sub_eq_zero.1 e] at this
      simpa [← this] using h1
    obtain ⟨L, hLd, hL⟩ := exists_holomorphic_log_of_loops hA hAc (hd.sub_const c) hne fun κ q hκ hl hq => by
      set κ' : C(𝕀, ℂ) := ⟨fun t => h (κ t), hd.continuousOn.comp_continuous κ.continuous hκ⟩ with hκ'
      obtain ⟨E, h1, h2, h3, h4⟩ := hE n (by omega) κ hκ
      have := windingNumber_eq_zero_of_image ((continuous_fc c).iterate n) (isOpenMap_iterate_fc c n) κ'
        (by simp [hκ', hl]) h1 h2 (fun t => by simpa [hκ', hfh _ (hκ t)] using h4 t) h3
      rw [← this]
      exact windingNumber_congr fun t => by rw [hq]; simp [hκ']
    set q : ℂ → ℂ := fun z => Complex.exp (L z / 2) with hq
    have hqd : DifferentiableOn ℂ q A := (hLd.div_const 2).cexp
    have hq2 : ∀ z ∈ A, q z ^ 2 = h z - c := fun z hz => by
      rw [hq, ← Complex.exp_nat_mul, ← hL z hz]
      congr 1; push_cast; ring
    have hq' : ∀ ε : ℂ, ε ^ 2 = 1 → ∀ z ∈ A, (fc c)^[n + 1] (ε * q z) = z := fun ε hε z hz => by
      rw [Function.iterate_succ_apply, fc_eq, mul_pow, hε, one_mul, hq2 z hz, sub_add_cancel, hfh z hz]
    have h0 : y₀ ^ 2 = q x₀ ^ 2 := by rw [hq2 _ hx₀, hh₀, fc_eq]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h0 with e | e
    · exact ⟨fun z => 1 * q z, hqd.const_mul 1, hq' 1 (by norm_num), by simp [e]⟩
    · exact ⟨fun z => -1 * q z, hqd.const_mul (-1), hq' (-1) (by norm_num), by simp [e]⟩

/-- **Uniqueness of lifts by `f_c^n`.** -/
theorem eqOn_of_iterate_eq {c : ℂ} {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) (n : ℕ) :
    ∀ {u v : X → ℂ}, ContinuousOn u S → ContinuousOn v S → (∀ x ∈ S, (fc c)^[n] (u x) = (fc c)^[n] (v x)) →
      (∀ x ∈ S, ∀ j < n, (fc c)^[j] (v x) ≠ 0) → ∀ {y : X}, y ∈ S → u y = v y → EqOn u v S := by
  induction n with
  | zero => exact fun _ _ h _ _ _ _ x hx => h x hx
  | succ n ih =>
    intro u v hu hv h h0 y hy e
    have h1 : EqOn (fun x => fc c (u x)) (fun x => fc c (v x)) S :=
      ih ((continuous_fc c).comp_continuousOn hu) ((continuous_fc c).comp_continuousOn hv) (fun x hx => by simpa using h x hx)
        (fun x hx j hj => by simpa using h0 x hx (j + 1) (by omega)) hy (by simp only [e])
    exact hS.eq_of_sq_eq hu hv (fun x hx => by
      have := h1 hx
      simp only [fc_eq, add_left_inj] at this
      simpa using this) (fun hx => h0 _ hx 0 (by omega)) hy e

end MLC.Quadratic

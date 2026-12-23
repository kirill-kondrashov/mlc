import Mlc.Research.GoodParameters

/-!
# One cell is enough

Let `ζ` be a marked point of `f_c`, `h = f_c^M` with `h(ζ) = ζ`, and let `h` map an open set `V ∋ ζ` bijectively, without critical point,
onto a connected open set `U ⊇ V`. If the region of **one** cell `S` at `ζ` is inside `U`, there are cells at `ζ` in every neighbourhood
of `ζ` (`TrivialFibre.of_cell`).

* `tendstoUniformlyOn_iterate`: the iterates of the inverse branch `G : U → V` converge to `ζ` uniformly on compact sets.
* `Cell.pull_self`: the pull-back of a cell at `ζ` by a branch that fixes `ζ` is again a cell at `ζ`, with the same sectors.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- Pointwise convergence of the iterates to an attracting fixed point is uniform on compact sets. -/
theorem uniform_iterate_of_attracting {G : ℂ → ℂ} {U X : Set ℂ} {β m : ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hGd : DifferentiableOn ℂ G U) (hGU : MapsTo G U U)
    (hb : ∀ w ∈ U, ∃ r > 0, ∃ R : ℝ, ball w r ⊆ U ∧ ∀ k, ∀ v ∈ ball w r, ‖G^[k] v‖ ≤ R) (hβU : β ∈ U) (hGβ : G β = β)
    (hdG : HasDerivAt G m β) (hm : ‖m‖ < 1) (hX : IsCompact X) (hXU : X ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ X, G^[k] x ∈ ball β ε := by
  have hpt := tendsto_iterate_of_attracting hUo hUc hGd hGU hb hβU hGβ hdG hm
  refine hX.induction_on (p := fun Y => ∀ᶠ k in atTop, ∀ x ∈ Y, G^[k] x ∈ ball β ε) (by simp)
    (fun s t hst ht => ht.mono fun k hk x hx => hk x (hst hx))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with k h1 h2 x hx
      exact hx.elim (h1 x) (h2 x)) fun w hw => ?_
  obtain ⟨r, hr, C, hC, -, heq⟩ := equicontinuous_iterate hGd hGU hb (hXU hw)
  refine ⟨ball w (min r (ε / (2 * C))), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), ?_⟩
  filter_upwards [(hpt w (hXU hw)).eventually (ball_mem_nhds β (half_pos hε))] with k hk x hx
  have h1 := heq k x (ball_subset_ball (min_le_left _ _) hx)
  have h2 : C * dist x w < ε / 2 := by
    have := lt_of_lt_of_le (mem_ball.1 hx) (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  rw [mem_ball]
  linarith [dist_triangle (G^[k] x) (G^[k] w) β]

/-- **The pull-back of a cell at `ζ` by a branch that fixes `ζ`.** -/
theorem Cell.pull_self {p n : ℕ} {Z : ℕ → ℂ} {ζ : ℂ} {S : Finset PairData} (C : Cell c p n Z ζ S) (hc : c ∈ MandelbrotSet) {N : ℕ}
    {G : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hSO : cellRegion c S ⊆ O) (hGc : ContinuousOn G O)
    (hG : ∀ u ∈ O, (fc c)^[p * N] (G u) = u) (hGd : ∀ u ∈ O, deriv ((fc c)^[p * N]) (G u) ≠ 0) (hζ : G ζ = ζ) :
    ∃ S', Cell c p n Z ζ S' ∧ cellRegion c S' ⊆ G '' cellRegion c S := by
  classical
  have hper : ∀ {φ : ℝ}, (∃ m : ℤ, (2 : ℝ) ^ p * φ = φ + m) → ∃ m : ℤ, (2 : ℝ) ^ (p * N) * φ = φ + m := fun h => per_iterate h N
  obtain ⟨hland, hord, hreg⟩ := C.pull hc hO hSO hGc hG hGd (lo' := fun d => d.lo) (hi' := fun d => d.hi)
    (fun d hd => ⟨hper (C.good d hd).per_lo, by rw [hζ]; exact C.lo d hd⟩)
    (fun d hd => ⟨hper (C.good d hd).per_hi, by rw [hζ]; exact C.hi d hd⟩)
    (fun d hd => ⟨by linarith [(C.good d hd).lt₁, (C.good d hd).lt₂, (C.good d hd).lt₃], (C.good d hd).le⟩)
    (a := pullA (fun d => d.lo) (p * N)) (b := pullB (fun d => d.hi) (p * N)) (fun _ => rfl) (fun _ => rfl)
  let e : PairData → PairData := fun d =>
    ⟨d.lo, pullA (fun d => d.lo) (p * N) d, pullB (fun d => d.hi) (p * N) d, d.hi, d.m + p * N, d.i⟩
  have hvO : ∀ d ∈ S, lp c d.A ∈ O := fun d hd => hSO (C.landing_mem hc hd)
  have h2 : (2 : ℝ) ^ (p * N) ≠ 0 := by positivity
  have aux : ∀ {φ x : ℝ} {k : ℕ}, (∃ m : ℤ, (2 : ℝ) ^ p * φ = φ + m) → (∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * x) = 2 ^ k * x + m) →
      ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ (k + p * N) * (φ + (x - φ) / 2 ^ (p * N))) = 2 ^ (k + p * N) * (φ + (x - φ) / 2 ^ (p * N)) + m := by
    rintro φ x k hφ ⟨m, hm⟩
    obtain ⟨m', hm'⟩ := per_iterate hφ N
    have e1 : (2 : ℝ) ^ (k + p * N) * (φ + (x - φ) / 2 ^ (p * N)) = 2 ^ k * x + ((2 ^ k * m' : ℤ) : ℝ) := by
      rw [pow_add, mul_assoc, mul_add ((2 : ℝ) ^ (p * N)), mul_div_cancel₀ _ h2, hm']; push_cast; ring
    refine ⟨m + (2 ^ p - 1) * (2 ^ k * m'), ?_⟩
    rw [e1, mul_add, hm]; push_cast; ring
  refine ⟨S.image e, ⟨C.nonempty.image e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    have g := C.good d hd
    obtain ⟨p1, p2, p3⟩ := hord d hd
    exact ⟨p1, p2, p3, g.le, g.per_lo, g.per_hi, aux g.per_lo g.per_A, aux g.per_hi g.per_B⟩
  · intro d₁ h₁ d₂ h₂ m hm1 hm2
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h₂
    obtain ⟨e1, e2⟩ := C.disj d hd f hf m hm1 hm2
    exact ⟨by rw [e1], e2⟩
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    exact C.lo d hd
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    exact C.hi d hd
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    show Lands c (pullA _ (p * N) d) (lp c (pullA _ (p * N) d)) ∧ Lands c (pullB _ (p * N) d) (lp c (pullA _ (p * N) d))
    rw [(hland d hd).1.lp_eq]; exact hland d hd
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    show lp c (pullA _ (p * N) d) ≠ ζ
    rw [(hland d hd).1.lp_eq]
    intro e1
    have h1 := hG _ (hvO d hd)
    rw [e1] at h1
    have h3 := hG _ (hSO (C.center_mem hc))
    rw [hζ] at h3
    exact C.ne d hd (h1.symm.trans h3)
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    obtain ⟨f1, f2, f3⟩ := C.falls d hd
    refine ⟨f1, ?_, ?_⟩
    · show (fc c)^[d.m + p * N] (lp c (pullA _ (p * N) d)) = _
      rw [(hland d hd).1.lp_eq, Function.iterate_add_apply, hG _ (hvO d hd)]; exact f2
    · show deriv ((fc c)^[d.m + p * N]) (lp c (pullA _ (p * N) d)) ≠ 0
      rw [(hland d hd).1.lp_eq]
      intro h0
      obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
      rcases lt_or_ge j (p * N) with hjn | hjn
      · exact hGd _ (hvO d hd) ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨j, hjn, h0⟩)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjn
        rw [add_comm, Function.iterate_add_apply, hG _ (hvO d hd)] at h0
        exact f3 ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨i, by omega, h0⟩)
  · intro x hx
    have hx' := mem_regionK.1 hx
    refine hreg (mem_regionK.2 ⟨hx'.1, fun d hd hs => hx'.2 (e d) (Finset.mem_image_of_mem e hd) ?_⟩)
    show PtSide (psiU c) (pullA _ (p * N) d) (pullB _ (p * N) d) (lp c (pullA _ (p * N) d)) x
    rw [(hland d hd).1.lp_eq]; exact hs

/-- **The inverse branch of an expanding iterate.** Let `f_c^M` map the open set `V` bijectively and without critical point onto the open
set `U ⊇ V`, with a repelling fixed point `ζ ∈ V`. The inverse branch `G : U → V` has locally bounded iterates and attracts at `ζ`. -/
theorem exists_branch_iterate {M : ℕ} {V U : Set ℂ} {ζ : ℂ} (hVo : IsOpen V) (hUo : IsOpen U) (hVU : V ⊆ U)
    (hinj : InjOn ((fc c)^[M]) V) (himg : (fc c)^[M] '' V = U) (hcrit : ∀ w ∈ V, deriv ((fc c)^[M]) w ≠ 0) (hζV : ζ ∈ V)
    (hfix : (fc c)^[M] ζ = ζ) (hrep : 1 < ‖deriv ((fc c)^[M]) ζ‖) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ MapsTo G U U ∧ (∀ w ∈ U, G w ∈ V ∧ (fc c)^[M] (G w) = w) ∧
      (∀ w ∈ V, G ((fc c)^[M] w) = w) ∧ (∀ k, ∀ u ∈ U, (fc c)^[M * k] (G^[k] u) = u) ∧
      (∀ w ∈ U, ∃ r > 0, ∃ R : ℝ, ball w r ⊆ U ∧ ∀ k, ∀ v ∈ ball w r, ‖G^[k] v‖ ≤ R) ∧
      ∃ m : ℂ, HasDerivAt G m ζ ∧ ‖m‖ < 1 := by
  have hh := differentiable_iterate_fc c M
  obtain ⟨G, hGd, hG, hleft⟩ := exists_differentiable_inverse hh hVo hUo hinj himg hcrit
  have hGU : MapsTo G U U := fun w hw => hVU (hG w hw).1
  have hkU : ∀ k, MapsTo G^[k] U U := fun k => hGU.iterate k
  have hsec : ∀ k, ∀ u ∈ U, (fc c)^[M * k] (G^[k] u) = u := by
    intro k
    induction k with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply', mul_add, mul_one, Function.iterate_add_apply, (hG _ (hkU k hu)).2, ih u hu]
  have hζU := hVU hζV
  have hGζ : G ζ = ζ := by have := hleft ζ hζV; rwa [hfix] at this
  -- the iterates of the branch are locally bounded, by the potential
  have hgreen : ∀ k, ∀ w ∈ U, green_function c (G^[k] w) ≤ green_function c w := by
    intro k w hw
    have key : ∀ n x, green_function c ((fc c)^[n] x) = 2 ^ n * green_function c x := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih => intro x; rw [Function.iterate_succ_apply, ih, PuzzleBase.green_fc, pow_succ]; ring
    have h1 := key (M * k) (G^[k] w)
    rw [hsec k w hw] at h1
    have h2 : (1 : ℝ) ≤ 2 ^ (M * k) := one_le_pow₀ (by norm_num)
    nlinarith [green_function_nonneg c (G^[k] w)]
  have hb : ∀ w ∈ U, ∃ r > 0, ∃ R : ℝ, ball w r ⊆ U ∧ ∀ k, ∀ v ∈ ball w r, ‖G^[k] v‖ ≤ R := by
    intro w hw
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.isOpen_iff.1 hUo w hw
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.isOpen_iff.1
      (isOpen_lt (continuous_green_function c) (continuous_const (y := green_function c w + 1))) w
      (by show green_function c w < green_function c w + 1; linarith)
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, _, (ball_subset_ball (min_le_left _ _)).trans h₁, fun k v hv =>
      norm_le_of_green_le c ((hgreen k v (h₁ (ball_subset_ball (min_le_left _ _) hv))).trans
        (le_of_lt (h₂ (ball_subset_ball (min_le_right _ _) hv))))⟩
  have hdG : HasDerivAt G (deriv ((fc c)^[M]) ζ)⁻¹ ζ := by
    have hd : HasDerivAt ((fc c)^[M]) (deriv ((fc c)^[M]) ζ) (G ζ) := by rw [hGζ]; exact (hh ζ).hasDerivAt
    exact hd.of_local_left_inverse (hGd.continuousOn.continuousAt (hUo.mem_nhds hζU)) (hcrit ζ hζV)
      (by filter_upwards [hUo.mem_nhds hζU] with v hv using (hG v hv).2)
  exact ⟨G, hGd, hGU, hG, hleft, hsec, hb, _, hdG, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hrep⟩

/-- Two fixed points of `f_c^M` in `V` are equal, if one of them repels. -/
theorem eq_of_fixed_of_branch {M : ℕ} {V U : Set ℂ} {ζ y : ℂ} (hVo : IsOpen V) (hUo : IsOpen U) (hUc : IsPreconnected U) (hVU : V ⊆ U)
    (hinj : InjOn ((fc c)^[M]) V) (himg : (fc c)^[M] '' V = U) (hcrit : ∀ w ∈ V, deriv ((fc c)^[M]) w ≠ 0) (hζV : ζ ∈ V)
    (hfix : (fc c)^[M] ζ = ζ) (hrep : 1 < ‖deriv ((fc c)^[M]) ζ‖) (hy : y ∈ V) (hfy : (fc c)^[M] y = y) : y = ζ := by
  obtain ⟨G, hGd, hGU, -, hleft, -, hb, m, hdG, hm⟩ := exists_branch_iterate hVo hUo hVU hinj himg hcrit hζV hfix hrep
  have h1 : G ζ = ζ := by have := hleft ζ hζV; rwa [hfix] at this
  have h2 : G y = y := by have := hleft y hy; rwa [hfy] at this
  have h := tendsto_iterate_of_attracting hUo hUc hGd hGU hb (hVU hζV) h1 hdG hm y (hVU hy)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (Function.iterate_fixed h2 k).symm) h

/-- **One cell is enough.** Let `h = f_c^M`, `M ≥ 1`, map the open set `V` bijectively and without critical point onto the connected open
set `U ⊇ V`, and let the marked point `ζ_i ∈ V` be fixed by `h`. If the region of one cell at `ζ_i` is inside `U`, there are cells in every
neighbourhood of `ζ_i`. -/
theorem TrivialFibre.of_cell {p n i M : ℕ} {η : ℕ → ℝ} (H : Marked c p n η) (hi : i < n) (hM : 1 ≤ M) {S : Finset PairData}
    (C : Cell c p n (fun i => lp c (η i)) (lp c (η i)) S) {V U : Set ℂ} (hVo : IsOpen V) (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hVU : V ⊆ U) (hinj : InjOn ((fc c)^[M]) V) (himg : (fc c)^[M] '' V = U) (hcrit : ∀ w ∈ V, deriv ((fc c)^[M]) w ≠ 0)
    (hζV : lp c (η i) ∈ V) (hfix : (fc c)^[M] (lp c (η i)) = lp c (η i)) (hSU : cellRegion c S ⊆ U) : TrivialFibre c p n η i := by
  have hc := H.mem
  have hp := H.hp
  set ζ := lp c (η i) with hζdef
  -- the multiplier: `|(f^p)'(ζ)| > 1`, so `|h'(ζ)| > 1`
  have hrep : 1 < ‖deriv ((fc c)^[M]) ζ‖ := by
    have hp1 := H.rep i hi
    have hpow : ∀ {F : ℂ → ℂ}, Differentiable ℂ F → F ζ = ζ → ∀ k, deriv F^[k] ζ = deriv F ζ ^ k := by
      intro F hF h k
      exact (HasDerivAt.iterate _ (hF ζ).hasDerivAt h k).deriv
    have e1 := hpow (differentiable_iterate_fc c p) (H.fix hi) M
    have e2 := hpow (differentiable_iterate_fc c M) hfix p
    rw [← Function.iterate_mul] at e1 e2
    rw [mul_comm M p, e1] at e2
    by_contra hcon
    push Not at hcon
    have h3 : 1 < ‖deriv ((fc c)^[p]) ζ ^ M‖ := by rw [norm_pow]; exact one_lt_pow₀ hp1 (by omega)
    rw [e2, norm_pow] at h3
    exact absurd h3 (not_lt.2 (pow_le_one₀ (norm_nonneg _) hcon))
  obtain ⟨G, hGd, hGU, hG, hleft, hsec, hb, m, hdG, hm⟩ := exists_branch_iterate hVo hUo hVU hinj himg hcrit hζV hfix hrep
  have hkU : ∀ k, MapsTo G^[k] U U := fun k => hGU.iterate k
  have hGK : ∀ k, ContinuousOn G^[k] U := by
    intro k
    induction k with
    | zero => exact continuousOn_id
    | succ k ih => rw [Function.iterate_succ']; exact hGd.continuousOn.comp ih (hkU k)
  have hder : ∀ k, ∀ u ∈ U, deriv ((fc c)^[M * k]) (G^[k] u) ≠ 0 := by
    intro k
    induction k with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu h0
      obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
      rw [Function.iterate_succ_apply'] at h0
      obtain ⟨g1, g2⟩ := hG _ (hkU k hu)
      rcases lt_or_ge j M with hjM | hjM
      · exact hcrit _ g1 ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨j, hjM, h0⟩)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjM
        rw [add_comm, Function.iterate_add_apply, g2] at h0
        exact ih u hu ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨i, by rw [mul_add, mul_one] at hj; omega, h0⟩)
  have hζU := hVU hζV
  have hGζ : G ζ = ζ := by have := hleft ζ hζV; rwa [hfix] at this
  have hXc : IsCompact (cellRegion c S) := (filled_julia_set_compact c).diff
    (isOpen_biUnion fun d hd => isOpen_sideSet hc (C.ab d hd).1 (C.ab d hd).2 (C.pair d hd).1 (C.pair d hd).2)
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (uniform_iterate_of_attracting hUo hUc hGd hGU hb hζU hGζ hdG hm hXc hSU hε)
  have e : M * (p * N) = p * (M * N) := by ring
  obtain ⟨S', C', hS'⟩ := C.pull_self hc (N := M * N) hUo hSU (hGK (p * N)) (fun u hu => by rw [← e]; exact hsec _ u hu)
    (fun u hu => by rw [← e]; exact hder _ u hu) (Function.iterate_fixed hGζ _)
  refine ⟨S', C', fun x hx => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hS' hx
  exact hN _ (Nat.le_mul_of_pos_left N hp) u hu

end

end MLC.Quadratic

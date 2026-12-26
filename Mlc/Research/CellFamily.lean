import Mlc.Research.CellStable

/-!
# All the pull-backs of a cell, uniformly in the parameter

Let `ζ₁` be a marked point of `f_{c₁}` with a cell in every neighbourhood of `ζ₁` (`TrivialFibre`), and let `f_{c₁}^k(w₁) = ζ₁` without critical
points. Let `g_c`, `h_c` be the branches of the inverses of `f_c^p` near `ζ₁` and of `f_c^k` near `w₁` (`Branches`).

* `exists_lift`: a periodic ray that lands at `f_c^k(w)` has a preimage that lands at `w`.
* **`Marked.family`**: if the region of a cell `S` is in the domain of the branches, for every `n` the pull-backs of the pairs of `S` by
  `h_c ∘ g_c^n` land together, with angles that do not depend on `c`, and the region that they bound is in the image of `h_c ∘ g_c^n`.
* `TrivialFibre.eventually`: so the property `TrivialFibre` passes from `c₁` to all `c ∈ M` near `c₁`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₁ : ℂ}

/-- A ray of a preperiodic angle that lands at `f_c^k(w)` has a preimage that lands at `w`. -/
theorem exists_lift (hc : c ∈ MandelbrotSet) {p : ℕ} (hp : 1 ≤ p) (k : ℕ) : ∀ {w : ℂ} {φ : ℝ},
    (∃ m : ℤ, (2 : ℝ) ^ p * φ = φ + m) → Lands c φ ((fc c)^[k] w) → ∃ θ : ℝ, (∃ i : ℤ, (2 : ℝ) ^ k * θ = φ + i) ∧ Lands c θ w := by
  induction k with
  | zero => exact fun _ h => ⟨_, ⟨0, by simp⟩, h⟩
  | succ k ih =>
    intro w φ hφ h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨θ, ⟨i, hi⟩, hθ⟩ := ih (w := fc c w) hφ h
    have e : (2 : ℝ) ^ (k + 1) * (θ / 2) = φ + i := by rw [← hi, pow_succ]; ring
    obtain ⟨m, hm⟩ := hφ
    have hl := exists_lands_of_per (N := k + 1) (θ := θ / 2) hc hp ⟨m + (2 ^ p - 1) * i, by rw [e, mul_add, hm]; push_cast; ring⟩
    have hd := tendsto_dynRay_double hc hl
    rw [mul_div_cancel₀ _ (two_ne_zero)] at hd
    rcases fc_eq_fc_iff.1 (tendsto_nhds_unique hd hθ) with e' | e'
    · exact ⟨θ / 2, ⟨i, e⟩, e' ▸ hl⟩
    · refine ⟨θ / 2 + 1 / 2, ⟨i + 2 ^ k, by rw [mul_add, e, pow_succ]; push_cast; ring⟩, ?_⟩
      have := Lands.neg hc hl 0
      rw [e', neg_neg] at this
      exact tendsto_dynRay_add_int 0 (by push_cast; ring) this

/-- The branches of the inverses of `f_c^p` near the marked point `ζ₁` and of `f_c^k` near `w₁`, for `|c - c₁| < δ`. -/
structure Branches (c₁ : ℂ) (p k : ℕ) (ζ₁ w₁ : ℂ) (ϑ : ℝ) (g h : ℂ → ℂ → ℂ) (μ r s ρ δ : ℝ) : Prop where
  hδ : 0 < δ
  hρ : 0 < ρ
  D : ∀ c : ℂ, ‖c - c₁‖ < δ → PerExt c p ζ₁ μ r s (g c) ϑ
  hinj : ∃ μ' > 0, ∀ c : ℂ, ‖c - c₁‖ < δ → ∀ x y : ℂ, ‖x - w₁‖ ≤ ρ → ‖y - w₁‖ ≤ ρ → μ' * ‖x - y‖ ≤ ‖(fc c)^[k] x - (fc c)^[k] y‖
  hinv : ∀ c : ℂ, ‖c - c₁‖ < δ → ∀ y : ℂ, ‖y - ζ₁‖ ≤ r → ‖h c y - w₁‖ < ρ ∧ (fc c)^[k] (h c y) = y
  hcont : ContinuousOn (fun q : ℂ × ℂ => h q.1 q.2) (ball c₁ δ ×ˢ closedBall ζ₁ r)

theorem exists_branches {p n k i₀ : ℕ} {η : ℕ → ℝ} (H : Marked c₁ p n η) (hi₀ : i₀ < n) {w₁ : ℂ} (hw : (fc c₁)^[k] w₁ = lp c₁ (η i₀))
    (hd : deriv ((fc c₁)^[k]) w₁ ≠ 0) : ∃ g h μ r s ρ δ, Branches c₁ p k (lp c₁ (η i₀)) w₁ (η i₀) g h μ r s ρ δ := by
  obtain ⟨μ', hμ', ρ, hρ, δ₁, hδ₁, R, hR, hinj, hinv, hcont⟩ := iterate_local_inverse hd
  rw [hw] at hinv hcont
  obtain ⟨m, hm⟩ := H.per _ hi₀
  obtain ⟨μ, r, s, ρ', δ₂, hδ₂, hrR, HD⟩ := perExt_uniform H.mem H.hp hm hm (H.lands hi₀) (H.lands hi₀) (H.rep _ hi₀) (half_pos hR)
  refine ⟨_, _, μ, r, s, ρ, min δ₁ δ₂, lt_min hδ₁ hδ₂, hρ, fun c hc => (HD c (hc.trans_le (min_le_right _ _))).1,
    ⟨μ', hμ', fun c hc => hinj c (hc.trans_le (min_le_left _ _))⟩,
    fun c hc y hy => hinv c (hc.trans_le (min_le_left _ _)) y (by linarith), hcont.mono ?_⟩
  exact prod_mono (ball_subset_ball (min_le_left _ _)) (closedBall_subset_ball (by linarith))

namespace Branches

variable {p k : ℕ} {ζ₁ w₁ : ℂ} {ϑ : ℝ} {g h : ℂ → ℂ → ℂ} {μ r s ρ δ : ℝ}

/-- The branch `h_c ∘ g_c^n` of the inverse of `f_c^{k + pn}`. -/
def G (g h : ℂ → ℂ → ℂ) (n : ℕ) (c u : ℂ) : ℂ := h c ((g c)^[n] u)

lemma iterate_inv (D : PerExt c p ζ₁ μ r s (g c) ϑ) (n : ℕ) : ∀ {u : ℂ}, ‖u - ζ₁‖ ≤ r → (fc c)^[p * n] ((g c)^[n] u) = u := by
  induction n with
  | zero => exact fun _ => by simp
  | succ n ih =>
    intro u hu
    rw [Function.iterate_succ_apply', mul_add, mul_one, Function.iterate_add_apply, (D.inv _ (D.iterate_mem n hu)).2, ih hu]

/-- A map that expands on a closed ball has no critical point there, the boundary included. -/
lemma deriv_ne_of_expand {F : ℂ → ℂ} (hF : Differentiable ℂ F) {μ r : ℝ} {z u : ℂ} (hμ : 0 < μ) (hr : 0 < r) (hu : ‖u - z‖ ≤ r)
    (h : ∀ x y : ℂ, ‖x - z‖ ≤ r → ‖y - z‖ ≤ r → μ * ‖x - y‖ ≤ ‖F x - F y‖) : deriv F u ≠ 0 := by
  intro h0
  have hd := (hF u).hasDerivAt
  rw [h0, hasDerivAt_iff_isLittleO] at hd
  have h1 := hd.def (half_pos hμ)
  simp only [smul_zero, sub_zero] at h1
  -- points of the open ball accumulate at `u`
  have hcl : u ∈ closure (ball z r \ {u}) := by
    have h2 : u ∈ closure (ball z r) := by rw [closure_ball _ hr.ne']; exact mem_closedBall_iff_norm.2 hu
    by_cases hub : u ∈ ball z r
    · exact mem_closure_iff_nhdsWithin_neBot.2 (by
        have : 𝓝[≠] u ≤ 𝓝[ball z r \ {u}] u := by
          rw [show ball z r \ {u} = ball z r ∩ {u}ᶜ from rfl, inter_comm, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hub))]
        exact NeBot.mono (NormedField.nhdsNE_neBot u) this)
    · rwa [Set.sdiff_singleton_eq_self hub]
  obtain ⟨x, hx, hxb, hxu⟩ := mem_closure_iff_nhds.1 hcl _ h1
  have hpos : 0 < ‖x - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hxu)
  have g := h x u (mem_ball_iff_norm.1 hxb).le hu
  have hx : ‖F x - F u‖ ≤ μ / 2 * ‖x - u‖ := hx
  nlinarith

variable (B : Branches c₁ p k ζ₁ w₁ ϑ g h μ r s ρ δ)
include B

lemma section_G (hc : ‖c - c₁‖ < δ) (n : ℕ) {u : ℂ} (hu : ‖u - ζ₁‖ ≤ r) : (fc c)^[k + p * n] (G g h n c u) = u := by
  rw [add_comm, Function.iterate_add_apply]
  unfold G
  rw [(B.hinv c hc _ ((B.D c hc).iterate_mem n hu)).2, iterate_inv (B.D c hc) n hu]

lemma iterate_G (hc : ‖c - c₁‖ < δ) (n : ℕ) {u : ℂ} (hu : ‖u - ζ₁‖ ≤ r) : (fc c)^[k] (G g h n c u) = (g c)^[n] u :=
  (B.hinv c hc _ ((B.D c hc).iterate_mem n hu)).2

/-- The branch `g_c` maps the closed ball into the open one, up to the points of the open ball. -/
lemma mem_ball_iterate (hc : ‖c - c₁‖ < δ) {z : ℂ} (hz : ‖z - ζ₁‖ < r) (hfz : (fc c)^[p] z = z) : g c z = z := by
  have D := B.D c hc
  obtain ⟨h1, h2⟩ := D.inv z hz.le
  exact iterate_local_inverse_unique (by linarith [D.hμ]) D.exp h1 hz.le (by rw [h2, hfz])

lemma continuousOn_G (hc : ‖c - c₁‖ < δ) (n : ℕ) : ContinuousOn (G g h n c) (ball ζ₁ r) := by
  have D := B.D c hc
  have h1 : ContinuousOn ((g c)^[n]) (closedBall ζ₁ r) := by
    induction n with
    | zero => exact continuousOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact D.cont.comp ih fun u hu => mem_closedBall_iff_norm.2 (D.iterate_mem n (mem_closedBall_iff_norm.1 hu))
  exact B.hcont.comp (f := fun u => (c, (g c)^[n] u)) (continuousOn_const.prodMk (h1.mono ball_subset_closedBall))
    fun u hu => ⟨mem_ball_iff_norm.2 hc, mem_closedBall_iff_norm.2 (D.iterate_mem n (mem_ball_iff_norm.1 hu).le)⟩

lemma deriv_G (hc : ‖c - c₁‖ < δ) (n : ℕ) {u : ℂ} (hu : ‖u - ζ₁‖ ≤ r) : deriv ((fc c)^[k + p * n]) (G g h n c u) ≠ 0 := by
  have D := B.D c hc
  obtain ⟨μ', hμ', hinj⟩ := B.hinj
  have hh := B.hinv c hc _ (D.iterate_mem n hu)
  have key : ∀ j < k + p * n, (fc c)^[j] (G g h n c u) ≠ 0 := by
    -- no critical point of `f^k` at `h`, and none of `f^{pn}` on the way back
    have h1 : ∀ j < k, (fc c)^[j] (G g h n c u) ≠ 0 := fun j hj h0 =>
      deriv_ne_of_expand (differentiable_iterate_fc c k) hμ' B.hρ hh.1.le (hinj c hc)
        ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ k).2 ⟨j, hj, h0⟩)
    have h2 : ∀ n : ℕ, ∀ u : ℂ, ‖u - ζ₁‖ ≤ r → ∀ j < p * n, (fc c)^[j] ((g c)^[n] u) ≠ 0 := by
      intro n
      induction n with
      | zero => intro u _ j hj; simp at hj
      | succ n ih =>
        intro u hu j hj h0
        rcases lt_or_ge j p with hjp | hjp
        · have hx : ‖(g c)^[n + 1] u - ζ₁‖ ≤ r := D.iterate_mem _ hu
          have hd : deriv ((fc c)^[p]) ((g c)^[n + 1] u) = 0 :=
            (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ p).2 ⟨j, hjp, h0⟩
          exact deriv_ne_of_expand (differentiable_iterate_fc c p) (by linarith [D.hμ]) D.hr hx D.exp hd
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjp
          rw [add_comm, Function.iterate_add_apply, Function.iterate_succ_apply', (D.inv _ (D.iterate_mem n hu)).2] at h0
          exact ih u hu i (by rw [mul_add, mul_one] at hj; omega) h0
    intro j hj h0
    rcases lt_or_ge j k with hjk | hjk
    · exact h1 j hjk h0
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
      rw [add_comm, Function.iterate_add_apply, B.iterate_G hc n hu] at h0
      exact h2 n u hu i (by omega) h0
  intro h0
  obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
  exact key j hj h0

end Branches

/-! ## The family -/

lemma per_iterate {p : ℕ} {φ : ℝ} (h : ∃ m : ℤ, (2 : ℝ) ^ p * φ = φ + m) (N : ℕ) : ∃ m : ℤ, (2 : ℝ) ^ (p * N) * φ = φ + m := by
  have := exists_shift (k := 0) (θ₀ := φ) (p := p) (by simpa using h) N
  simpa using this

/-- The marked point `i₀` has a cell in every neighbourhood. -/
def TrivialFibre (c : ℂ) (p n : ℕ) (η : ℕ → ℝ) (i₀ : ℕ) : Prop :=
  ∀ ε > 0, ∃ S, Cell c p n (fun i => lp c (η i)) (lp c (η i₀)) S ∧ cellRegion c S ⊆ ball (lp c (η i₀)) ε

/-- The first angle of the pull-back of a pair, for the sector angles `lo'`. -/
def pullA (lo' : PairData → ℝ) (M : ℕ) (d : PairData) : ℝ := lo' d + (d.A - d.lo) / 2 ^ M

/-- The second angle of the pull-back of a pair, for the sector angles `hi'`. -/
def pullB (hi' : PairData → ℝ) (M : ℕ) (d : PairData) : ℝ := hi' d + (d.B - d.hi) / 2 ^ M

/-- What the family gives at a parameter `c`. -/
structure FamilyAt (c : ℂ) (p n k i₀ : ℕ) (η : ℕ → ℝ) (S : Finset PairData) (lo' hi' : PairData → ℝ) (g h : ℂ → ℂ → ℂ) : Prop where
  marked : Marked c p n η
  cell : Cell c p n (fun i => lp c (η i)) (lp c (η i₀)) S
  center : ∀ d ∈ S, Lands c (lo' d) (h c (lp c (η i₀))) ∧ Lands c (hi' d) (h c (lp c (η i₀)))
  land : ∀ N, ∀ d ∈ S, Lands c (pullA lo' (k + p * N) d) (Branches.G g h N c (lp c d.A)) ∧
    Lands c (pullB hi' (k + p * N) d) (Branches.G g h N c (lp c d.A))
  region : ∀ N, regionK c S (pullA lo' (k + p * N)) (pullB hi' (k + p * N)) (fun d => Branches.G g h N c (lp c d.A)) ⊆
    Branches.G g h N c '' cellRegion c S

/-- **The family of the pull-backs of a cell.** -/
theorem Marked.family {p n k i₀ : ℕ} {η : ℕ → ℝ} (H : Marked c₁ p n η) (hi₀ : i₀ < n) {w₁ : ℂ} (hw : (fc c₁)^[k] w₁ = lp c₁ (η i₀))
    (_hd : deriv ((fc c₁)^[k]) w₁ ≠ 0) {g h : ℂ → ℂ → ℂ} {μ r s ρ δ : ℝ}
    (B : Branches c₁ p k (lp c₁ (η i₀)) w₁ (η i₀) g h μ r s ρ δ) {S : Finset PairData}
    (C : Cell c₁ p n (fun i => lp c₁ (η i)) (lp c₁ (η i₀)) S) (hS : cellRegion c₁ S ⊆ ball (lp c₁ (η i₀)) r) :
    ∃ lo' hi' : PairData → ℝ,
      (∀ d ∈ S, (∃ i : ℤ, (2 : ℝ) ^ k * lo' d = d.lo + i) ∧ (∃ i : ℤ, (2 : ℝ) ^ k * hi' d = d.hi + i) ∧ lo' d < hi' d ∧
        hi' d ≤ lo' d + 1 ∧ Lands c₁ (lo' d) w₁ ∧ Lands c₁ (hi' d) w₁) ∧
      (∀ N, ∀ d ∈ S, lo' d < pullA lo' (k + p * N) d ∧ pullA lo' (k + p * N) d < pullB hi' (k + p * N) d ∧
        pullB hi' (k + p * N) d < hi' d) ∧
      ∀ᶠ c in 𝓝 c₁, c ∈ MandelbrotSet → cellRegion c S ⊆ ball (lp c₁ (η i₀)) r ∧ FamilyAt c p n k i₀ η S lo' hi' g h := by
  have hc₁ := H.mem
  have hp := H.hp
  have hlo : ∀ d ∈ S, ∃ θ : ℝ, (∃ i : ℤ, (2 : ℝ) ^ k * θ = d.lo + i) ∧ Lands c₁ θ w₁ := fun d hd' =>
    exists_lift hc₁ hp k (C.good d hd').per_lo (by rw [hw]; exact C.lo d hd')
  choose! lo' hlo₁ hlo₂ using hlo
  have hhi : ∀ d ∈ S, ∃ θ : ℝ, (∃ i : ℤ, (2 : ℝ) ^ k * θ = d.hi + i) ∧ Lands c₁ θ w₁ ∧ lo' d < θ ∧ θ ≤ lo' d + 1 := fun d hd' => by
    obtain ⟨θ, ⟨i, hi⟩, hl⟩ := exists_lift hc₁ hp k (C.good d hd').per_hi (by rw [hw]; exact C.hi d hd')
    refine ⟨θ + (⌊lo' d - θ⌋ + 1 : ℤ), ⟨i + 2 ^ k * (⌊lo' d - θ⌋ + 1), ?_⟩, tendsto_dynRay_add_int _ rfl hl, ?_, ?_⟩
    · rw [mul_add, hi]; push_cast; ring
    · push_cast; linarith [Int.lt_floor_add_one (lo' d - θ)]
    · push_cast; linarith [Int.floor_le (lo' d - θ)]
  choose! hi' hhi₁ hhi₂ hhi₃ hhi₄ using hhi
  have hz1 : 1 < ‖deriv ((fc c₁)^[p]) (lp c₁ (η i₀))‖ := H.rep _ hi₀
  -- the sector angles at a preimage of the marked point
  have key : ∀ (θ : PairData → ℝ) (φ : PairData → ℝ), (∀ d ∈ S, ∃ m : ℤ, (2 : ℝ) ^ p * φ d = φ d + m) →
      (∀ d ∈ S, ∃ i : ℤ, (2 : ℝ) ^ k * θ d = φ d + i) → (∀ d ∈ S, Lands c₁ (θ d) w₁) → (∀ d ∈ S, Lands c₁ (φ d) (lp c₁ (η i₀))) →
      ∀ᶠ c in 𝓝 c₁, ∀ d ∈ S, c ∈ MandelbrotSet → Lands c (θ d) (lp c (θ d)) ∧ ‖lp c (θ d) - w₁‖ < ρ ∧
        (fc c)^[k] (lp c (θ d)) = lp c (φ d) := by
    intro θ φ hφ hθ hl hl'
    rw [Finset.eventually_all]
    intro d hd'
    obtain ⟨m, hm⟩ := hφ d hd'
    obtain ⟨i, hi⟩ := hθ d hd'
    have hper : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ d) = 2 ^ k * θ d + m :=
      ⟨m + (2 ^ p - 1) * i, by rw [hi, mul_add, hm]; push_cast; ring⟩
    have hL : Lands c₁ (2 ^ k * θ d) (lp c₁ (η i₀)) := tendsto_dynRay_add_int i hi (hl' d hd')
    have h1 := lp_eventually hc₁ hp hper hL hz1 (P := fun q => ‖q.2 - w₁‖ < ρ) (by
      rw [(hl d hd').lp_eq]
      exact (continuous_snd.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds (by simpa using B.hρ)))
    filter_upwards [h1] with c hc hcM
    have hl := exists_lands_of_per hcM hp hper
    refine ⟨hl, hc hcM, ?_⟩
    have h2 : Lands c (φ d) ((fc c)^[k] (lp c (θ d))) :=
      tendsto_dynRay_add_int (-i) (by rw [hi]; push_cast; ring) (hl.iterate hcM k)
    exact h2.lp_eq.symm
  have k₁ := key lo' (fun d => d.lo) (fun d hd' => (C.good d hd').per_lo) hlo₁ hlo₂ C.lo
  have k₂ := key hi' (fun d => d.hi) (fun d hd' => (C.good d hd').per_hi) hhi₁ hhi₂ C.hi
  -- the angles of the pull-backs
  have hM : ∀ N, ∀ d ∈ S, (∃ i : ℤ, (2 : ℝ) ^ (k + p * N) * lo' d = d.lo + i) ∧ ∃ i : ℤ, (2 : ℝ) ^ (k + p * N) * hi' d = d.hi + i := by
    intro N d hd'
    have aux : ∀ {θ φ : ℝ}, (∃ m : ℤ, (2 : ℝ) ^ p * φ = φ + m) → (∃ i : ℤ, (2 : ℝ) ^ k * θ = φ + i) →
        ∃ i : ℤ, (2 : ℝ) ^ (k + p * N) * θ = φ + i := by
      rintro θ φ hφ ⟨i, hi⟩
      obtain ⟨m, hm⟩ := per_iterate hφ N
      exact ⟨m + 2 ^ (p * N) * i, by rw [add_comm k, pow_add, mul_assoc, hi, mul_add, hm]; push_cast; ring⟩
    exact ⟨aux (C.good d hd').per_lo (hlo₁ d hd'), aux (C.good d hd').per_hi (hhi₁ d hd')⟩
  -- everything at one parameter
  have main : ∀ c, ‖c - c₁‖ < δ → Marked c p n η → Cell c p n (fun i => lp c (η i)) (lp c (η i₀)) S →
      cellRegion c S ⊆ ball (lp c₁ (η i₀)) r →
      (∀ d ∈ S, Lands c (lo' d) (lp c (lo' d)) ∧ ‖lp c (lo' d) - w₁‖ < ρ ∧ (fc c)^[k] (lp c (lo' d)) = lp c d.lo) →
      (∀ d ∈ S, Lands c (hi' d) (lp c (hi' d)) ∧ ‖lp c (hi' d) - w₁‖ < ρ ∧ (fc c)^[k] (lp c (hi' d)) = lp c d.hi) →
      FamilyAt c p n k i₀ η S lo' hi' g h ∧ ∀ N, ∀ d ∈ S, lo' d < pullA lo' (k + p * N) d ∧
        pullA lo' (k + p * N) d < pullB hi' (k + p * N) d ∧ pullB hi' (k + p * N) d < hi' d := by
    intro c hc Hc Cc hSc a₁ a₂
    have hcM := Hc.mem
    set ζ := lp c (η i₀) with hζ
    have hζr : ‖ζ - lp c₁ (η i₀)‖ < r := mem_ball_iff_norm.1 (hSc (Cc.center_mem hcM))
    have hgζ : ∀ N : ℕ, (g c)^[N] ζ = ζ := fun N => Function.iterate_fixed (B.mem_ball_iterate hc hζr (Hc.fix hi₀)) N
    obtain ⟨μ', hμ', hinj⟩ := B.hinj
    have hh := B.hinv c hc ζ hζr.le
    have hcen : ∀ {θ : ℝ}, Lands c θ (lp c θ) → ‖lp c θ - w₁‖ < ρ → (fc c)^[k] (lp c θ) = ζ → Lands c θ (h c ζ) := by
      intro θ h1 h2 h3
      have : lp c θ = h c ζ := iterate_local_inverse_unique hμ' (hinj c hc) h2.le hh.1.le (by rw [h3, hh.2])
      rwa [this] at h1
    have c₁' : ∀ d ∈ S, Lands c (lo' d) (h c ζ) := fun d hd' =>
      hcen (a₁ d hd').1 (a₁ d hd').2.1 ((a₁ d hd').2.2.trans (Cc.lo d hd').lp_eq)
    have c₂' : ∀ d ∈ S, Lands c (hi' d) (h c ζ) := fun d hd' =>
      hcen (a₂ d hd').1 (a₂ d hd').2.1 ((a₂ d hd').2.2.trans (Cc.hi d hd').lp_eq)
    have hGζ : ∀ N, Branches.G g h N c ζ = h c ζ := fun N => by unfold Branches.G; rw [hgζ]
    have hpull := fun N => Cc.pull hcM (M := k + p * N) (G := Branches.G g h N c) isOpen_ball hSc (B.continuousOn_G hc N)
      (fun u hu => B.section_G hc N (mem_ball_iff_norm.1 hu).le) (fun u hu => B.deriv_G hc N (mem_ball_iff_norm.1 hu).le)
      (lo' := lo') (hi' := hi') (fun d hd' => ⟨(hM N d hd').1, by rw [hGζ]; exact c₁' d hd'⟩)
      (fun d hd' => ⟨(hM N d hd').2, by rw [hGζ]; exact c₂' d hd'⟩) (fun d hd' => ⟨hhi₃ d hd', hhi₄ d hd'⟩)
      (a := pullA lo' (k + p * N)) (b := pullB hi' (k + p * N)) (fun d => rfl) (fun d => rfl)
    exact ⟨⟨Hc, Cc, fun d hd' => ⟨c₁' d hd', c₂' d hd'⟩, fun N => (hpull N).1, fun N => (hpull N).2.2⟩, fun N => (hpull N).2.1⟩
  refine ⟨lo', hi', fun d hd' => ⟨hlo₁ d hd', hhi₁ d hd', hhi₃ d hd', hhi₄ d hd', hlo₂ d hd', hhi₂ d hd'⟩, ?_, ?_⟩
  · exact (main c₁ (by simpa using B.hδ) H C hS (fun d hd' => (k₁.self_of_nhds d hd' hc₁))
      fun d hd' => (k₂.self_of_nhds d hd' hc₁)).2
  · filter_upwards [ball_mem_nhds c₁ B.hδ, H.eventually, C.eventually H hi₀ isOpen_ball hS, k₁, k₂] with c q1 q2 q3 q4 q5 hcM
    obtain ⟨q3, q3'⟩ := q3 hcM
    exact ⟨q3', (main c (mem_ball_iff_norm.1 q1) (q2 hcM) q3 q3' (fun d hd' => q4 d hd' hcM) fun d hd' => q5 d hd' hcM).1⟩

/-- **The property `TrivialFibre` is stable** in `c ∈ M`. -/
theorem TrivialFibre.eventually {p n i₀ : ℕ} {η : ℕ → ℝ} (F : TrivialFibre c₁ p n η i₀) (H : Marked c₁ p n η) (hi₀ : i₀ < n) :
    ∀ᶠ c in 𝓝 c₁, c ∈ MandelbrotSet → TrivialFibre c p n η i₀ := by
  obtain ⟨g, h, μ, r, s, ρ, δ, B⟩ := exists_branches (k := 0) (w₁ := lp c₁ (η i₀)) H hi₀ rfl (by simp)
  have D₁ := B.D c₁ (by simpa using B.hδ)
  obtain ⟨S, C, hS⟩ := F r D₁.hr
  obtain ⟨lo', hi', hang, hord, hev⟩ := H.family hi₀ (k := 0) rfl (by simp) B C hS
  filter_upwards [hev, ball_mem_nhds c₁ B.hδ] with c hc hcδ hcM ε hε
  obtain ⟨hSc, Fc⟩ := hc hcM
  have hcδ := mem_ball_iff_norm.1 hcδ
  have D := B.D c hcδ
  have Cc := Fc.cell
  have hζr : ‖lp c (η i₀) - lp c₁ (η i₀)‖ < r := mem_ball_iff_norm.1 (hSc (Cc.center_mem hcM))
  have hgζ : ∀ N : ℕ, (g c)^[N] (lp c (η i₀)) = lp c (η i₀) := fun N =>
    Function.iterate_fixed (B.mem_ball_iterate hcδ hζr (Fc.marked.fix hi₀)) N
  have hG : ∀ N : ℕ, ∀ u : ℂ, ‖u - lp c₁ (η i₀)‖ ≤ r → Branches.G g h N c u = (g c)^[N] u := fun N u hu => by
    simpa using B.iterate_G hcδ N hu
  have hcen : h c (lp c (η i₀)) = lp c (η i₀) := by simpa [Branches.G] using hG 0 _ hζr.le
  have hvr : ∀ d ∈ S, ‖lp c d.A - lp c₁ (η i₀)‖ ≤ r := fun d hd => (mem_ball_iff_norm.1 (hSc (Cc.landing_mem hcM hd))).le
  -- a level at which the region is small
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * r / ε) D.hμ
  have hsec : ∀ d ∈ S, (fc c)^[p * N] (Branches.G g h N c (lp c d.A)) = lp c d.A := fun d hd => by
    simpa using B.section_G hcδ N (hvr d hd)
  have hder : ∀ d ∈ S, deriv ((fc c)^[p * N]) (Branches.G g h N c (lp c d.A)) ≠ 0 := fun d hd => by
    simpa using B.deriv_G hcδ N (hvr d hd)
  have hland := Fc.land N
  classical
  let e : PairData → PairData := fun d => ⟨lo' d, pullA lo' (0 + p * N) d, pullB hi' (0 + p * N) d, hi' d, d.m + p * N, d.i⟩
  have hper : ∀ {θ φ : ℝ}, (∃ m : ℤ, (2 : ℝ) ^ p * φ = φ + m) → (∃ i : ℤ, (2 : ℝ) ^ 0 * θ = φ + i) →
      ∃ m : ℤ, (2 : ℝ) ^ p * θ = θ + m := by
    rintro θ φ ⟨m, hm⟩ ⟨i, hi⟩
    rw [pow_zero, one_mul] at hi
    exact ⟨m + (2 ^ p - 1) * i, by rw [hi, mul_add, hm]; push_cast; ring⟩
  refine ⟨S.image e, ⟨C.nonempty.image e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    have gd := C.good d hd
    obtain ⟨o1, o2, o3, o4, -, -⟩ := hang d hd
    obtain ⟨p1, p2, p3⟩ := hord N d hd
    have h2 : (2 : ℝ) ^ (p * N) ≠ 0 := by positivity
    -- `2^{m + pN}` of the new angles is `2^m` of the old ones, modulo `1`
    have aux : ∀ {θ φ x : ℝ}, (∃ m : ℤ, (2 : ℝ) ^ p * φ = φ + m) → (∃ i : ℤ, (2 : ℝ) ^ 0 * θ = φ + i) →
        (∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ d.m * x) = 2 ^ d.m * x + m) →
        ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ (d.m + p * N) * (θ + (x - φ) / 2 ^ (0 + p * N))) =
          2 ^ (d.m + p * N) * (θ + (x - φ) / 2 ^ (0 + p * N)) + m := by
      rintro θ φ x hφ ⟨i, hi⟩ ⟨m, hm⟩
      obtain ⟨m', hm'⟩ := per_iterate hφ N
      rw [pow_zero, one_mul] at hi
      have e1 : (2 : ℝ) ^ (d.m + p * N) * (θ + (x - φ) / 2 ^ (0 + p * N)) =
          2 ^ d.m * x + ((2 ^ d.m * (m' + 2 ^ (p * N) * i) : ℤ) : ℝ) := by
        rw [zero_add, pow_add, hi, mul_assoc, mul_add ((2 : ℝ) ^ (p * N)), mul_div_cancel₀ _ h2, mul_add ((2 : ℝ) ^ (p * N)), hm']
        push_cast; ring
      refine ⟨m + (2 ^ p - 1) * (2 ^ d.m * (m' + 2 ^ (p * N) * i)), ?_⟩
      rw [e1, mul_add, hm]; push_cast; ring
    exact ⟨p1, p2, p3, o4, hper gd.per_lo o1, hper gd.per_hi o2, aux gd.per_lo o1 gd.per_A, aux gd.per_hi o2 gd.per_B⟩
  · -- the sectors are the old ones, up to integers
    intro d₁ h₁ d₂ h₂ m hm1 hm2
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h₂
    have shift : ∀ d ∈ S, ∃ i : ℤ, lo' d = d.lo + i ∧ hi' d = d.hi + i := by
      intro d hd
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, o3, o4, -, -⟩ := hang d hd
      rw [pow_zero, one_mul] at hi hj
      have gd := C.good d hd
      have : j = i := by
        have q1 : ((j - i : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [gd.lt₁, gd.lt₂, gd.lt₃]
        have q2 : ((-1 : ℤ) : ℝ) < ((j - i : ℤ) : ℝ) := by push_cast; linarith [gd.le]
        have := Int.cast_lt.1 q1
        have := Int.cast_lt.1 q2
        omega
      exact ⟨i, hi, this ▸ hj⟩
    obtain ⟨i, i1, i2⟩ := shift d hd
    obtain ⟨j, j1, j2⟩ := shift f hf
    have hm1 : lo' d + m < hi' f := hm1
    have hm2 : lo' f < hi' d + m := hm2
    obtain ⟨e1, e2⟩ := C.disj d hd f hf (i + m - j) (by push_cast; linarith) (by push_cast; linarith)
    subst e1
    have : (i : ℝ) = j := by linarith
    have : i = j := by exact_mod_cast this
    exact ⟨rfl, by omega⟩
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    have := (Fc.center d hd).1; rwa [hcen] at this
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    have := (Fc.center d hd).2; rwa [hcen] at this
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    show Lands c (pullA lo' (0 + p * N) d) (lp c (pullA lo' (0 + p * N) d)) ∧ Lands c (pullB hi' (0 + p * N) d) (lp c (pullA lo' (0 + p * N) d))
    rw [(hland d hd).1.lp_eq]; exact hland d hd
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    show lp c (pullA lo' (0 + p * N) d) ≠ _
    rw [(hland d hd).1.lp_eq]
    intro e1
    have h1 := hsec d hd
    rw [e1, Function.iterate_mul, Function.iterate_fixed (Fc.marked.fix hi₀)] at h1
    exact Cc.ne d hd h1.symm
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    obtain ⟨f1, f2, f3⟩ := Cc.falls d hd
    refine ⟨f1, ?_, ?_⟩
    · show (fc c)^[d.m + p * N] (lp c (pullA lo' (0 + p * N) d)) = _
      rw [(hland d hd).1.lp_eq, Function.iterate_add_apply, hsec d hd]; exact f2
    · show deriv ((fc c)^[d.m + p * N]) (lp c (pullA lo' (0 + p * N) d)) ≠ 0
      rw [(hland d hd).1.lp_eq]
      intro h0
      obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
      rcases lt_or_ge j (p * N) with hjn | hjn
      · exact hder d hd ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨j, hjn, h0⟩)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjn
        rw [add_comm, Function.iterate_add_apply, hsec d hd] at h0
        exact f3 ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨i, by omega, h0⟩)
  · intro x hx
    have hx' := mem_regionK.1 hx
    obtain ⟨u, hu, rfl⟩ := Fc.region N (mem_regionK.2 ⟨hx'.1, fun d hd hs => hx'.2 (e d) (Finset.mem_image_of_mem e hd) (by
      show PtSide (psiU c) (pullA lo' (0 + p * N) d) (pullB hi' (0 + p * N) d) (lp c (pullA lo' (0 + p * N) d)) x
      rw [(hland d hd).1.lp_eq]; exact hs)⟩)
    have hur := (mem_ball_iff_norm.1 (hSc hu)).le
    rw [mem_ball_iff_norm, hG N u hur, ← hgζ N]
    have h1 := D.iterate_contract N hur hζr.le
    have h2 : ‖u - lp c (η i₀)‖ ≤ 2 * r := by
      calc _ = ‖(u - lp c₁ (η i₀)) - (lp c (η i₀) - lp c₁ (η i₀))‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    rw [div_lt_iff₀ hε] at hN
    have hpos : 0 < μ ^ N := pow_pos (by linarith [D.hμ]) N
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hpos.le
    linarith

end

end MLC.Quadratic

import Mlc.Research.RayChain

/-!
# Nests of wakes around a preperiodic parameter ray

Let `θ₀` be an angle such that `ϑ = 2^k θ₀` has period `p`, and let `Ω` be a wake whose sector contains `θ₀`. Suppose (`NestBase`) that for
every `c ∈ M ∩ Ω` the dynamical ray `ϑ` lands at a repelling point, and the rays `ϑ - a`, `ϑ + b` land together at a point `v`,
`f_c^p(v) ≠ v`, that falls on a repelling cycle. Put `u_j = θ₀ - a/2^n`, `u'_j = θ₀ + b/2^n`, `n = k + pj`, and suppose that for large `j`
the sector `(u_j, u'_j)` is outside all the sectors `(2^i u_j, 2^i u'_j)`, `1 ≤ i ≤ n`. This is a condition on angles only.

* `NestBase.exists_nest`: for large `j` the parameter rays `u_j`, `u'_j` land together, by `paraRays_land_of_chain`.
* `RayNest.iterate_eq` (rigidity): a parameter `c` in all the wakes, off countably many, has `f_c^k(c) = z`, the landing point of `ϑ`: on
  the side of the pair around `ϑ` the map `f_c^p` is expanding.
* `RayNest.shrink`: so the closed limbs of the wakes shrink to the landing point `c₀` of the parameter ray `θ₀`, and
  **`M` is locally connected at `c₀`** in the weak sense (`RayNest.locallyConnectedAt`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-! ## Auxiliary lemmas -/

/-- A parameter ray with a preperiodic angle lands. -/
lemma exists_paraRay_landing_of_per {θ : ℝ} {N q : ℕ} (hq : 1 ≤ q)
    (h : ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ N * θ) = 2 ^ N * θ + m) : ∃ y : ℂ, Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 y) := by
  obtain ⟨m, hm⟩ := h
  have h1 : (1 : ℝ) < 2 ^ q := one_lt_pow₀ (by norm_num) (by omega)
  have h2 : ((2 : ℝ) ^ q - 1) * 2 ^ N ≠ 0 := by
    have : (0 : ℝ) < (2 ^ q - 1) := by linarith
    positivity
  have e : (((m : ℚ) / ((2 ^ q - 1) * 2 ^ N) : ℚ) : ℝ) = θ := by
    push_cast
    rw [div_eq_iff h2]; linear_combination -hm
  obtain ⟨y, hy⟩ := exists_paraRay_landing ((m : ℚ) / ((2 ^ q - 1) * 2 ^ N))
  rw [e] at hy
  exact ⟨y, hy⟩

/-- The closure of a side meets `K_c` inside every larger side with another landing point. -/
lemma closure_ptSide_inter_K (hc : c ∈ MandelbrotSet) {a b a' b' : ℝ} {w w' : ℂ} (hab : a < b) (haa : a' < a) (hbb : b < b')
    (hba' : b' < a' + 1) (ha : Lands c a w) (hb : Lands c b w) (ha' : Lands c a' w') (hb' : Lands c b' w') (hne : w ≠ w') :
    closure {p | PtSide (psiU c) a b w p} ∩ K c ⊆ {p | PtSide (psiU c) a' b' w' p} := by
  have hψ := isInvBottcher_psiU hc
  replace ha := tendsto_extRay_of_dynRay ha
  replace hb := tendsto_extRay_of_dynRay hb
  replace ha' := tendsto_extRay_of_dynRay ha'
  replace hb' := tendsto_extRay_of_dynRay hb'
  have hSeq := hψ.setOf_ptSide hab (by linarith) ha hb
  have hΓ := (hψ.toExt.isClosed_rayGraph ha hb).isOpen_compl
  rintro p ⟨hp, hpK⟩
  by_cases hpΓ : p ∈ rayGraph (psiU c) a b w
  · rcases hpΓ with rfl | ⟨s, hs, e | e⟩
    · exact hψ.ptSide_of_landing hba' ha' haa (by linarith) ha hne
    · exact (hψ.extRay_not_mem _ hs (e ▸ hpK)).elim
    · exact (hψ.extRay_not_mem _ hs (e ▸ hpK)).elim
  · refine PtSide.mono hψ hc haa hbb hba' ha hb hb' ?_
    by_contra hpS
    have hTo : IsOpen ((rayGraph (psiU c) a b w)ᶜ \ {p | PtSide (psiU c) a b w p}) := by
      rw [hSeq]; exact isOpen_diff_connectedComponentIn hΓ _
    obtain ⟨v, hv, hvS⟩ := mem_closure_iff.1 hp _ hTo ⟨hpΓ, hpS⟩
    exact hv.2 hvS

/-- **Rigidity on a side.** Let `f_c^p` map the side `S` of `(a, b)` bijectively, without critical points, onto the side `U` of
`(a', b') ⊇ [a, b]`. A point of `K_c` whose orbit under `f_c^p` stays in `S` is the repelling fixed point `z ∈ S`. -/
theorem eq_of_orbit_mem_side (hc : c ∈ MandelbrotSet) {p : ℕ} (hp : 1 ≤ p) {a b a' b' : ℝ} {w w' z : ℂ} (hab : a < b)
    (haa : a' < a) (hbb : b < b') (hba' : b' < a' + 1) (ha : Lands c a w) (hb : Lands c b w) (ha' : Lands c a' w')
    (hb' : Lands c b' w') (hne : w ≠ w')
    (himg : (fc c)^[p] '' {x | PtSide (psiU c) a b w x} = {x | PtSide (psiU c) a' b' w' x})
    (hinj : InjOn (fc c)^[p] {x | PtSide (psiU c) a b w x})
    (hcrit : ∀ x ∈ {x | PtSide (psiU c) a b w x}, deriv ((fc c)^[p]) x ≠ 0)
    (hz : z ∈ {x | PtSide (psiU c) a b w x}) (hfix : (fc c)^[p] z = z) (hrep : 1 < ‖deriv ((fc c)^[p]) z‖) {y : ℂ}
    (hyK : y ∈ K c) (hy : ∀ l, ((fc c)^[p])^[l] y ∈ {x | PtSide (psiU c) a b w x}) : y = z := by
  have hψ := isInvBottcher_psiU hc
  have ea := tendsto_extRay_of_dynRay ha
  have eb := tendsto_extRay_of_dynRay hb
  have ea' := tendsto_extRay_of_dynRay ha'
  have eb' := tendsto_extRay_of_dynRay hb'
  have hSo := hψ.isOpen_ptSide hab (by linarith) ea eb
  have hUo := hψ.isOpen_ptSide (by linarith) hba' ea' eb'
  have hUc : IsPreconnected {x | PtSide (psiU c) a' b' w' x} := by
    rw [hψ.setOf_ptSide (by linarith) hba' ea' eb']; exact isPreconnected_connectedComponentIn
  have hKit : ∀ n : ℕ, ∀ x ∈ K c, (fc c)^[n] x ∈ K c := fun n x hx => by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact fc_mem_K_iff.2 ih
  have hyK' : ∀ l, ((fc c)^[p])^[l] y ∈ K c := fun l => by rw [← Function.iterate_mul]; exact hKit _ y hyK
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hG := fun x => green_function_nonneg c x
  refine eq_fixed_of_orbit_mem (g := fun x => green_function c x ^ (1 / (p : ℝ))) (differentiable_iterate_fc c p) hSo hUo hUc
    (fun x hx => PtSide.mono hψ hc haa hbb hba' ea eb eb' hx) hinj himg hcrit
    ((continuous_green_function c).rpow_const fun x => Or.inr (by positivity)) (fun x => Real.rpow_nonneg (hG x) _)
    (fun x => ?_) (fun B => ?_) hz hfix hrep hy ((filled_julia_set_compact c).inter_left isClosed_closure)
    (closure_ptSide_inter_K hc hab haa hbb hba' ha hb ha' hb' hne) fun l => ⟨subset_closure (hy l), hyK' l⟩
  · show green_function c ((fc c)^[p] x) ^ (1 / (p : ℝ)) = 2 * green_function c x ^ (1 / (p : ℝ))
    rw [green_iterate, Real.mul_rpow (by positivity) (hG x), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hp0, Real.rpow_one]
  · refine ⟨_, fun x hx => norm_le_of_green_le c (B := B ^ p) ?_⟩
    have hx : green_function c x ^ (1 / (p : ℝ)) ≤ B := hx
    calc green_function c x = (green_function c x ^ (1 / (p : ℝ))) ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hG x), one_div_mul_cancel hp0, Real.rpow_one]
      _ ≤ B ^ p := pow_le_pow_left₀ (Real.rpow_nonneg (hG x) _) hx p

/-- The landing point of a ray of the sector is in the closure of the wake. -/
lemma mem_closure_wake_of_tendsto {θ₁ θ₂ φ : ℝ} {x y : ℂ} (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 x))
    (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 x)) (h21 : θ₂ < θ₁ + 1) (hφ : θ₁ < φ ∧ φ < θ₂)
    (hy : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 y)) : y ∈ closure (wake θ₁ θ₂ x) := by
  by_cases e : y = x
  · rw [e]; exact root_mem_closure_wake h₁ (by linarith) h21
  · exact subset_closure (mem_wake_of_tendsto h₁ h₂ (by linarith) h21 hφ hy e)

/-! ## The data -/

/-- The data of a nest around `θ₀` in the wake `Ω` of the parameter rays `φ₁`, `φ₂`. -/
structure NestBase (θ₀ a b φ₁ φ₂ : ℝ) (x₀ : ℂ) (k p r q : ℕ) : Prop where
  hp : 1 ≤ p
  hq : 1 ≤ q
  ha : 0 < a
  hb : 0 < b
  hab : a + b < 1
  per : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ₀) = 2 ^ k * θ₀ + m
  perA : ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ r * (2 ^ k * θ₀ - a)) = 2 ^ r * (2 ^ k * θ₀ - a) + m
  perB : ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ r * (2 ^ k * θ₀ + b)) = 2 ^ r * (2 ^ k * θ₀ + b) + m
  lt₁ : φ₁ < θ₀
  lt₂ : θ₀ < φ₂
  lt₃ : φ₂ < φ₁ + 1
  land₁ : Tendsto (paraRay φ₁) (𝓝[>] 1) (𝓝 x₀)
  land₂ : Tendsto (paraRay φ₂) (𝓝[>] 1) (𝓝 x₀)
  good : ∀ c ∈ MandelbrotSet, c ∈ wake φ₁ φ₂ x₀ → ∃ z v α : ℂ, Lands c (2 ^ k * θ₀) z ∧ 1 < ‖deriv ((fc c)^[p]) z‖ ∧
    Lands c (2 ^ k * θ₀ - a) v ∧ Lands c (2 ^ k * θ₀ + b) v ∧ Lands c (2 ^ r * (2 ^ k * θ₀ - a)) α ∧
    Lands c (2 ^ r * (2 ^ k * θ₀ + b)) α ∧ 1 < ‖deriv ((fc c)^[q]) α‖ ∧ (fc c)^[p] v ≠ v
  apart : ∃ J : ℕ, ∀ j ≥ J, ∀ i, 1 ≤ i → i ≤ k + p * j → ∃ m : ℤ,
    2 ^ i * (θ₀ + b / 2 ^ (k + p * j)) < θ₀ - a / 2 ^ (k + p * j) + m ∧
      θ₀ + b / 2 ^ (k + p * j) + m < 2 ^ i * (θ₀ - a / 2 ^ (k + p * j)) + 1

/-- The angle `θ₀ + t/2^{k+pj}`. -/
def nestAngle (θ₀ : ℝ) (k p : ℕ) (t : ℝ) (j : ℕ) : ℝ := θ₀ + t / 2 ^ (k + p * j)

/-- The doublings of the angles return near `ϑ = 2^k θ₀`. -/
lemma exists_shift {θ₀ : ℝ} {k p : ℕ} (per : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ₀) = 2 ^ k * θ₀ + m) (l : ℕ) :
    ∃ m : ℤ, (2 : ℝ) ^ (k + p * l) * θ₀ = 2 ^ k * θ₀ + m := by
  obtain ⟨m, hm⟩ := per
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨m + 2 ^ p * t, ?_⟩
    rw [show k + p * (l + 1) = p + (k + p * l) by ring, pow_add, mul_assoc, ht, mul_add, hm]
    push_cast; ring

lemma nestAngle_shift {θ₀ : ℝ} {k p : ℕ} (per : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ₀) = 2 ^ k * θ₀ + m) (l : ℕ) :
    ∃ m : ℤ, ∀ t j, (2 : ℝ) ^ (k + p * l) * nestAngle θ₀ k p t (l + j) = 2 ^ k * θ₀ + t / 2 ^ (p * j) + m := by
  obtain ⟨m, hm⟩ := exists_shift per l
  refine ⟨m, fun t j => ?_⟩
  unfold nestAngle
  rw [mul_add, hm, show k + p * (l + j) = (k + p * l) + p * j by ring, pow_add (2 : ℝ) (k + p * l)]
  field_simp
  ring

lemma tendsto_nestAngle (θ₀ : ℝ) (k : ℕ) {p : ℕ} (hp : 1 ≤ p) (t : ℝ) : Tendsto (nestAngle θ₀ k p t) atTop (𝓝 θ₀) := by
  have h1 : Tendsto (fun j : ℕ => k + p * j) atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_mul_of_pos_left j hp).trans (Nat.le_add_left _ _)) tendsto_id
  have h2 : Tendsto (fun n : ℕ => t * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).const_mul t
  have h3 := (h2.comp h1).const_add θ₀
  rw [add_zero] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp, nestAngle, one_div, inv_pow]
  rw [div_eq_mul_inv]

variable {θ₀ a b φ₁ φ₂ : ℝ} {x₀ : ℂ} {k p r q : ℕ}

/-- The chain of a pair of angles around `θ₀`. -/
lemma chainAngles_nest {s t : ℝ} (hq : 1 ≤ q) (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1)
    (per : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ₀) = 2 ^ k * θ₀ + m)
    (perA : ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ r * (2 ^ k * θ₀ - s)) = 2 ^ r * (2 ^ k * θ₀ - s) + m)
    (perB : ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ r * (2 ^ k * θ₀ + t)) = 2 ^ r * (2 ^ k * θ₀ + t) + m) (j : ℕ) :
    ChainAngles (nestAngle θ₀ k p (-s) j) (nestAngle θ₀ k p t j) (k + p * j) r q := by
  obtain ⟨m, hm⟩ := nestAngle_shift per j
  have hm := fun t => hm t 0
  simp only [add_zero, mul_zero, pow_zero, div_one] at hm
  have key : ∀ x : ℝ, (∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ r * (2 ^ k * θ₀ + x)) = 2 ^ r * (2 ^ k * θ₀ + x) + m) →
      ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ (k + p * j + r) * nestAngle θ₀ k p x j) = 2 ^ (k + p * j + r) * nestAngle θ₀ k p x j + m := by
    rintro x ⟨n, hn⟩
    refine ⟨n + (2 ^ q - 1) * 2 ^ r * m, ?_⟩
    rw [pow_add (2 : ℝ) (k + p * j) r, mul_comm ((2 : ℝ) ^ (k + p * j)), mul_assoc ((2 : ℝ) ^ r), hm x]
    push_cast
    linear_combination hn
  refine ⟨hq, ?_, ?_, key _ (by simpa [sub_eq_add_neg] using perA), key _ perB⟩
  · unfold nestAngle
    have h1 : -s / 2 ^ (k + p * j) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    have h2 : 0 < t / 2 ^ (k + p * j) := by positivity
    linarith
  · rw [mul_sub, hm, hm]; linarith

/-- The last pair of the chain, from the landing of the rays `ϑ - s`, `ϑ + t`. -/
lemma chainTop_nest {s t : ℝ} (per : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ₀) = 2 ^ k * θ₀ + m) {v α : ℂ}
    (h₁ : Lands c (2 ^ k * θ₀ - s) v) (h₂ : Lands c (2 ^ k * θ₀ + t) v) (h₃ : Lands c (2 ^ r * (2 ^ k * θ₀ - s)) α)
    (h₄ : Lands c (2 ^ r * (2 ^ k * θ₀ + t)) α) (hrep : 1 < ‖deriv ((fc c)^[q]) α‖) (j : ℕ) :
    ChainTop c (nestAngle θ₀ k p (-s) j) (nestAngle θ₀ k p t j) (k + p * j) r q := by
  obtain ⟨m, hm⟩ := nestAngle_shift per j
  have hm := fun t => hm t 0
  simp only [add_zero, mul_zero, pow_zero, div_one] at hm
  have e : ∀ x, (2 : ℝ) ^ (k + p * j + r) * nestAngle θ₀ k p x j = 2 ^ r * (2 ^ k * θ₀ + x) + ((2 ^ r * m : ℤ) : ℝ) := by
    intro x
    rw [pow_add (2 : ℝ) (k + p * j) r, mul_comm ((2 : ℝ) ^ (k + p * j)), mul_assoc ((2 : ℝ) ^ r), hm x]
    push_cast; ring
  exact ⟨v, α, tendsto_dynRay_add_int m (by rw [hm]; ring) h₁, tendsto_dynRay_add_int m (by rw [hm]) h₂,
    tendsto_dynRay_add_int (2 ^ r * m) (by rw [e]; ring) h₃, tendsto_dynRay_add_int (2 ^ r * m) (by rw [e]) h₄, hrep⟩

/-- The nest: from the level `J` on, the parameter rays `u_j`, `u'_j` land together at `y j`. -/
structure RayNest (θ₀ a b φ₁ φ₂ : ℝ) (x₀ : ℂ) (k p r q J : ℕ) (y : ℕ → ℂ) : Prop extends NestBase θ₀ a b φ₁ φ₂ x₀ k p r q where
  sep : ∀ j ≥ J, ∀ i, 1 ≤ i → i ≤ k + p * j → ∃ m : ℤ,
    2 ^ i * nestAngle θ₀ k p b j < nestAngle θ₀ k p (-a) j + m ∧
      nestAngle θ₀ k p b j + m < 2 ^ i * nestAngle θ₀ k p (-a) j + 1
  in₁ : ∀ j ≥ J, φ₁ < nestAngle θ₀ k p (-a) j
  in₂ : ∀ j ≥ J, nestAngle θ₀ k p b j < φ₂
  ray₁ : ∀ j ≥ J, Tendsto (paraRay (nestAngle θ₀ k p (-a) j)) (𝓝[>] 1) (𝓝 (y j))
  ray₂ : ∀ j ≥ J, Tendsto (paraRay (nestAngle θ₀ k p b j)) (𝓝[>] 1) (𝓝 (y j))

/-- **The parameter rays `u_j`, `u'_j` land together** for large `j`. -/
theorem NestBase.exists_nest (B : NestBase θ₀ a b φ₁ φ₂ x₀ k p r q) : ∃ J y, RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y := by
  obtain ⟨J₀, hJ₀⟩ := B.apart
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 ((tendsto_nestAngle θ₀ k B.hp (-a)).eventually (lt_mem_nhds B.lt₁))
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.1 ((tendsto_nestAngle θ₀ k B.hp b).eventually (gt_mem_nhds B.lt₂))
  have hsep : ∀ j ≥ J₀, ∀ i, 1 ≤ i → i ≤ k + p * j → ∃ m : ℤ,
      2 ^ i * nestAngle θ₀ k p b j < nestAngle θ₀ k p (-a) j + m ∧
        nestAngle θ₀ k p b j + m < 2 ^ i * nestAngle θ₀ k p (-a) j + 1 := by
    intro j hj i h1 h2
    obtain ⟨m, hm⟩ := hJ₀ j hj i h1 h2
    refine ⟨m, ?_⟩
    simpa [nestAngle, neg_div, ← sub_eq_add_neg] using hm
  have key : ∀ j ≥ max J₀ (max J₁ J₂), ∃ y : ℂ, Tendsto (paraRay (nestAngle θ₀ k p (-a) j)) (𝓝[>] 1) (𝓝 y) ∧
      Tendsto (paraRay (nestAngle θ₀ k p b j)) (𝓝[>] 1) (𝓝 y) := by
    intro j hj
    have j0 : J₀ ≤ j := (le_max_left _ _).trans hj
    have j1 := hJ₁ j ((le_max_left _ _).trans ((le_max_right _ _).trans hj))
    have j2 := hJ₂ j ((le_max_right _ _).trans ((le_max_right _ _).trans hj))
    have A := chainAngles_nest B.hq B.ha B.hb B.hab B.per B.perA B.perB j
    have hlt := A.lt
    obtain ⟨y₁, hy₁⟩ := exists_paraRay_landing_of_per A.hq A.per₁
    obtain ⟨y₂, hy₂⟩ := exists_paraRay_landing_of_per A.hq A.per₂
    have hT : ∀ y ∈ MandelbrotSet, y ∈ wake φ₁ φ₂ x₀ → ChainTop y (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) (k + p * j) r q :=
      fun y hyM hyW => by
        obtain ⟨-, v, α, -, -, a1, a2, a3, a4, a5, -⟩ := B.good y hyM hyW
        exact chainTop_nest B.per a1 a2 a3 a4 a5 j
    have h12 : φ₁ < φ₂ := by linarith [B.lt₁, B.lt₂]
    by_cases e₁ : y₁ = x₀
    · by_cases e₂ : y₂ = x₀
      · exact ⟨x₀, e₁ ▸ hy₁, e₂ ▸ hy₂⟩
      · refine ⟨y₂, paraRays_land_of_chain A (hT y₂ (mem_mandelbrot_of_tendsto hy₂)
          (mem_wake_of_tendsto B.land₁ B.land₂ h12 B.lt₃ ⟨by linarith, j2⟩ hy₂ e₂)) (Or.inr rfl) hy₂ fun i h1 h2 => ?_⟩
        obtain ⟨m, hm1, hm2⟩ := hsep j j0 i h1 h2
        exact ⟨m, by linarith, hm2⟩
    · refine ⟨y₁, paraRays_land_of_chain A (hT y₁ (mem_mandelbrot_of_tendsto hy₁)
        (mem_wake_of_tendsto B.land₁ B.land₂ h12 B.lt₃ ⟨j1, by linarith⟩ hy₁ e₁)) (Or.inl rfl) hy₁ fun i h1 h2 => ?_⟩
      obtain ⟨m, hm1, hm2⟩ := hsep j j0 i h1 h2
      exact ⟨m, hm1, by linarith⟩
  choose! y hy using key
  exact ⟨_, y, ⟨B, fun j hj => hsep j ((le_max_left _ _).trans hj),
    fun j hj => hJ₁ j ((le_max_left _ _).trans ((le_max_right _ _).trans hj)),
    fun j hj => hJ₂ j ((le_max_right _ _).trans ((le_max_right _ _).trans hj)), fun j hj => (hy j hj).1, fun j hj => (hy j hj).2⟩⟩

namespace RayNest

variable {J : ℕ} {y : ℕ → ℂ}

/-- The wake of the level `j`. -/
def W (θ₀ a b : ℝ) (k p : ℕ) (y : ℕ → ℂ) (j : ℕ) : Set ℂ := wake (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) (y j)

lemma angles (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) (j : ℕ) :
    ChainAngles (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) (k + p * j) r q :=
  chainAngles_nest H.hq H.ha H.hb H.hab H.per H.perA H.perB j

lemma mem_sector (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) (j : ℕ) :
    nestAngle θ₀ k p (-a) j < θ₀ ∧ θ₀ < nestAngle θ₀ k p b j ∧ nestAngle θ₀ k p b j < nestAngle θ₀ k p (-a) j + 1 := by
  refine ⟨?_, ?_, by simpa using (H.angles j).len_i (Nat.zero_le _)⟩ <;> unfold nestAngle
  · have : -a / 2 ^ (k + p * j) < 0 := div_neg_of_neg_of_pos (by linarith [H.ha]) (by positivity)
    linarith
  · have := H.hb
    have : 0 < b / 2 ^ (k + p * j) := by positivity
    linarith

lemma W_subset (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) {j : ℕ} (hj : J ≤ j) : W θ₀ a b k p y j ⊆ wake φ₁ φ₂ x₀ :=
  wake_subset_wake H.land₁ H.land₂ (H.ray₁ j hj) (H.ray₂ j hj) (H.angles j).lt (H.in₁ j hj) (H.in₂ j hj) H.lt₃

lemma W_succ_subset (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) {j : ℕ} (hj : J ≤ j) :
    W θ₀ a b k p y (j + 1) ⊆ W θ₀ a b k p y j := by
  have h1 : (2 : ℝ) ^ (k + p * j) < 2 ^ (k + p * (j + 1)) :=
    pow_lt_pow_right₀ (by norm_num) (by have := H.hp; rw [mul_add]; omega)
  have ha := H.ha
  have hb := H.hb
  have h2 : a / 2 ^ (k + p * (j + 1)) < a / 2 ^ (k + p * j) := div_lt_div_of_pos_left ha (by positivity) h1
  have h3 : b / 2 ^ (k + p * (j + 1)) < b / 2 ^ (k + p * j) := div_lt_div_of_pos_left hb (by positivity) h1
  refine wake_subset_wake (H.ray₁ j hj) (H.ray₂ j hj) (H.ray₁ _ (by omega)) (H.ray₂ _ (by omega)) (H.angles _).lt ?_ ?_
    (H.mem_sector j).2.2
  · unfold nestAngle; rw [neg_div, neg_div]; linarith
  · unfold nestAngle; linarith

/-- The chain of the level `j` over the wake of the level `j`. -/
theorem chain (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) {j : ℕ} (hj : J ≤ j) (hc : c ∈ MandelbrotSet)
    (hcW : c ∈ W θ₀ a b k p y j) (hcZ : c ∉ tailP (k + p * j + r) q) :
    (∀ i ≤ k + p * j, ChainLand c (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) i) ∧
    (∀ i, 1 ≤ i → i ≤ k + p * j → ChainOpp c (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) i) ∧
    SideIn (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) c ∧
    SideData (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) c := by
  refine chain_of_wake (H.angles j) (H.ray₁ j hj) (H.ray₂ j hj) (fun c hcM hcW => ?_) (fun i h1 h2 => ?_) c hc hcW hcZ
  · obtain ⟨-, v, α, -, -, a1, a2, a3, a4, a5, -⟩ := H.good c hcM (H.W_subset hj hcW)
    exact chainTop_nest H.per a1 a2 a3 a4 a5 j
  · obtain ⟨m, hm1, hm2⟩ := H.sep j hj i h1 h2
    exact ⟨m, hm1.le, hm2.le⟩

/-- **Rigidity.** A parameter in all the wakes, off the tails, satisfies `f_c^{k+p}(c) = f_c^k(c)`. -/
theorem iterate_eq (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) (hc : c ∈ MandelbrotSet)
    (hcW : ∀ j ≥ J, c ∈ W θ₀ a b k p y j) (hcZ : ∀ n, c ∉ tailP n q) : (fc c)^[k + p] c = (fc c)^[k] c := by
  have hψ := isInvBottcher_psiU hc
  obtain ⟨z, v, α, hz, hzrep, hv₁, hv₂, -, -, -, hvp⟩ := H.good c hc (H.W_subset le_rfl (hcW J le_rfl))
  obtain ⟨m₀, hm₀⟩ := H.per
  have hzfix : (fc c)^[p] z = z := iterate_fixed_of_landing hc hm₀ hz
  have hp := H.hp
  set j₁ := J + 1 with hj₁
  have hch := fun j (hj : J ≤ j) => H.chain hj hc (hcW j hj) (hcZ _)
  -- the pairs around `ϑ`
  obtain ⟨m₁, hm₁⟩ := nestAngle_shift H.per 0
  obtain ⟨m₂, hm₂⟩ := nestAngle_shift H.per 1
  have em₁ : m₁ = 0 := by
    have := hm₁ 0 0
    simp only [nestAngle, mul_zero, add_zero, zero_div, pow_zero] at this
    exact_mod_cast (by linarith : (m₁ : ℝ) = 0)
  have hS : ∀ t, (2 : ℝ) ^ k * nestAngle θ₀ k p t j₁ = 2 ^ k * θ₀ + t / 2 ^ (p * j₁) := fun t => by
    have := hm₁ t j₁
    rwa [em₁, Int.cast_zero, add_zero, mul_zero, add_zero, zero_add] at this
  have hU : ∀ t, (2 : ℝ) ^ (k + p) * nestAngle θ₀ k p t j₁ = 2 ^ k * θ₀ + t / 2 ^ (p * J) + m₂ := fun t => by
    have := hm₂ t J
    rwa [mul_one, add_comm 1 J] at this
  have A := H.angles j₁
  have hpj : p ≤ p * j₁ := Nat.le_mul_of_pos_right p (by omega)
  choose! w hw using (hch j₁ (by omega)).1
  have hwk := hw k (by omega)
  have hwp := hw (k + p) (by omega)
  -- the last pair lands at `v`
  have hvN : (fc c)^[p * j₁] (w k) = v := by
    have h1 := Lands.iterate hc hwk.1 (p * j₁)
    obtain ⟨m, hm⟩ := nestAngle_shift H.per j₁
    have hm := hm (-a) 0
    simp only [add_zero, mul_zero, pow_zero, div_one] at hm
    rw [← mul_assoc, ← pow_add, add_comm (p * j₁) k, hm] at h1
    exact tendsto_nhds_unique h1 (tendsto_dynRay_add_int m (by ring) hv₁)
  have hwne : w k ≠ w (k + p) := by
    intro e
    have h1 : (fc c)^[p] (w k) = w k := by
      have := Lands.iterate hc hwk.1 p
      rw [← mul_assoc, ← pow_add, add_comm p k] at this
      rw [tendsto_nhds_unique this hwp.1, ← e]
    have h2 : (fc c)^[p * j₁] (w k) = w k := by
      rw [Function.iterate_mul]; exact Function.iterate_fixed h1 j₁
    rw [hvN] at h2
    exact hvp (h2 ▸ h1)
  have hlt : ∀ t : ℝ, 0 < t → t / 2 ^ (p * j₁) < t / 2 ^ (p * J) := fun t ht =>
    div_lt_div_of_pos_left ht (by positivity) (pow_lt_pow_right₀ (by norm_num) (by rw [hj₁, mul_add]; omega))
  have h1a := hlt a H.ha
  have h1b := hlt b H.hb
  have hpa : 0 < a / 2 ^ (p * j₁) := by have := H.ha; positivity
  have hpb : 0 < b / 2 ^ (p * j₁) := by have := H.hb; positivity
  have hle : ∀ t : ℝ, 0 < t → t / 2 ^ (p * J) ≤ t := fun t ht => div_le_self ht.le (one_le_pow₀ (by norm_num))
  have h2a := hle a H.ha
  have h2b := hle b H.hb
  have hab := H.hab
  -- the two sides
  set S := {x | PtSide (psiU c) (2 ^ k * θ₀ + -a / 2 ^ (p * j₁)) (2 ^ k * θ₀ + b / 2 ^ (p * j₁)) (w k) x} with hSdef
  set U := {x | PtSide (psiU c) (2 ^ k * θ₀ + -a / 2 ^ (p * J)) (2 ^ k * θ₀ + b / 2 ^ (p * J)) (w (k + p)) x} with hUdef
  have eS : chainSide c (nestAngle θ₀ k p (-a) j₁) (nestAngle θ₀ k p b j₁) k (w k) = S := by
    unfold chainSide; rw [hS, hS]
  have eU : chainSide c (nestAngle θ₀ k p (-a) j₁) (nestAngle θ₀ k p b j₁) (k + p) (w (k + p)) = U := by
    unfold chainSide; rw [hU, hU, setOf_ptSide_add_int]
  obtain ⟨b1, b2, b3⟩ := A.bij hc hw (i := k) p (by omega)
  rw [eS, eU] at b1
  rw [eS] at b2 b3
  rw [hS, hS] at hwk
  rw [hU, hU] at hwp
  have hwp₁ := tendsto_dynRay_add_int (θ' := 2 ^ k * θ₀ + -a / 2 ^ (p * J)) (-m₂) (by push_cast; ring) hwp.1
  have hwp₂ := tendsto_dynRay_add_int (θ' := 2 ^ k * θ₀ + b / 2 ^ (p * J)) (-m₂) (by push_cast; ring) hwp.2
  have hzS : z ∈ S := by
    refine hψ.ptSide_of_landing (by rw [neg_div]; linarith) (tendsto_extRay_of_dynRay hwk.1) (by rw [neg_div]; linarith)
      (by linarith) (tendsto_extRay_of_dynRay hz) fun e => ?_
    have h2 : (fc c)^[p * j₁] z = z := by rw [Function.iterate_mul]; exact Function.iterate_fixed hzfix j₁
    rw [e, hvN] at h2
    exact hvp (by rw [h2, ← e]; exact hzfix)
  have hcK : c ∈ K c := by
    have := fc_mem_K_iff.2 (zero_mem_K hc)
    simpa [fc] using this
  have hKit : ∀ n : ℕ, (fc c)^[n] c ∈ K c := fun n => by
    induction n with
    | zero => exact hcK
    | succ n ih => rw [Function.iterate_succ_apply']; exact fc_mem_K_iff.2 ih
  -- the orbit of `f^k(c)`
  have horb : ∀ l, ((fc c)^[p])^[l] ((fc c)^[k] c) ∈ S := by
    intro l
    have hj : J ≤ l + j₁ := by omega
    obtain ⟨hL, -, hSI, -⟩ := hch (l + j₁) hj
    choose! w' hw' using hL
    have hle : k + p * l ≤ k + p * (l + j₁) := by rw [mul_add]; omega
    have h1 := ((H.angles (l + j₁)).bij hc hw' (i := 0) (k + p * l) (by omega)).1
    have h0 : c ∈ chainSide c (nestAngle θ₀ k p (-a) (l + j₁)) (nestAngle θ₀ k p b (l + j₁)) 0 (w' 0) := by
      obtain ⟨w₀, g1, -, g3⟩ := sideIn_iff_ptSide.1 hSI
      have g := tendsto_extRay_of_dynRay (hw' 0 (Nat.zero_le _)).1
      unfold chainSide
      rw [pow_zero, one_mul] at g ⊢
      rw [one_mul, tendsto_nhds_unique g g1]
      exact g3
    have h2 := h1 ▸ mem_image_of_mem ((fc c)^[k + p * l]) h0
    obtain ⟨m, hm⟩ := nestAngle_shift H.per l
    have h3 := hw' (k + p * l) hle
    rw [zero_add] at h2
    unfold chainSide at h2
    rw [hm, hm, setOf_ptSide_add_int] at h2
    rw [hm, hm] at h3
    have h4 := tendsto_nhds_unique (tendsto_dynRay_add_int (θ' := 2 ^ k * θ₀ + -a / 2 ^ (p * j₁)) (-m) (by push_cast; ring) h3.1) hwk.1
    rw [h4] at h2
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, add_comm]
    exact h2
  have hfin := eq_of_orbit_mem_side hc hp (by rw [neg_div]; linarith) (by rw [neg_div, neg_div]; linarith) (by linarith)
    (by rw [neg_div]; linarith) hwk.1 hwk.2 hwp₁ hwp₂ hwne b1 b2 b3 hzS hzfix hzrep (hKit k) horb
  rw [add_comm, Function.iterate_add_apply, hfin, hzfix]

/-- The landing point `c₀ ≠ x₀` of the parameter ray `θ₀` is in every wake. -/
theorem mem_W (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) {c₀ : ℂ} (hc₀ : Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀)) (hne : c₀ ≠ x₀)
    {j : ℕ} (hj : J ≤ j) : c₀ ∈ W θ₀ a b k p y j := by
  obtain ⟨s1, s2, s3⟩ := H.mem_sector j
  refine mem_wake_of_tendsto (H.ray₁ j hj) (H.ray₂ j hj) (by linarith) s3 ⟨s1, s2⟩ hc₀ fun e => ?_
  have hM := mem_mandelbrot_of_tendsto hc₀
  have h12 : φ₁ < φ₂ := by linarith [H.lt₁, H.lt₂]
  obtain ⟨z, v, α, hz, hzrep, hv₁, hv₂, hα, hα₂, hαrep, hvp⟩ :=
    H.good c₀ hM (mem_wake_of_tendsto H.land₁ H.land₂ h12 H.lt₃ ⟨H.lt₁, H.lt₂⟩ hc₀ hne)
  obtain ⟨m₀, hm₀⟩ := H.per
  have hzfix : (fc c₀)^[p] z = z := iterate_fixed_of_landing hM hm₀ hz
  have d₀ := dynRay_lands_at_paraRay_landing H.hp (by rw [pow_add, mul_right_comm, mul_comm, hm₀]) hc₀ hz hzrep
  have A := H.angles j
  obtain ⟨m₁, hm₁⟩ := A.per₁
  obtain ⟨-, α', -, -, hα', -, hrep'⟩ := chainTop_nest H.per hv₁ hv₂ hα hα₂ hαrep j
  have d₁ := dynRay_lands_at_paraRay_landing H.hq (by rw [pow_add, mul_right_comm, mul_comm, hm₁]) (e ▸ H.ray₁ j hj) hα' hrep'
  -- `f^{k+pj}(c₀)` is `z` and `v`
  have e₁ : (fc c₀)^[k + p * j] c₀ = z := by
    rw [add_comm, Function.iterate_add_apply, tendsto_nhds_unique (Lands.iterate hM d₀ k) hz, Function.iterate_mul]
    exact Function.iterate_fixed hzfix j
  have e₂ : (fc c₀)^[k + p * j] c₀ = v := by
    have h1 := Lands.iterate hM d₁ (k + p * j)
    obtain ⟨m, hm⟩ := nestAngle_shift H.per j
    have hm := hm (-a) 0
    simp only [add_zero, mul_zero, pow_zero, div_one] at hm
    rw [hm] at h1
    exact tendsto_nhds_unique h1 (tendsto_dynRay_add_int m (by ring) hv₁)
  exact hvp (by rw [← e₂, e₁]; exact hzfix)

/-- **The closed limbs of the wakes shrink to `c₀`.** -/
theorem shrink (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) {c₀ : ℂ} (hc₀ : Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀)) (hne : c₀ ≠ x₀)
    {ε : ℝ} (hε : 0 < ε) : ∃ j ≥ J, MandelbrotSet ∩ closure (W θ₀ a b k p y j) ⊆ ball c₀ ε := by
  have hM := mem_mandelbrot_of_tendsto hc₀
  set L : ℕ → Set ℂ := fun i => MandelbrotSet ∩ closure (W θ₀ a b k p y (J + i)) with hL
  have hanti : Antitone L := antitone_nat_of_succ_le fun n =>
    inter_subset_inter_right _ (closure_mono (H.W_succ_subset (Nat.le_add_right J n)))
  have hLc : ∀ n, IsCompact (L n) := fun n => isCompact_mandelbrot.inter_right isClosed_closure
  have hsL : ∀ n, c₀ ∈ L n := fun n => ⟨hM, subset_closure (H.mem_W hc₀ hne (Nat.le_add_right J n))⟩
  have hconn : IsPreconnected (⋂ n, L n) := isPreconnected_iInter_antitone hanti hLc fun n =>
    isPreconnected_mandelbrot_inter_closure_wake (H.ray₁ _ (Nat.le_add_right J n)) (H.ray₂ _ (Nat.le_add_right J n))
  have hcount : (⋂ n, L n).Countable := by
    refine (((countable_range y).union (countable_iUnion fun n => (finite_tailP n H.hq).countable)).union
      (finite_tailP k H.hp).countable).mono ?_
    intro s hs
    rw [mem_iInter] at hs
    by_contra hcon
    rw [mem_union, mem_union, not_or, not_or, mem_iUnion, not_exists] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    refine h3 ⟨k, le_rfl, H.iterate_eq (hs 0).1 (fun j hj => ?_) h2⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    by_contra hsW
    have g₁ := H.ray₁ _ hj
    have g₂ := H.ray₂ _ hj
    have hfr : s ∈ frontier (W θ₀ a b k p y (J + i)) := ⟨(hs i).2, by
      rw [(show IsOpen (W θ₀ a b k p y (J + i)) from isOpen_wake g₁ g₂).interior_eq]; exact hsW⟩
    rcases frontier_wake_subset g₁ g₂ hfr with e | ⟨t, ht, e | e⟩
    · exact h1 ⟨_, e.symm⟩
    · exact paraRay_mem ht (e ▸ (hs 0).1)
    · exact paraRay_mem ht (e ▸ (hs 0).1)
  have hsing : ∀ s ∈ ⋂ n, L n, s = c₀ := fun s hs =>
    hcount.isTotallyDisconnected _ Subset.rfl hconn hs (mem_iInter.2 hsL)
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le fun _ _ h => hanti h) hLc
    (isOpen_ball.mem_nhdsSet.2 fun s hs => by rw [hsing s hs]; exact mem_ball_self hε)
  exact ⟨J + i, Nat.le_add_right J i, hi⟩

/-- **`M` is locally connected at `c₀`**, in the weak sense (connected im kleinen). -/
theorem locallyConnectedAt (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) {c₀ : ℂ} (hM : c₀ ∈ MandelbrotSet)
    (hc₀ : Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀)) (hne : c₀ ≠ x₀) :
    MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨c₀, hM⟩ := by
  refine locallyConnectedAt_of_shrinking_wakes hM (fun i => nestAngle θ₀ k p (-a) (J + i)) (fun i => nestAngle θ₀ k p b (J + i))
    (fun i => y (J + i)) (fun i => H.ray₁ _ (Nat.le_add_right J i)) (fun i => H.ray₂ _ (Nat.le_add_right J i))
    (fun i => H.mem_W hc₀ hne (Nat.le_add_right J i)) fun ε hε => ?_
  obtain ⟨j, hj, h⟩ := H.shrink hc₀ hne hε
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact ⟨i, h⟩

end RayNest

end

end MLC.Quadratic

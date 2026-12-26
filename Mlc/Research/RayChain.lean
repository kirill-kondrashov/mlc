import Mlc.Foundations.FDynConverseLanding
import Mlc.Research.SixthOpen

/-!
# Chains of pairs of rays

Let `u < u'` be angles with `2^N (u' - u) < 1`. The pairs `(2^i u, 2^i u')`, `0 ≤ i ≤ N`, are a chain: `f_c` maps the pair `i` to the
pair `i + 1`. Suppose that the last pair of the chain lands together at a point that falls on a repelling cycle (`ChainTop`).

* `chain_step`: the pair `i` lands together if the pair `i + 1` does and `c` is on the outer side of the pair `i + 1` (`ChainOpp`).
* `paraRays_land_of_chain`: **if the parameter ray `u` or `u'` lands at `y`, both do**, provided that the angle is outside all the
  pairs `1, …, N` of the chain. In the plane of `f_y` the critical value `y` is the landing point of its own ray, so its side is
  read from the angle; the chain gives that the dynamical rays `u`, `u'` land together at `y`, and the converse landing theorem
  (`paraRay_lands_of_dynRay_lands`) gives the parameter rays.
* `chain_of_wake`: for all `c ∈ M` in the wake of `u`, `u'`, off a finite set, all the pairs of the chain land together, `c` is
  inside the pair `0` and outside the pairs `1, …, N`. The sides are constant on the wake, since the parameter rays `2^i u`, `2^i u'`
  are not in it (`side_clopen`).
* `chain_bij`: `f_c^n` maps the side of the pair `i` bijectively onto the side of the pair `i + n`, without critical points.

This replaces the perturbation from a single parameter: no smallness of the wake is used, only the position of the angles.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- The dynamical ray `θ` of `f_c` lands at `w`. -/
abbrev Lands (c : ℂ) (θ : ℝ) (w : ℂ) : Prop := Tendsto (fun s : ℝ => dynRay c θ s) (𝓝[>] 1) (𝓝 w)

variable {c : ℂ}

lemma Lands.iterate (hc : c ∈ MandelbrotSet) {θ : ℝ} {w : ℂ} (h : Lands c θ w) (n : ℕ) :
    Lands c (2 ^ n * θ) ((fc c)^[n] w) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', show (2 : ℝ) ^ (n + 1) * θ = 2 * (2 ^ n * θ) by ring]
    exact tendsto_dynRay_double hc ih

/-! ## Preperiodic critical values -/

/-- The parameters at which the critical value is, after at most `n` steps, on a cycle of period dividing `q`. -/
def tailP (n q : ℕ) : Set ℂ := {c : ℂ | ∃ k ≤ n, (fc c)^[k + q] c = (fc c)^[k] c}

lemma finite_tailP (n : ℕ) {q : ℕ} (hq : 1 ≤ q) : (tailP n q).Finite := by
  have : tailP n q = ⋃ k ∈ Finset.range (n + 1), {c : ℂ | (fc c)^[k + q] c = (fc c)^[k] c} := by
    ext c; simp [tailP]
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_misiurewicz k hq

lemma tailP_mono {m n : ℕ} (h : m ≤ n) (q : ℕ) : tailP m q ⊆ tailP n q := fun _ ⟨k, hk, e⟩ => ⟨k, hk.trans h, e⟩

lemma mem_tailP {n q : ℕ} {α : ℂ} (hα : (fc c)^[q] α = α) (h : (fc c)^[n] c = α) : c ∈ tailP n q :=
  ⟨n, le_rfl, by rw [add_comm, Function.iterate_add_apply, h, hα]⟩

lemma fc_zero_eq (c : ℂ) : fc c 0 = c := by simp [fc]

/-- A point that falls on a cycle is neither the critical value nor precritical, unless `c` is in the finite tail. -/
lemma ne_and_deriv_ne_of_periodic_image {w α : ℂ} {n q : ℕ} (hα : (fc c)^[q] α = α) (hw : (fc c)^[n] w = α)
    (hc : c ∉ tailP n q) : c ≠ w ∧ deriv ((fc c)^[n]) w ≠ 0 := by
  refine ⟨fun e => hc (mem_tailP hα (e ▸ hw)), fun hd => ?_⟩
  obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c w n).1 hd
  have h1 := MLC.Foundations.Form.iterate_eq_of_critical c w hj.le h0
  rw [hw, show n - j = (n - j - 1) + 1 by omega, Function.iterate_succ_apply, fc_zero_eq] at h1
  exact hc (tailP_mono (by omega) q (mem_tailP hα h1.symm))

/-- If the critical value falls on a repelling cycle, its orbit does not contain the critical point. -/
lemma iterate_ne_zero_of_repelling {α : ℂ} {n q : ℕ} (hq : 1 ≤ q) (hα : (fc c)^[q] α = α) (h : (fc c)^[n] c = α)
    (hrep : 1 < ‖deriv ((fc c)^[q]) α‖) (j : ℕ) : (fc c)^[j] c ≠ 0 := by
  intro h0
  have hP : (fc c)^[j + 1] c = c := by rw [Function.iterate_succ_apply', h0, fc_zero_eq]
  have hPn : ((fc c)^[j + 1])^[n] c = c := Function.iterate_fixed hP n
  set i := (j + 1) * n + j - n with hi
  have h1 : (fc c)^[i] α = 0 := by
    rw [← h, ← Function.iterate_add_apply, show i + n = j + (j + 1) * n by
      have : n ≤ (j + 1) * n := Nat.le_mul_of_pos_left n (by omega)
      omega, Function.iterate_add_apply, Function.iterate_mul, hPn, h0]
  have h2 : deriv ((fc c)^[q * (i + 1)]) α = 0 :=
    (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c α _).2 ⟨i, by nlinarith, h1⟩
  have h3 : HasDerivAt ((fc c)^[q]) (deriv ((fc c)^[q]) α) α := (differentiable_iterate_fc c q α).hasDerivAt
  have h4 := HasDerivAt.iterate (n := i + 1) (hf := h3) (hx := hα)
  rw [← Function.iterate_mul] at h4
  rw [h4.deriv] at h2
  have := (pow_eq_zero_iff (by omega)).1 h2
  rw [this, norm_zero] at hrep
  linarith

lemma iterate_ne_self_of_repelling {α : ℂ} {n q : ℕ} (hq : 1 ≤ q) (hα : (fc c)^[q] α = α) (h : (fc c)^[n] c = α)
    (hrep : 1 < ‖deriv ((fc c)^[q]) α‖) (j : ℕ) : (fc c)^[j + 1] c ≠ c := by
  intro e
  refine iterate_ne_zero_of_repelling hq hα h hrep j ?_
  rw [Function.iterate_succ_apply', fc_eq] at e
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination e)

/-! ## Chains -/

/-- The angles of a chain: `2^N u`, `2^N u'` become periodic of period `q` after `r` more doublings. -/
structure ChainAngles (u u' : ℝ) (N r q : ℕ) : Prop where
  hq : 1 ≤ q
  lt : u < u'
  len : 2 ^ N * (u' - u) < 1
  per₁ : ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ (N + r) * u) = 2 ^ (N + r) * u + m
  per₂ : ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ (N + r) * u') = 2 ^ (N + r) * u' + m

/-- The last pair of the chain lands together, and falls on a repelling cycle after `r` steps. -/
def ChainTop (c : ℂ) (u u' : ℝ) (N r q : ℕ) : Prop :=
  ∃ v α : ℂ, Lands c (2 ^ N * u) v ∧ Lands c (2 ^ N * u') v ∧ Lands c (2 ^ (N + r) * u) α ∧ Lands c (2 ^ (N + r) * u') α ∧
    1 < ‖deriv ((fc c)^[q]) α‖

/-- The pair `i` of the chain lands together. -/
def ChainLand (c : ℂ) (u u' : ℝ) (i : ℕ) : Prop := ∃ w : ℂ, Lands c (2 ^ i * u) w ∧ Lands c (2 ^ i * u') w

/-- `c` is on the outer side of the pair `i`. -/
def ChainOpp (c : ℂ) (u u' : ℝ) (i : ℕ) : Prop := SideIn (2 ^ i * u') (2 ^ i * u + 1) (2 ^ i * u') (2 ^ i * u + 1) c

variable {u u' : ℝ} {N r q : ℕ}

namespace ChainAngles

lemma len_i (A : ChainAngles u u' N r q) {i : ℕ} (hi : i ≤ N) : 2 ^ i * u' < 2 ^ i * u + 1 := by
  have h1 : (2 : ℝ) ^ i ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hi
  nlinarith [A.lt, A.len]

lemma len_half (A : ChainAngles u u' N r q) {i : ℕ} (hi : i < N) : 2 ^ i * u' < 2 ^ i * u + 1 / 2 := by
  have := A.len_i hi
  rw [pow_succ] at this
  linarith

lemma lt_i (A : ChainAngles u u' N r q) (i : ℕ) : 2 ^ i * u < 2 ^ i * u' := by
  have := A.lt
  have : (0 : ℝ) < 2 ^ i := by positivity
  nlinarith

lemma per_i (A : ChainAngles u u' N r q) {i : ℕ} (hi : i ≤ N) :
    (∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ (N + r - i) * (2 ^ i * u)) = 2 ^ (N + r - i) * (2 ^ i * u) + m) ∧
      ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ (N + r - i) * (2 ^ i * u')) = 2 ^ (N + r - i) * (2 ^ i * u') + m := by
  have e : ∀ x : ℝ, 2 ^ (N + r - i) * (2 ^ i * x) = 2 ^ (N + r) * x := fun x => by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [e, e]
  exact ⟨A.per₁, A.per₂⟩

/-- **A step of the chain.** -/
theorem step (A : ChainAngles u u' N r q) (hc : c ∈ MandelbrotSet) {i : ℕ} (hi : i < N) (hO : ChainOpp c u u' (i + 1)) :
    ChainLand c u u' i := by
  obtain ⟨⟨m₁, h₁⟩, m₂, h₂⟩ := A.per_i hi.le
  refine exists_land_together_of_double hc (A.lt_i i) A.hq h₁ h₂ ?_
  unfold ChainOpp at hO
  rwa [show (2 : ℝ) ^ (i + 1) * u' = 2 * (2 ^ i * u') by ring, show (2 : ℝ) ^ (i + 1) * u = 2 * (2 ^ i * u) by ring] at hO

/-- The data of the pair `i` at a parameter off the finite tail. -/
theorem sideData (A : ChainAngles u u' N r q) (hc : c ∈ MandelbrotSet) (T : ChainTop c u u' N r q)
    (hcZ : c ∉ tailP (N + r) q) {i : ℕ} (hi : i ≤ N) (hL : ChainLand c u u' i) :
    SideData (2 ^ i * u) (2 ^ i * u') c := by
  obtain ⟨v, α, -, -, hα₁, hα₂, hrep⟩ := T
  obtain ⟨w, hw₁, hw₂⟩ := hL
  obtain ⟨m, hm⟩ := A.per₁
  have hfix : (fc c)^[q] α = α := iterate_fixed_of_landing hc hm hα₁
  have e : ∀ x : ℝ, 2 ^ (N + r - i) * (2 ^ i * x) = 2 ^ (N + r) * x := fun x => by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  obtain ⟨⟨m₁, h₁⟩, m₂, h₂⟩ := A.per_i hi
  obtain ⟨hne, hd⟩ := ne_and_deriv_ne_of_periodic_image hfix
    (tendsto_nhds_unique (hw₁.iterate hc (N + r - i)) (by rw [e]; exact hα₁))
    fun h => hcZ (tailP_mono (show N + r - i ≤ N + r by omega) q h)
  exact ⟨α, w, N + r - i, q, m₁, m₂, A.hq, h₁, h₂, by rw [e]; exact hα₁, by rw [e]; exact hα₂, hrep, hw₁, hw₂, hd, hne⟩

end ChainAngles

/-! ## Parameter rays that land together -/

/-- In the plane of `f_y`, `y` the landing point of its own ray `φ = u` or `φ = u'`, the rays `u`, `u'` land together at `y`. -/
theorem dynRays_land_of_chain (A : ChainAngles u u' N r q) {y : ℂ} (hy : y ∈ MandelbrotSet) (T : ChainTop y u u' N r q) {φ : ℝ}
    (hφ : φ = u ∨ φ = u') (hφy : Lands y φ y) (hnp : ∀ j, (fc y)^[j + 1] y ≠ y)
    (hap : ∀ i, 1 ≤ i → i ≤ N → ∃ m : ℤ, 2 ^ i * u' < φ + m ∧ φ + m < 2 ^ i * u + 1) :
    Lands y u y ∧ Lands y u' y := by
  have hψ := isInvBottcher_psiU hy
  have H : ∀ d, d ≤ N → ChainLand y u u' (N - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨v, -, h₁, h₂, -⟩ := T
      exact ⟨v, h₁, h₂⟩
    | succ d ih =>
      intro hd
      obtain ⟨w, hw₁, hw₂⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, N - d = i + 1 := ⟨N - d - 1, by omega⟩
      rw [show N - (d + 1) = i by omega]
      rw [hi] at hw₁ hw₂
      refine A.step hy (by omega) ?_
      obtain ⟨m, h1, h2⟩ := hap (i + 1) (by omega) (by omega)
      have hyw : y ≠ w := by
        have := hφy.iterate hy (i + 1)
        intro e
        rcases hφ with rfl | rfl
        · exact hnp i ((tendsto_nhds_unique this hw₁).trans e.symm)
        · exact hnp i ((tendsto_nhds_unique this hw₂).trans e.symm)
      exact sideIn_iff_ptSide.2 ⟨w, tendsto_extRay_of_dynRay hw₂, tendsto_extRay_add_one (tendsto_extRay_of_dynRay hw₁),
        hψ.ptSide_of_landing (by linarith [A.lt_i (i + 1)]) (tendsto_extRay_of_dynRay hw₂) h1 h2
          (tendsto_extRay_add_int m (tendsto_extRay_of_dynRay hφy)) hyw⟩
  obtain ⟨w, hw₁, hw₂⟩ := H N le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hw₁ hw₂
  rcases hφ with rfl | rfl
  · have e := tendsto_nhds_unique hφy hw₁
    rw [← e] at hw₂
    exact ⟨hφy, hw₂⟩
  · have e := tendsto_nhds_unique hφy hw₂
    rw [← e] at hw₁
    exact ⟨hw₁, hφy⟩

/-- **If one of the parameter rays `u`, `u'` lands at `y`, both do.** -/
theorem paraRays_land_of_chain (A : ChainAngles u u' N r q) {y : ℂ} (T : ChainTop y u u' N r q) {φ : ℝ}
    (hφ : φ = u ∨ φ = u') (hφy : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 y))
    (hap : ∀ i, 1 ≤ i → i ≤ N → ∃ m : ℤ, 2 ^ i * u' < φ + m ∧ φ + m < 2 ^ i * u + 1) :
    Tendsto (paraRay u) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay u') (𝓝[>] 1) (𝓝 y) := by
  have hy := mem_mandelbrot_of_tendsto hφy
  obtain ⟨v, α, hv₁, hv₂, hα₁, hα₂, hrep⟩ := T
  obtain ⟨m₁, h₁⟩ := A.per₁
  obtain ⟨m₂, h₂⟩ := A.per₂
  have hfix : (fc y)^[q] α = α := iterate_fixed_of_landing hy h₁ hα₁
  have hd : Lands y φ y ∧ (fc y)^[N + r] y = α := by
    rcases hφ with rfl | rfl
    · have := dynRay_lands_at_paraRay_landing A.hq (by rw [pow_add, mul_right_comm, mul_comm, h₁]) hφy hα₁ hrep
      exact ⟨this, tendsto_nhds_unique (Lands.iterate hy this (N + r)) hα₁⟩
    · have := dynRay_lands_at_paraRay_landing A.hq (by rw [pow_add, mul_right_comm, mul_comm, h₂]) hφy hα₂ hrep
      exact ⟨this, tendsto_nhds_unique (Lands.iterate hy this (N + r)) hα₂⟩
  obtain ⟨hd, hα⟩ := hd
  obtain ⟨g₁, g₂⟩ := dynRays_land_of_chain A hy ⟨v, α, hv₁, hv₂, hα₁, hα₂, hrep⟩ hφ hd
    (iterate_ne_self_of_repelling A.hq hfix hα hrep) hap
  have hd0 : deriv ((fc y)^[N + r]) y ≠ 0 := fun h0 => by
    obtain ⟨j, -, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff y y _).1 h0
    exact iterate_ne_zero_of_repelling A.hq hfix hα hrep j h0
  exact ⟨paraRay_lands_of_dynRay_lands hy A.hq h₁ g₁ (by rwa [hα]) hd0,
    paraRay_lands_of_dynRay_lands hy A.hq h₂ g₂ (by rwa [hα]) hd0⟩

/-! ## The chain over a wake -/

/-- **The chain over the wake of its first pair**, off a finite set `Z` such that the pairs that land together at `c ∉ Z` have `SideData`. -/
theorem chain_of_wake_of_sideData (A : ChainAngles u u' N r q) {y : ℂ} (h₁ : Tendsto (paraRay u) (𝓝[>] 1) (𝓝 y))
    (h₂ : Tendsto (paraRay u') (𝓝[>] 1) (𝓝 y)) (hT : ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → ChainTop c u u' N r q)
    (hap : ∀ i, 1 ≤ i → i ≤ N → ∃ m : ℤ, 2 ^ i * u' ≤ u + m ∧ u' + m ≤ 2 ^ i * u + 1) {Z : Set ℂ} (hZf : Z.Finite)
    (hS : ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → c ∉ Z → ∀ i ≤ N, ChainLand c u u' i → SideData (2 ^ i * u) (2 ^ i * u') c) :
    ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → c ∉ Z →
      (∀ i ≤ N, ChainLand c u u' i) ∧ (∀ i, 1 ≤ i → i ≤ N → ChainOpp c u u' i) ∧ SideIn u u' u u' c ∧ SideData u u' c := by
  have h12 := A.lt
  have h21 : u' < u + 1 := by simpa using A.len_i (Nat.zero_le N)
  have hyM := mem_mandelbrot_of_tendsto h₁
  have hV : IsPreconnected (wake u u' y \ Z) :=
    IsPreconnected.diff_finite_of_isOpen (isOpen_wake h₁ h₂) isPreconnected_wake hZf
  -- the outer sides, from the landing of the pair
  have hopp : ∀ i, 1 ≤ i → i ≤ N → (∀ c ∈ MandelbrotSet, c ∈ wake u u' y → c ∉ Z → ChainLand c u u' i) →
      ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → c ∉ Z → ChainOpp c u u' i := by
    intro i hi1 hiN hL c hcM hcW hcZ
    obtain ⟨m, hm1, hm2⟩ := hap i hi1 hiN
    have hl := A.lt_i i
    have hl' := A.len_i hiN
    have hoff : ∀ c ∈ wake u u' y \ Z, c ∉ MandelbrotSet → ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c →
        ∀ m' : ℤ, ξ ≠ 2 ^ i * u + m' ∧ ξ ≠ 2 ^ i * u' + m' := by
      intro c hc hcM ξ t ht hξ m'
      have hsec : c ∈ paraSector u u' := by rw [← wake_diff_M h₁ h₂ h12 h21]; exact ⟨hc.1, hcM⟩
      obtain ⟨⟨φ, t'⟩, ⟨⟨hφ1, hφ2⟩, ht'⟩, hφc⟩ := hsec
      have ht' : 1 < t' := ht'
      have hφ1 : u < φ := hφ1
      have hφ2 : φ < u' := hφ2
      obtain ⟨-, k, hk⟩ := (paraRay_eq_iff' ht' ht).1 (hφc.trans hξ.symm)
      have hx := not_exists_int_add_eq_of_lt' hl (x := φ + m) ⟨by linarith, by linarith⟩
      constructor
      · intro e
        exact hx.1 (m' + k + m) (by push_cast; linarith)
      · intro e
        exact hx.2 (m' + k + m) (by push_cast; linarith)
    obtain ⟨t, ht, htZ⟩ := exists_paraRay_not_mem_finite ((u + u') / 2) hZf
    have htW : paraRay ((u + u') / 2) t ∈ wake u u' y :=
      paraSector_subset_wake h12 h21 hyM ⟨(_, t), ⟨⟨by show u < _; linarith, by show _ < u'; linarith⟩, ht⟩, rfl⟩
    have sB : SideOn (2 ^ i * u) (2 ^ i * u') (2 ^ i * u') (2 ^ i * u + 1) (paraRay ((u + u') / 2) t) :=
      Or.inr ⟨paraRay_mem ht, _, t, ht, rfl, m, by linarith, by linarith⟩
    rcases side_clopen hl hl' hV (fun a ha haM => hS a haM ha.1 ha.2 i hiN (hL a haM ha.1 ha.2)) hoff with h | h
    · exact (sideOn_disjoint hl hl' (h _ ⟨htW, htZ⟩) sB).elim
    · have := (h c ⟨hcW, hcZ⟩).resolve_right fun h => h.1 hcM
      obtain ⟨-, w, φ, s, hw₁, hw₂, hs, hφ1, hφ2, hJ⟩ := this
      refine sideIn_iff_ptSide.2 ⟨w, tendsto_extRay_of_dynRay hw₂, tendsto_extRay_add_one (tendsto_extRay_of_dynRay hw₁),
        φ, s, hs, hφ1, hφ2, ?_⟩
      rwa [rayGraph_opposite]
  have hland : ∀ d, d ≤ N → ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → c ∉ Z → ChainLand c u u' (N - d) := by
    intro d
    induction d with
    | zero =>
      intro _ c hcM hcW _
      obtain ⟨v, -, a, b, -⟩ := hT c hcM hcW
      exact ⟨v, a, b⟩
    | succ d ih =>
      intro hd c hcM hcW hcZ
      obtain ⟨i, hi⟩ : ∃ i, N - d = i + 1 := ⟨N - d - 1, by omega⟩
      have ih := ih (by omega)
      rw [hi] at ih
      rw [show N - (d + 1) = i by omega]
      exact A.step hcM (by omega) (hopp (i + 1) (by omega) (by omega) ih c hcM hcW hcZ)
  have hland' : ∀ i ≤ N, ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → c ∉ Z → ChainLand c u u' i := fun i hi => by
    have := hland (N - i) (by omega)
    rwa [show N - (N - i) = i by omega] at this
  have hD : ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → c ∉ Z → SideData u u' c := fun c hcM hcW hcZ => by
    simpa using hS c hcM hcW hcZ 0 (Nat.zero_le N) (hland' 0 (Nat.zero_le N) c hcM hcW hcZ)
  exact fun c hcM hcW hcZ => ⟨fun i hi => hland' i hi c hcM hcW hcZ, fun i h1 hi => hopp i h1 hi (hland' i hi) c hcM hcW hcZ,
    sideIn_of_wake h₁ h₂ h12 le_rfl le_rfl h21 hZf hD c hcM hcW hcZ, hD c hcM hcW hcZ⟩

/-- The chain over the wake of its first pair, off the finite tail. -/
theorem chain_of_wake (A : ChainAngles u u' N r q) {y : ℂ} (h₁ : Tendsto (paraRay u) (𝓝[>] 1) (𝓝 y))
    (h₂ : Tendsto (paraRay u') (𝓝[>] 1) (𝓝 y)) (hT : ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → ChainTop c u u' N r q)
    (hap : ∀ i, 1 ≤ i → i ≤ N → ∃ m : ℤ, 2 ^ i * u' ≤ u + m ∧ u' + m ≤ 2 ^ i * u + 1) :
    ∀ c ∈ MandelbrotSet, c ∈ wake u u' y → c ∉ tailP (N + r) q →
      (∀ i ≤ N, ChainLand c u u' i) ∧ (∀ i, 1 ≤ i → i ≤ N → ChainOpp c u u' i) ∧ SideIn u u' u u' c ∧ SideData u u' c :=
  chain_of_wake_of_sideData A h₁ h₂ hT hap (finite_tailP _ A.hq) fun c hcM hcW hcZ _ hi hL => A.sideData hcM (hT c hcM hcW) hcZ hi hL

/-! ## The maps between the sides -/

/-- The side of the pair `i` of the chain, landing at `w`. -/
def chainSide (c : ℂ) (u u' : ℝ) (i : ℕ) (w : ℂ) : Set ℂ := {p | PtSide (psiU c) (2 ^ i * u) (2 ^ i * u') w p}

/-- **`f_c^n` maps the side of the pair `i` bijectively onto the side of the pair `i + n`**, without critical points. -/
theorem ChainAngles.bij (A : ChainAngles u u' N r q) (hc : c ∈ MandelbrotSet) {w : ℕ → ℂ}
    (hw : ∀ i ≤ N, Lands c (2 ^ i * u) (w i) ∧ Lands c (2 ^ i * u') (w i)) {i : ℕ} (n : ℕ) (hn : i + n ≤ N) :
    (fc c)^[n] '' chainSide c u u' i (w i) = chainSide c u u' (i + n) (w (i + n)) ∧
      InjOn (fc c)^[n] (chainSide c u u' i (w i)) ∧ ∀ p ∈ chainSide c u u' i (w i), deriv ((fc c)^[n]) p ≠ 0 := by
  have hψ := isInvBottcher_psiU hc
  induction n with
  | zero => refine ⟨by simp, by simp [injOn_id], fun p _ => by simp⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    set j := i + n with hj
    have hjN : j < N := by omega
    have l₁ := tendsto_extRay_of_dynRay (hw j hjN.le).1
    have l₂ := tendsto_extRay_of_dynRay (hw j hjN.le).2
    have hfw : fc c (w j) = w (j + 1) := by
      have := tendsto_dynRay_double hc (hw j hjN.le).1
      rw [show 2 * (2 ^ j * u) = 2 ^ (j + 1) * u by ring] at this
      exact tendsto_nhds_unique this (hw (j + 1) (by omega)).1
    have him := image_fc_ptSide hψ hc (A.lt_i j) (A.len_half hjN) l₁ l₂
    rw [hfw, show 2 * (2 ^ j * u) = 2 ^ (j + 1) * u by ring, show 2 * (2 ^ j * u') = 2 ^ (j + 1) * u' by ring] at him
    have hinj := injOn_fc_ptSide hψ hc (A.len_half hjN) l₁ l₂
    have hmaps : ∀ p ∈ chainSide c u u' i (w i), (fc c)^[n] p ∈ chainSide c u u' j (w j) := fun p hp =>
      h1 ▸ mem_image_of_mem _ hp
    refine ⟨?_, ?_, fun p hp hd => ?_⟩
    · rw [Function.iterate_succ', image_comp, h1]
      exact him
    · rw [Function.iterate_succ']
      exact InjOn.comp hinj h2 hmaps
    · obtain ⟨k, hk, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c p _).1 hd
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h3 p hp ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c p _).2 ⟨k, hk, h0⟩)
      · have := hmaps p hp
        rw [h0] at this
        exact PtSide.not_neg_of_lt hψ hc (A.len_half hjN) l₁ l₂ this (by rw [neg_zero]; exact this)

end

end MLC.Quadratic

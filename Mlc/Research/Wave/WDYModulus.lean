import Mlc.Research.Wave.WDYTower
import Mlc.Research.Wave.WDYQuadratic
/-!
# The moduli of the levels

The modulus `mod⁺(f) = mod(V ∖ K_f)` of a quadratic-like level is, in this development, the extremal
width of the `C¹` loops of `V ∖ K_f` that separate `K_f` from the complement of `V`
(`PolynomialLike.modulus`, `Mlc/Research/LevelTower.lean`). This module proves what the loops give.

* **Monotonicity (Grötzsch).** The modulus grows with the range domain and decreases with the filled set
  (`extWidth_loopFamily_mono_cod`, `extWidth_loopFamily_anti_filled`).
* **Positivity from a round collar** (`ofReal_le_extWidth_of_round`): if `K ⊆ B̄(w, r)` and
  `B̄(w, R) ⊆ V` with `r < R`, the modulus is at least `log (R/r) / 2π`.
* **Finiteness from two points** (`extWidth_loopFamily_le_of_two_points`): if `K` contains two points at
  distance `δ` and `V` lies in a disc of radius `R`, the modulus is at most
  `2π log (4 (R + δ) / δ) / (log 2)²`. The proof is the one of `ConnectedNest.sum_extWidth_loops_le`
  for a single annulus: the metric `1 / |z - c|` on a ring has area at most `2π log (4 (R + δ) / δ)` and
  every loop of the family has length at least `log 2` for it.
* **Two points in `K_f`** (`QuadraticLike.exists_filled_ne_zero`): if the critical point `0` does not
  escape from a quadratic-like map, its filled Julia set has a second point. A one-point filled Julia
  set would make `0` a superattracting fixed point whose neighbourhood lies in `K_f`.
* **Level `0` of every `c`**: the quadratic-like map `quadraticLike c R hR` has a positive finite modulus
  (`modulus_quadraticLike_pos`, `modulus_quadraticLike_lt_top`), at least `log (R'/R c) / 2π` for every
  `R c < R' < R`.
* **Theorem `canonicalLevelTower_of_collars`**: an infinite chain whose levels have a bounded range
  domain and a round collar (`K_k ⊆ B̄(w_k, r_k)`, `B̄(w_k, R_k) ⊆ V_k`) has a canonical level tower.

Not proved: that every level of a chain has a collar. For a general simply connected `V_k ⊇ K_k` it
follows from the Riemann mapping theorem (a conformal map `ψ` of the disc onto `V_k` gives a collar of
dilatation `1` in the sense of `IsCollar`), which is not in Mathlib; it is the node `FD.3.2`.
-/

namespace MLC.Research.WDY

open MeasureTheory ENNReal Set Metric Filter Topology Real MLC.Quadratic MLC.Research

noncomputable section

/-! ### Monotonicity -/

/-- **The modulus grows with the range domain.** -/
theorem extWidth_loopFamily_mono_cod {K V V' : Set ℂ} (h : V ⊆ V') :
    extWidth volume (loopFamily (V \ K) K V) ≤ extWidth volume (loopFamily (V' \ K) K V') :=
  extWidth_mono (loopFamily_mono (sdiff_subset_sdiff_left h) subset_rfl h)

/-- **The modulus decreases with the filled set.** -/
theorem extWidth_loopFamily_anti_filled {K K' V : Set ℂ} (h : K' ⊆ K) :
    extWidth volume (loopFamily (V \ K) K V) ≤ extWidth volume (loopFamily (V \ K') K' V) :=
  extWidth_mono (loopFamily_mono (sdiff_subset_sdiff_right h) h subset_rfl)

/-! ### Positivity from a round collar -/

/-- **A round collar bounds the modulus from below.** If `K ⊆ B̄(w, r)` and `B̄(w, R) ⊆ V` with
`0 < r < R`, the loops of `V ∖ K` that separate `K` from the complement of `V` have extremal width at
least `log (R/r) / 2π`: the circles `|z - w| = s`, `r < s ≤ R`, are such loops. -/
theorem ofReal_le_extWidth_of_round {K V : Set ℂ} {w : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hK : K ⊆ closedBall w r) (hV : closedBall w R ⊆ V) :
    ENNReal.ofReal (Real.log (R / r) / (2 * π)) ≤ extWidth volume (loopFamily (V \ K) K V) := by
  refine extWidth_loopFamily_ge_radii (c := w) hr hrR
    (fun z hz => mem_closedBall_iff_norm.1 (hK hz))
    (fun w' hw' => ?_) (fun s hs t => ?_)
  · by_contra hlt
    push Not at hlt
    exact hw' (hV (mem_closedBall_iff_norm.2 (by linarith)))
  · have hn : ‖circleLoop s t‖ = s := norm_pol (hr.trans hs.1).le _
    refine ⟨hV ?_, fun hmem => ?_⟩
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left, hn]
      exact hs.2
    · have := mem_closedBall_iff_norm.1 (hK hmem)
      rw [add_sub_cancel_left, hn] at this
      linarith [hs.1]

/-! ### Finiteness from two points -/

/-- **The modulus is finite if `K` has two points.** `K ⊆ V ⊆ B̄(c, R)`, `c, z ∈ K` and `δ ≤ |z - c|`:
the loops of `V ∖ K` that separate `K` from the complement of `V` have extremal width at most
`2π log (4 (R + δ) / δ) / (log 2)²`. -/
theorem extWidth_loopFamily_le_of_two_points {K V : Set ℂ} {c z : ℂ} {R δ : ℝ} (hδ : 0 < δ)
    (hKV : K ⊆ V) (hV : V ⊆ closedBall c R) (hc : c ∈ K) (hz : z ∈ K) (hzδ : δ ≤ dist z c) :
    extWidth volume (loopFamily (V \ K) K V) ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (4 * (R + δ) / δ)) /
        ENNReal.ofReal (Real.log 2) ^ 2 := by
  have hR0 : 0 ≤ R := dist_nonneg.trans (mem_closedBall.1 (hV (hKV hc)))
  have hr : 0 < δ / 2 := by positivity
  have h2r : 2 * (δ / 2) ≤ R + δ := by linarith
  have hrR : δ / 2 ≤ R + δ := by linarith
  have hzc : z ≠ c := fun h => by
    rw [h, dist_self] at hzδ
    linarith
  have hzδ' : δ ≤ ‖z - c‖ := by rwa [dist_eq_norm] at hzδ
  have hlen : ENNReal.ofReal (Real.log 2) ≤
      minLength (ringMetric c (δ / 2) (R + δ)) (loopFamily (V \ K) K V) := by
    refine le_minLength fun μ hμ => ?_
    obtain ⟨γ, hγ, hA, hsep, rfl⟩ := hμ
    have hne : ∀ t, γ t ≠ c := fun t h => (hA t).2 (h ▸ hc)
    have hin : ∀ t, ‖γ t - c‖ ≤ R + δ := fun t => by
      have h := mem_closedBall.1 (hV (hA t).1)
      rw [dist_eq_norm] at h
      linarith
    have hbdd : Bornology.IsBounded V := isBounded_closedBall.subset hV
    have hcov : ∀ z ∈ K, ∀ u : ℂ, ‖u‖ = 1 →
        ∃ t : ℝ, ∃ s : ℝ, 0 < s ∧ γ t = z + (s : ℂ) * u := fun z hz u hu =>
      hsep.exists_ray hbdd (fun s => (hA s).2) hz hu
    obtain ⟨u, hu, hnorm⟩ := exists_unit_norm_add hzc
    obtain ⟨b, s, hs, hγb⟩ := hcov z hz u hu
    refine log_two_le_rhoLength_of_cover hγ hr h2r hne hin (hcov c hc) (b := b) ?_
    rw [hγb, hnorm s hs]
    linarith
  have harea : rhoArea volume (ringMetric c (δ / 2) (R + δ)) ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (4 * (R + δ) / δ)) := by
    refine (rhoArea_ringMetric_le c hr hrR).trans (le_of_eq ?_)
    rw [show 2 * (R + δ) / (δ / 2) = 4 * (R + δ) / δ by field_simp; ring]
  have hfin : ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (4 * (R + δ) / δ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hκ : ENNReal.ofReal (Real.log 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne'
  have h1 := ratio_le_extLength (m := volume) (Γ := loopFamily (V \ K) K V)
    (measurable_ringMetric c (δ / 2) (R + δ)) (harea.trans_lt hfin.lt_top)
  have h2 := le_trans (ENNReal.div_le_div (pow_le_pow_left' hlen 2) harea) h1
  unfold extWidth
  refine (ENNReal.inv_le_inv.2 h2).trans (le_of_eq ?_)
  rw [ENNReal.inv_div (Or.inl hfin) (Or.inr hκ)]

theorem extWidth_loopFamily_lt_top_of_two_points {K V : Set ℂ} {c z : ℂ} {R δ : ℝ} (hδ : 0 < δ)
    (hKV : K ⊆ V) (hV : V ⊆ closedBall c R) (hc : c ∈ K) (hz : z ∈ K) (hzδ : δ ≤ dist z c) :
    extWidth volume (loopFamily (V \ K) K V) < ⊤ := by
  refine lt_of_le_of_lt (extWidth_loopFamily_le_of_two_points hδ hKV hV hc hz hzδ) ?_
  refine ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
  exact (pow_ne_zero 2 (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne')

namespace PolynomialLike

variable {d : ℕ} (f : PolynomialLike d)

/-- **A round collar gives a positive modulus.** -/
theorem modulus_pos_of_round {w : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hK : f.filled ⊆ closedBall w r) (hV : closedBall w R ⊆ f.cod) : 0 < f.modulus := by
  have h := ofReal_le_extWidth_of_round hr hrR hK hV
  refine lt_of_lt_of_le ?_ h
  refine ENNReal.ofReal_pos.2 (div_pos (Real.log_pos ((one_lt_div hr).2 hrR)) (by positivity))

/-- **Two points of the filled Julia set and a bounded range domain give a finite modulus.** -/
theorem modulus_lt_top_of_two_points (hbdd : Bornology.IsBounded f.cod) {a b : ℂ} (ha : a ∈ f.filled)
    (hb : b ∈ f.filled) (hab : a ≠ b) : f.modulus < ⊤ := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall a
  exact extWidth_loopFamily_lt_top_of_two_points (dist_pos.2 hab.symm) f.filled_subset_cod hR ha hb
    le_rfl

end PolynomialLike

/-! ### A second point in the filled Julia set -/

/-- **The critical point is not the only point of the filled Julia set.** If the orbit of `0` stays in a
quadratic-like map, its filled Julia set has a point other than `0`. Otherwise `0` is a fixed point whose
only preimage is `0`, so it is a double zero of `f`, `f'(0) = 0`, and the points near `0` are
contracted by `f` and stay in the domain: they lie in `K_f`. -/
theorem QuadraticLike.exists_filled_ne_zero (f : QuadraticLike) (h0 : (0 : ℂ) ∈ f.filled) :
    ∃ a ∈ f.filled, a ≠ 0 := by
  by_contra hall
  push Not at hall
  have hf0 : f.toFun 0 = 0 := hall _ (f.mapsTo_filled h0)
  have hfib : {z | z ∈ f.dom ∧ f.toFun z = 0} = {0} := by
    ext z
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hz, hz0⟩
      exact hall z (f.mem_filled_of_map hz (hz0 ▸ h0))
    · rintro rfl
      exact ⟨h0.1, hf0⟩
  have hmult := f.degree 0 (f.filled_subset_cod h0)
  unfold fiberMult at hmult
  rw [hfib, finsum_mem_singleton] at hmult
  have hderiv : deriv f.toFun 0 = 0 := by
    by_contra hd
    have h1 := (f.analyticAt h0.1).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
    rw [hf0] at h1
    rw [h1] at hmult
    norm_num at hmult
  have hda : HasDerivAt f.toFun 0 0 := by
    have := (f.differentiableAt h0.1).hasDerivAt
    rwa [hderiv] at this
  have hlo := hda.isLittleO
  have hev1 := hlo.def (by norm_num : (0 : ℝ) < 1 / 2)
  have hev2 : ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ f.dom := f.isOpen_dom.mem_nhds h0.1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
  have hcontract : ∀ x : ℂ, ‖x‖ < ε → ‖f.toFun x‖ ≤ ‖x‖ / 2 := by
    intro x hx
    have := (hball (by simpa using hx)).1
    simp [hf0] at this
    linarith
  have hmem : ∀ n : ℕ, ∀ x : ℂ, ‖x‖ < ε → ‖f.toFun^[n] x‖ < ε := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      refine ih _ ?_
      have := hcontract x hx
      linarith [norm_nonneg x]
  have hx : ((ε / 2 : ℝ) : ℂ) ∈ f.filled := by
    have hnorm : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (f.mem_filled_iff).2 fun n => ?_
    have := hmem n _ (by rw [hnorm]; linarith)
    exact (hball (by simpa using this)).2
  have := hall _ hx
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  exact hne this

/-! ### Level `0` -/

/-- **The filled Julia set `K c` has two points.** A fixed point `p` of `f_c` and its negative `-p` lie in
it, and for `c = 0` the points `0` and `1` do. -/
theorem exists_two_points_K (c : ℂ) : ∃ a b : ℂ, a ∈ K c ∧ b ∈ K c ∧ a ≠ b := by
  obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 4 - c) (two_pos : 0 < 2)
  -- the fixed point `1/2 + p` of `f_c`
  have hfix : fc c (1 / 2 + p) = 1 / 2 + p := by
    simp only [fc]
    linear_combination hp
  have hbd : ∀ q : ℂ, fc c q = q → q ∈ K c := by
    intro q hq
    refine ⟨‖q‖, fun n => ?_⟩
    have : orbit c q n = q := by
      induction n with
      | zero => rfl
      | succ n ih => rw [orbit_succ, ih, hq]
    rw [this]
  have hneg : ∀ q : ℂ, fc c q = q → fc c (-q) = q := by
    intro q hq
    simp only [fc] at hq ⊢
    rw [neg_sq]
    exact hq
  have hKneg : ∀ q : ℂ, fc c q = q → -q ∈ K c := by
    intro q hq
    refine ⟨max ‖q‖ ‖-q‖, fun n => ?_⟩
    cases n with
    | zero => exact le_max_right _ _
    | succ n =>
      have : orbit c (-q) (n + 1) = q := by
        induction n with
        | zero => simp [hneg q hq]
        | succ n ih => rw [orbit_succ, ih, hq]
      rw [this]
      exact le_max_left _ _
  by_cases hq0 : (1 / 2 + p : ℂ) = 0
  · -- then `c = 0`: the fixed point is `0`, and `1` is fixed as well
    have hc : c = 0 := by
      have h1 := hfix
      simp only [fc] at h1
      rw [hq0] at h1
      simpa using h1
    subst hc
    refine ⟨0, 1, hbd 0 (by simp [fc]), hbd 1 (by simp [fc]), zero_ne_one⟩
  · exact ⟨1 / 2 + p, -(1 / 2 + p), hbd _ hfix, hKneg _ hfix, fun h => hq0 (by
      have : (2 : ℂ) * (1 / 2 + p) = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero)⟩

variable {c : ℂ} {R : ℝ} (hR : MLC.Quadratic.R c < R)

theorem K_subset_closedBall (c : ℂ) : K c ⊆ closedBall 0 (MLC.Quadratic.R c) := fun z hz => by
  rw [mem_closedBall_zero_iff]
  simpa using (mem_filled_julia_iff_orbit_le_escape_radius c z).1 hz 0

/-- **The modulus of level `0` is positive.** For every `R c < R' < R` it is at least
`log (R'/R c) / 2π`. -/
theorem modulus_quadraticLike_pos : 0 < (quadraticLike c R hR).modulus := by
  have hRc : 0 < MLC.Quadratic.R c := lt_of_lt_of_le zero_lt_two (R_ge_two c)
  refine (quadraticLike c R hR).modulus_pos_of_round (w := 0) (r := MLC.Quadratic.R c)
    (R := (MLC.Quadratic.R c + R) / 2) hRc (by linarith) ?_ ?_
  · rw [filled_quadraticLike hR]
    exact K_subset_closedBall c
  · intro z hz
    rw [quadraticLike_cod, mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hz
    linarith

/-- **The modulus of level `0` is finite.** -/
theorem modulus_quadraticLike_lt_top : (quadraticLike c R hR).modulus < ⊤ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_two_points_K c
  refine (quadraticLike c R hR).modulus_lt_top_of_two_points ?_ (a := a) (b := b)
    (by rwa [filled_quadraticLike hR]) (by rwa [filled_quadraticLike hR]) hab
  exact isBounded_ball

/-! ### A canonical level tower for a chain with collars -/

/-- **A chain with round collars has a canonical level tower.** For an infinite chain whose levels have a
bounded range domain and a round collar `K_k ⊆ B̄(w_k, r_k)`, `B̄(w_k, R_k) ⊆ V_k` with `r_k < R_k`, every
level has a positive finite modulus (positive by the collar, finite because the filled Julia set has two
points), so `CanonicalLevelTower c T` holds for the level tower `T` of the chain. -/
theorem canonicalLevelTower_of_collars {c : ℂ} (C : RenormalizationChain c) (hinf : C.len = ⊤)
    (hbdd : ∀ k, Bornology.IsBounded (C.level k).cod)
    (hcollar : ∀ k, ∃ (w : ℂ) (r R : ℝ), 0 < r ∧ r < R ∧ (C.level k).filled ⊆ closedBall w r ∧
      closedBall w R ⊆ (C.level k).cod) :
    ∃ T : LevelTower, CanonicalLevelTower c T := by
  refine canonicalLevelTower_of_moduli C hinf (fun k => ?_) (fun k => ?_)
  · obtain ⟨w, r, R, hr, hrR, hK, hV⟩ := hcollar k
    exact (C.level k).modulus_pos_of_round hr hrR hK hV
  · have h0 : (0 : ℂ) ∈ (C.level k).filled := C.zero_mem_filled k (by simp [hinf])
    obtain ⟨a, ha, ha0⟩ := (C.level k).exists_filled_ne_zero h0
    exact (C.level k).modulus_lt_top_of_two_points (hbdd k) ha h0 ha0

end

end MLC.Research.WDY

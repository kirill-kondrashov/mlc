import Mlc.Research.YoccozStar
import Mlc.Research.MainCardioid

/-!
# The star outside `M`

Let `c = R_ξ(r) ∉ M`, and let all the angles `2^i a` be in one half of the circle cut by `ξ/2`, `ξ/2 + 1/2`. Then `f_c` has a star of the angles
`2^i a` (`exists_star_of_exterior`). A star is unique (`Star.unique`).

Proof of the existence. Off the part `R` of the ray `ξ` from `c` to infinity there are two branches `±Q` of the inverse of `f_c`
(`exists_exterior_branch`). One of them pulls the rays `2^i a` back below the critical level. It maps the domain `{G < G(c)}` into itself, and it fixes one of
the two fixed points of `f_c`, which are repelling because `c ∉ M`. So its iterates converge to this point, uniformly on compact sets.

Part of `docs/plans/yoccoz_theorem.md`, step Y2. By hand: classical.
-/

open Complex Filter Topology Set Metric
open scoped Real
open MLC.Research.WG1

namespace MLC.Quadratic

noncomputable section

variable {c α α' : ℂ} {a : ℝ} {p : ℕ} {E E' : ℕ → ℝ → ℂ}

/-- **A star is unique.** -/
theorem Star.unique (h : Star c a p E α) (h' : Star c a p E' α') : α = α' ∧ ∀ i s, 1 < s → E i s = E' i s := by
  have key : ∀ n i s, 1 < s → eG c < s ^ 2 ^ n → E i s = E' i s := by
    intro n
    induction n with
    | zero => exact fun i s _ h2 => by rw [pow_zero, pow_one] at h2; rw [h.eq i s h2, h'.eq i s h2]
    | succ n ih =>
      intro i s h1 h2
      set J : Set ℝ := {t | 1 < t ∧ eG c < t ^ 2 ^ (n + 1)} with hJ
      have hJc : IsPreconnected J := by
        refine OrdConnected.isPreconnected ⟨fun x hx y _ z hz => ⟨hx.1.trans_le hz.1, hx.2.trans_le ?_⟩⟩
        exact pow_le_pow_left₀ (by linarith [hx.1]) hz.1 _
      have hG := one_le_eG c
      have hJ2 : eG c + 1 ∈ J := ⟨by linarith, (lt_add_one _).trans_le (le_self_pow₀ (by linarith) (by positivity))⟩
      refine hJc.eq_of_sq_eq (f := E i) (g := E' i) ((h.cont i).mono fun t ht => ht.1) ((h'.cont i).mono fun t ht => ht.1)
        (fun t ht => ?_) (fun {t} ht => h'.ne i t ht.1) hJ2 (by rw [h.eq _ _ (lt_add_one _), h'.eq _ _ (lt_add_one _)]) ⟨h1, h2⟩
      have q1 := h.step i t ht.1
      have q2 := h'.step i t ht.1
      have q3 := ih (i + 1) (t ^ 2) (one_lt_pow₀ ht.1 two_ne_zero) (by have := ht.2; rwa [pow_succ', pow_mul] at this)
      rw [q3, ← q2, fc_eq, fc_eq] at q1
      show E i t ^ 2 = E' i t ^ 2
      linear_combination q1
  have hE : ∀ i s, 1 < s → E i s = E' i s := fun i s hs => by
    obtain ⟨n, hn⟩ := exists_pow_gt hs (eG c)
    exact key n i s hs hn
  refine ⟨tendsto_nhds_unique (h.lands 0) ((h'.lands 0).congr' ?_), hE⟩
  filter_upwards [self_mem_nhdsWithin] with s hs using (hE 0 s hs).symm

/-! ## The branches off the ray of the critical value -/

/-- The part of the dynamical ray `ξ` from the level `r`. -/
def valueRay (c : ℂ) (ξ r : ℝ) : Set ℂ := dynRay c ξ '' Ici r

/-- The potentials for `c = R_ξ(r)`. -/
lemma exterior_levels {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) :
    0 < green_function c 0 ∧ Real.log r = 2 * green_function c 0 ∧ eG c < r ∧ dynRay c ξ r = c ∧ r = eG c ^ 2 := by
  have hcray : dynRay c ξ r = c := by have := dynRay_paraRay (θ := ξ) hr; rwa [hcξ] at this
  have hlogr : Real.log r = 2 * green_function c 0 := by
    have := greenM_paraRay (θ := ξ) hr
    rw [hcξ, greenM_eq_two_mul] at this
    exact this.symm
  have hG0 : 0 < green_function c 0 := by linarith [Real.log_pos hr]
  refine ⟨hG0, hlogr, (Real.lt_log_iff_exp_lt (by linarith)).1 (by linarith), hcray, ?_⟩
  rw [← Real.exp_log (by linarith : 0 < r), hlogr]
  unfold eG
  rw [← Real.exp_nat_mul]; norm_num

/-- **The branch of the inverse of `f_c` off the ray `R` of the critical value**, `c = R_ξ(r)`: on the side `(ξ/2, ξ/2 + 1/2)` it inverts the
doubling of the rays. -/
theorem exists_exterior_branch {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) :
    IsClosed (valueRay c ξ r) ∧ (∀ x ∈ valueRay c ξ r, 2 * green_function c 0 ≤ green_function c x) ∧
      ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (valueRay c ξ r)ᶜ ∧ (∀ x ∉ valueRay c ξ r, fc c (Q x) = x) ∧
        ∀ φ t : ℝ, ξ / 2 < φ → φ < ξ / 2 + 1 / 2 → eG c < t → Q (dynRay c (2 * φ) (t ^ 2)) = dynRay c φ t := by
  obtain ⟨hG0, hlogr, her, hcray, hr2⟩ := exterior_levels hr hcξ
  have he1 := one_le_eG c
  set R := valueRay c ξ r with hR
  have hRcont : ContinuousOn (dynRay c ξ) (Ici r) := (continuousOn_dynRay_level c ξ).mono fun s hs => her.trans_le hs
  have hRG : ∀ x ∈ R, 2 * green_function c 0 ≤ green_function c x := by
    rintro _ ⟨s, hs, rfl⟩
    rw [green_dynRay (her.trans_le hs), ← hlogr]
    exact Real.log_le_log (by linarith) hs
  have hRc : IsPreconnected R := isPreconnected_Ici.image _ hRcont
  have hcR : c ∈ R := ⟨r, self_mem_Ici, hcray⟩
  have hRb : ¬ Bornology.IsBounded R := by
    refine not_isBounded_of_green (c := c) fun M => ⟨dynRay c ξ (max r (Real.exp M)), ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩, ?_⟩
    rw [green_dynRay (her.trans_le (le_max_left _ _))]
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))).2 (le_max_right _ _)
  have hRcl : IsClosed R := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    set B := green_function c x + 1 with hB
    have hK : IsCompact (dynRay c ξ '' Icc r (Real.exp B)) := isCompact_Icc.image_of_continuousOn (hRcont.mono Icc_subset_Ici_self)
    have hO : IsOpen {y : ℂ | green_function c y < B} := isOpen_lt (continuous_green_function c) continuous_const
    have h1 : x ∈ closure ({y : ℂ | green_function c y < B} ∩ R) := hO.inter_closure ⟨by show green_function c x < B; linarith, hx⟩
    refine image_mono Icc_subset_Ici_self (closure_minimal ?_ hK.isClosed h1)
    rintro _ ⟨hy, s, hs, rfl⟩
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    have hy' : green_function c (dynRay c ξ s) < B := hy
    rw [green_dynRay (her.trans_le hs)] at hy'
    exact ((Real.log_lt_iff_lt_exp ((eG_pos c).trans (her.trans_le hs))).1 hy').le
  -- the complement of `R` is connected
  set D : Set ℂ := {x | green_function c x < 2 * green_function c 0} with hD
  have hDc : IsPreconnected D := isPreconnected_sublevel_green (by linarith)
  have hDR : D ⊆ Rᶜ := fun x hx hxR => absurd (hRG x hxR) (not_le.2 hx)
  have h0D : (0 : ℂ) ∈ D := by show green_function c 0 < 2 * green_function c 0; linarith
  have hVc : IsPreconnected Rᶜ := by
    refine isPreconnected_of_forall 0 fun y hy => ?_
    rcases lt_or_ge (green_function c y) (2 * green_function c 0) with h | h
    · exact ⟨D, hDR, h0D, h, hDc⟩
    obtain ⟨θ, hθ⟩ := exists_dynRay_eq (c := c) (z := y) (by linarith)
    set s := Real.exp (green_function c y) with hs
    have hrs : r ≤ s := (Real.log_le_iff_le_exp (by linarith)).1 (by rw [hlogr]; exact h)
    obtain ⟨u, hu1, hu2⟩ := exists_between her
    set L := dynRay c θ '' Icc u s with hL
    have hLc : IsPreconnected L := isPreconnected_Icc.image _ ((continuousOn_dynRay_level c θ).mono fun t ht => hu1.trans_le ht.1)
    have hLR : L ⊆ Rᶜ := by
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
      obtain ⟨-, k, hk⟩ := dynRay_eq (her.trans_le ht') (hu1.trans_le ht.1) e
      refine hy ⟨s, hrs, ?_⟩
      rw [← hθ, hk]; exact dynRay_add_int c θ k ((eG_pos c).trans (her.trans_le hrs))
    have hm1 : dynRay c θ u ∈ L := ⟨u, ⟨le_rfl, hu2.le.trans hrs⟩, rfl⟩
    have hm2 : dynRay c θ u ∈ D := by
      show green_function c (dynRay c θ u) < 2 * green_function c 0
      rw [green_dynRay hu1, ← hlogr]
      exact Real.log_lt_log (by linarith) hu2
    exact ⟨D ∪ L, union_subset hDR hLR, Or.inl h0D, Or.inr ⟨s, ⟨hu2.le.trans hrs, le_rfl⟩, hθ⟩, hDc.union _ hm2 hm1 hLc⟩
  obtain ⟨q, hqd, hq⟩ := exists_sqrt_sub hRc hRb hcR hRcl.isOpen_compl ⟨⟨0, hDR h0D⟩, hVc⟩ fun z hz => hz
  -- the sector above the critical level
  have hang : ∀ φ t : ℝ, ξ / 2 < φ → φ < ξ / 2 + 1 / 2 → eG c < t → dynRay c (2 * φ) t ∉ R := by
    rintro φ t h1 h2 ht ⟨s, hs, e⟩
    obtain ⟨-, k, hk⟩ := dynRay_eq (her.trans_le hs) ht e
    have h3 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    have h4 : (k : ℝ) < (0 : ℤ) := by push_cast; linarith
    have h3' : -1 < k := by exact_mod_cast h3
    have h4' : k < 0 := by exact_mod_cast h4
    omega
  set A : Set ℂ := (fun q : ℝ × ℝ => dynRay c q.1 q.2) '' (Ioo (ξ / 2) (ξ / 2 + 1 / 2) ×ˢ Ioi (eG c)) with hA
  have hAc : IsPreconnected A := (((convex_Ioo _ _).prod (convex_Ioi _)).isPreconnected).image _
    ((continuousOn_dynRay_snd c).mono (prod_mono (subset_univ _) subset_rfl))
  have hAR : ∀ x ∈ A, fc c x ∈ Rᶜ := by
    rintro _ ⟨⟨φ, s⟩, ⟨hφ, hs⟩, rfl⟩
    show fc c (dynRay c φ s) ∉ R
    have hs' : eG c < s := hs
    rw [fc_dynRay hs']
    exact hang φ _ hφ.1 hφ.2 (by nlinarith)
  have hcomp : ContinuousOn (fun x => q (fc c x)) A := hqd.continuousOn.comp (continuous_fc c).continuousOn hAR
  have hne : ∀ {x}, x ∈ A → q (fc c x) ≠ 0 := fun {x} hx e => by
    have h1 := hq _ (hAR x hx)
    rw [e] at h1
    have h2 : fc c x = c := by linear_combination -h1
    exact hAR x hx (by rw [h2]; exact hcR)
  obtain ⟨Q, hQd, hQ, hQA⟩ : ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q Rᶜ ∧ (∀ x ∈ Rᶜ, Q x ^ 2 = x - c) ∧ ∀ x ∈ A, Q (fc c x) = x := by
    rcases hAc.eq_or_eq_neg_of_sq_eq continuousOn_id hcomp (fun x hx => by
      show x ^ 2 = q (fc c x) ^ 2
      rw [hq _ (hAR x hx), fc_eq]; ring) hne with h | h
    · exact ⟨q, hqd, hq, fun x hx => (h hx).symm⟩
    · exact ⟨fun x => -q x, hqd.neg, fun x hx => by rw [neg_sq]; exact hq x hx, fun x hx => (h hx).symm⟩
  refine ⟨hRcl, hRG, Q, hQd, fun x hx => by rw [fc_eq, hQ x hx]; ring, fun φ t h1 h2 ht => ?_⟩
  rw [← fc_dynRay ht]
  exact hQA _ ⟨(φ, t), ⟨⟨h1, h2⟩, ht⟩, rfl⟩

/-- The two fixed points are repelling outside `M`. -/
lemma repelling_of_not_mem {z : ℂ} (hc : c ∉ MandelbrotSet) (hz : fc c z = z) : 1 < ‖2 * z‖ := by
  by_contra h
  refine hc ?_
  have := paramOfMultiplier_mem (not_lt.1 h)
  have e : paramOfMultiplier (2 * z) = c := by unfold paramOfMultiplier; rw [fc_eq] at hz; linear_combination -hz
  rwa [e] at this

/-- The branch of the side of the angles `2^i a`. -/
theorem exists_signed_exterior_branch {ξ r κ : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c)
    (hκ : κ = 0 ∨ κ = 1 / 2) (hside : ∀ i : ℕ, ∃ k : ℤ, ξ / 2 < 2 ^ i * a + k - κ ∧ 2 ^ i * a + k - κ < ξ / 2 + 1 / 2) :
    IsClosed (valueRay c ξ r) ∧ (∀ x ∈ valueRay c ξ r, 2 * green_function c 0 ≤ green_function c x) ∧
      ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (valueRay c ξ r)ᶜ ∧ (∀ x ∉ valueRay c ξ r, fc c (Q x) = x) ∧
      ∀ i t, eG c < t → Q (dynRay c (2 ^ (i + 1) * a) (t ^ 2)) = dynRay c (2 ^ i * a) t := by
  obtain ⟨hRcl, hRG, Q₀, hQ₀d, hQ₀, hQ₀A⟩ := exists_exterior_branch hr hcξ
  refine ⟨hRcl, hRG, ?_⟩
  have key : ∀ i t, eG c < t → ∃ φ, Q₀ (dynRay c (2 ^ (i + 1) * a) (t ^ 2)) = dynRay c φ t ∧ dynRay c (φ + κ) t = dynRay c (2 ^ i * a) t := by
    intro i t ht
    obtain ⟨k, k1, k2⟩ := hside i
    have ht0 : 0 < t := (eG_pos c).trans ht
    refine ⟨2 ^ i * a + k - κ, ?_, ?_⟩
    · refine (congrArg Q₀ ?_).trans (hQ₀A _ t k1 k2 ht)
      rcases hκ with rfl | rfl
      · rw [show 2 * (2 ^ i * a + k - 0) = 2 ^ (i + 1) * a + ((2 * k : ℤ) : ℝ) by push_cast; ring]
        exact (dynRay_add_int c _ _ (pow_pos ht0 2)).symm
      · rw [show 2 * (2 ^ i * a + k - 1 / 2) = 2 ^ (i + 1) * a + ((2 * k - 1 : ℤ) : ℝ) by push_cast; ring]
        exact (dynRay_add_int c _ _ (pow_pos ht0 2)).symm
    · rw [sub_add_cancel]; exact dynRay_add_int c _ _ ht0
  rcases hκ with rfl | rfl
  · exact ⟨Q₀, hQ₀d, hQ₀, fun i t ht => by obtain ⟨φ, h1, h2⟩ := key i t ht; rw [h1, ← h2, add_zero]⟩
  · exact ⟨fun x => -Q₀ x, hQ₀d.neg, fun x hx => by rw [fc_neg]; exact hQ₀ x hx, fun i t ht => by
      obtain ⟨φ, h1, h2⟩ := key i t ht; show -Q₀ _ = _; rw [h1, ← h2, dynRay_add_half ht]⟩

/-- **The branch attracts everything to a fixed point of `f_c`**, uniformly on compact sets. -/
theorem exists_attracting_fixed {R : Set ℂ} (hcM : c ∉ MandelbrotSet) (hG0 : 0 < green_function c 0)
    (hRG : ∀ x ∈ R, 2 * green_function c 0 ≤ green_function c x) {Q : ℂ → ℂ} (hQd : DifferentiableOn ℂ Q Rᶜ) (hQ : ∀ x ∉ R, fc c (Q x) = x) :
    ∃ β : ℂ, 1 < ‖2 * β‖ ∧ ∀ C : Set ℂ, IsCompact C → (∀ x ∈ C, green_function c x < 2 * green_function c 0) → ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ C,
      dist (Q^[n] x) β < ε := by
  have hQG : ∀ x ∉ R, 2 * green_function c (Q x) = green_function c x := fun x hx => by
    have h1 := PuzzleBase.green_fc (c := c) (Q x)
    rw [hQ x hx] at h1; exact h1.symm
  set D : Set ℂ := {x | green_function c x < 2 * green_function c 0} with hD
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  have hDc : IsPreconnected D := isPreconnected_sublevel_green (by linarith)
  have hDR : D ⊆ Rᶜ := fun x hx hxR => absurd (hRG x hxR) (not_le.2 hx)
  have hQD : MapsTo Q D D := fun x hx => by
    have := hQG x (hDR hx)
    have hx' : green_function c x < 2 * green_function c 0 := hx
    show green_function c (Q x) < 2 * green_function c 0
    linarith
  have hbd : ∀ {P : ℂ → ℂ}, MapsTo P D D → ∀ w ∈ D, ∃ r > 0, ∃ B : ℝ, ball w r ⊆ D ∧ ∀ k, ∀ v ∈ ball w r, ‖P^[k] v‖ ≤ B := fun hP w hw => by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hDo w hw
    exact ⟨ρ, hρ, _, hsub, fun k v hv => norm_le_of_green_le c (((hP.iterate k) (hsub hv)).le)⟩
  -- a fixed point of a branch attracts everything
  have hattr : ∀ {P : ℂ → ℂ}, DifferentiableOn ℂ P D → MapsTo P D D → (∀ x ∈ D, fc c (P x) = x) → ∀ z ∈ D, P z = z →
      ∀ w ∈ D, Tendsto (fun k => P^[k] w) atTop (𝓝 z) := by
    intro P hPd hPD hfP z hz hPz
    have hfz : fc c z = z := by have := hfP z hz; rwa [hPz] at this
    have hrep := repelling_of_not_mem hcM hfz
    have hd : HasDerivAt P (deriv P z) z := (hPd.differentiableAt (hDo.mem_nhds hz)).hasDerivAt
    have hfd : HasDerivAt (fc c) (2 * z) (P z) := by
      rw [hPz]
      have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by simpa using (hasDerivAt_pow 2 z).add_const c
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => fc_eq c z)
    have hmul : 2 * z * deriv P z = 1 := by
      refine (hfd.comp z hd).unique ((hasDerivAt_id z).congr_of_eventuallyEq ?_)
      filter_upwards [hDo.mem_nhds hz] with x hx using hfP x hx
    have hlt : ‖deriv P z‖ < 1 := by
      have := congrArg norm hmul
      rw [norm_mul, norm_one] at this
      nlinarith [norm_nonneg (deriv P z)]
    exact tendsto_iterate_of_attracting hDo hDc hPd hPD (hbd hPD) hz hPz hd hlt
  -- the fixed point of `Q`
  obtain ⟨β, hβD, hβ⟩ : ∃ β ∈ D, Q β = β := by
    obtain ⟨d, hd⟩ : ∃ d : ℂ, d ^ 2 = 1 - 4 * c := ⟨(1 - 4 * c) ^ (2⁻¹ : ℂ), Complex.cpow_ofNat_inv_pow _ 2⟩
    have hfix : ∀ z, fc c z = z → z ∈ D := fun z hz => by
      have h1 := PuzzleBase.green_fc (c := c) z
      rw [hz] at h1
      show green_function c z < 2 * green_function c 0
      linarith
    have f1 : fc c ((1 + d) / 2) = (1 + d) / 2 := by rw [fc_eq]; linear_combination hd / 4
    have f2 : fc c ((1 - d) / 2) = (1 - d) / 2 := by rw [fc_eq]; linear_combination hd / 4
    have hor : ∀ z, fc c z = z → Q z = z ∨ Q z = -z := fun z hz => by
      have h1 := hQ z (hDR (hfix z hz))
      nth_rewrite 2 [← hz] at h1
      exact fc_eq_fc_iff.1 h1
    rcases hor _ f1 with h1 | h1
    · exact ⟨_, hfix _ f1, h1⟩
    rcases hor _ f2 with h2 | h2
    · exact ⟨_, hfix _ f2, h2⟩
    exfalso
    have hP := hattr (P := fun x => -Q x) (hQd.mono hDR).neg (fun x hx => by
      have := hQD hx
      show green_function c (-Q x) < 2 * green_function c 0
      have h3 := PuzzleBase.green_fc (c := c) (-Q x)
      rw [fc_neg, PuzzleBase.green_fc] at h3
      have h4 : green_function c (Q x) < 2 * green_function c 0 := this
      linarith) (fun x hx => by rw [fc_neg]; exact hQ x (hDR hx)) _ (hfix _ f1) (by simp only [h1, neg_neg]) _ (hfix _ f2)
    have e : (1 - d) / 2 = (1 + d) / 2 := tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (Function.iterate_fixed (by simp only [h2, neg_neg]) k).symm) hP
    have hd0 : d = 0 := by linear_combination -e
    have := repelling_of_not_mem hcM f1
    rw [hd0] at this; norm_num at this
  have hβrep := repelling_of_not_mem hcM (by have := hQ β (hDR hβD); rwa [hβ] at this)
  have hbas := hattr (hQd.mono hDR) hQD (fun x hx => hQ x (hDR hx)) β hβD hβ
  refine ⟨β, hβrep, fun C hC hCD ε hε => ?_⟩
  have hloc : ∀ w ∈ C, ∃ t ∈ 𝓝[C] w, ∃ N, ∀ n ≥ N, ∀ x ∈ t, dist (Q^[n] x) β < ε := fun w hw => by
    obtain ⟨ρ, hρ, A, hA, -, H⟩ := equicontinuous_iterate (hQd.mono hDR) hQD (hbd hQD) (hCD w hw)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.1 (hbas w (hCD w hw))) (ε / 2) (by linarith))
    refine ⟨ball w (min ρ (ε / (2 * A))), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w (lt_min hρ (by positivity))), N, fun n hn x hx => ?_⟩
    rw [mem_ball, lt_min_iff, lt_div_iff₀ (by positivity)] at hx
    have h1 := H n x hx.1
    have h2 := hN n hn
    have h3 := dist_triangle (Q^[n] x) (Q^[n] w) β
    nlinarith
  refine hC.induction_on (p := fun t => ∃ N, ∀ n ≥ N, ∀ x ∈ t, dist (Q^[n] x) β < ε) ⟨0, fun _ _ x hx => hx.elim⟩
    (fun s t hst ⟨N, hN⟩ => ⟨N, fun n hn x hx => hN n hn x (hst hx)⟩)
    (fun s t ⟨N, hN⟩ ⟨N', hN'⟩ => ⟨max N N', fun n hn x hx => ?_⟩) hloc
  rcases hx with hx | hx
  · exact hN n ((le_max_left _ _).trans hn) x hx
  · exact hN' n ((le_max_right _ _).trans hn) x hx

/-- **The star outside `M`.** -/
theorem exists_star_of_exterior {ξ r κ : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * a = a + m)
    (hκ : κ = 0 ∨ κ = 1 / 2) (hside : ∀ i : ℕ, ∃ k : ℤ, ξ / 2 < 2 ^ i * a + k - κ ∧ 2 ^ i * a + k - κ < ξ / 2 + 1 / 2) :
    ∃ E α, Star c a p E α := by
  obtain ⟨hG0, hlogr, her, hcray, hr2⟩ := exterior_levels hr hcξ
  have he1 := one_le_eG c
  have he1' : 1 < eG c := Real.one_lt_exp_iff.2 hG0
  have hcM : c ∉ MandelbrotSet := hcξ ▸ paraRay_mem hr
  obtain ⟨hRcl, hRG, Q, hQd, hQ, hQA⟩ := exists_signed_exterior_branch hr hcξ hκ hside
  obtain ⟨β, hβrep, hbas⟩ := exists_attracting_fixed hcM hG0 hRG hQd hQ
  set R := valueRay c ξ r with hR
  have hcR : c ∈ R := ⟨r, self_mem_Ici, hcray⟩
  have hQG : ∀ x ∉ R, 2 * green_function c (Q x) = green_function c x := fun x hx => by
    have h1 := PuzzleBase.green_fc (c := c) (Q x)
    rw [hQ x hx] at h1; exact h1.symm
  -- the rays
  obtain ⟨E, hE0, hE1⟩ := exists_pullback c a (fun _ _ => Q) r
  have hoff : ∀ i : ℕ, ∀ s, eG c < s → dynRay c (2 ^ i * a) s ∉ R := by
    rintro i s hs ⟨s', hs', e⟩
    obtain ⟨-, n, hn⟩ := dynRay_eq (her.trans_le hs') hs e
    obtain ⟨j, hj⟩ : ∃ j, i + p = j + 1 := ⟨i + p - 1, by omega⟩
    obtain ⟨k, k1, k2⟩ := hside j
    have e1 : 2 * ((2 : ℝ) ^ j * a) = 2 ^ i * a + 2 ^ i * m := by
      rw [← mul_assoc, ← pow_succ', ← hj, pow_add, mul_assoc, hm]; ring
    have e2 : ∃ l : ℤ, (l : ℝ) = 2 * κ := by
      rcases hκ with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by norm_num⟩
    obtain ⟨l, hl⟩ := e2
    have h3 : ((0 : ℤ) : ℝ) < (2 ^ i * m + 2 * k - l - n : ℤ) := by push_cast; linarith
    have h4 : ((2 ^ i * m + 2 * k - l - n : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
    have h3' : 0 < 2 ^ i * m + 2 * k - l - n := by exact_mod_cast h3
    have h4' : 2 ^ i * m + 2 * k - l - n < 1 := by exact_mod_cast h4
    omega
  have hEd : ∀ i s, eG c < s → E i s = dynRay c (2 ^ i * a) s := by
    have key : ∀ i s, 1 < s → eG c < s → E i s = dynRay c (2 ^ i * a) s := by
      refine level_induction (T := r) (fun i s hs _ => hE0 i s hs) fun i s h1 h2 ih h3 => ?_
      rw [hE1 i s h1 h2, ih (h3.trans (by nlinarith)), hQA i s h3]
    exact fun i s hs => key i s (he1.trans_lt hs) hs
  have hER : ∀ i s, 1 < s → E i s ∉ R ∧ green_function c (E i s) = Real.log s := by
    refine level_induction (T := eG c) (fun i s hs => ?_) fun i s h1 h2 ih => ?_
    · rw [hEd i s hs]; exact ⟨hoff i s hs, green_dynRay hs⟩
    · rw [hE1 i s h1 (h2.trans her.le)]
      have h3 := hQG _ ih.1
      rw [ih.2, Real.log_pow] at h3
      push_cast at h3
      have h4 : green_function c (Q (E (i + 1) (s ^ 2))) = Real.log s := by linarith
      refine ⟨fun h => ?_, h4⟩
      have h5 := hRG _ h
      rw [h4] at h5
      have h6 := Real.log_le_log (by linarith) h2
      rw [eG, Real.log_exp] at h6
      linarith
  have hstep : ∀ i s, 1 < s → fc c (E i s) = E (i + 1) (s ^ 2) := fun i s h1 => by
    rcases le_or_gt s r with h2 | h2
    · rw [hE1 i s h1 h2, hQ _ (hER _ _ (one_lt_pow₀ h1 two_ne_zero)).1]
    · have h3 := her.trans h2
      rw [hEd i s h3, hEd _ _ (h3.trans (by nlinarith)), fc_dynRay h3, ← mul_assoc, ← pow_succ']
  have hcont : ∀ i s, 1 < s → ContinuousAt (E i) s := by
    refine level_induction (T := eG c) (P := fun i s => ContinuousAt (E i) s) (fun i s hs => ?_) fun i s h1 h2 ih => ?_
    · refine ((continuousOn_dynRay_level c (2 ^ i * a)).continuousAt (Ioi_mem_nhds hs)).congr ?_
      filter_upwards [Ioi_mem_nhds hs] with t ht using (hEd i t ht).symm
    · have e : (fun t => Q (E (i + 1) (t ^ 2))) =ᶠ[𝓝 s] E i := by
        filter_upwards [Ioo_mem_nhds h1 (h2.trans_lt her)] with t ht using (hE1 i t ht.1 ht.2.le).symm
      refine ContinuousAt.congr ?_ e
      have c1 : ContinuousAt (fun t : ℝ => E (i + 1) (t ^ 2)) s :=
        ContinuousAt.comp (g := E (i + 1)) (f := fun t : ℝ => t ^ 2) ih (by fun_prop)
      have c2 : ContinuousAt Q (E (i + 1) (s ^ 2)) :=
        hQd.continuousOn.continuousAt (hRcl.isOpen_compl.mem_nhds (hER _ _ (one_lt_pow₀ h1 two_ne_zero)).1)
      exact ContinuousAt.comp (g := Q) (f := fun t : ℝ => E (i + 1) (t ^ 2)) c2 c1
  have hper : ∀ i s, 1 < s → E (i + p) s = E i s := by
    refine level_induction (T := eG c) (P := fun i s => E (i + p) s = E i s) (fun i s hs => ?_) fun i s h1 h2 ih => ?_
    · rw [hEd _ _ hs, hEd _ _ hs, pow_add, mul_assoc, hm, mul_add, show (2 : ℝ) ^ i * (m : ℝ) = ((2 ^ i * m : ℤ) : ℝ) by push_cast; ring]
      exact dynRay_add_int c _ _ ((eG_pos c).trans hs)
    · rw [hE1 _ _ h1 (h2.trans her.le), hE1 _ _ h1 (h2.trans her.le), show i + p + 1 = i + 1 + p by omega, ih]
  refine ⟨E, β, fun i s hs => (hcont i s hs).continuousWithinAt, ?_, hEd, hstep, hper, fun i s h1 e => ?_, hβrep⟩
  · intro i
    obtain ⟨u, hu1, hu2⟩ : ∃ u : ℝ, 1 < u ∧ u ^ 2 < r := by
      refine ⟨(1 + eG c) / 2, by linarith, ?_⟩
      rw [hr2]; exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    have hue : u < eG c := by
      by_contra h; push Not at h
      have := pow_le_pow_left₀ (by linarith) h 2
      linarith
    set C : Set ℂ := ⋃ j ∈ Finset.range p, E j '' Icc u (u ^ 2) with hC
    have hCc : IsCompact C := (Finset.range p).isCompact_biUnion fun j _ =>
      isCompact_Icc.image_of_continuousOn fun s hs => (hcont j s (hu1.trans_le hs.1)).continuousWithinAt
    have hCD : ∀ x ∈ C, green_function c x < 2 * green_function c 0 := by
      intro x hx
      simp only [hC, mem_iUnion] at hx
      obtain ⟨j, -, s, hs, rfl⟩ := hx
      rw [(hER j s (hu1.trans_le hs.1)).2, ← hlogr]
      exact Real.log_lt_log (by linarith [hs.1]) (hs.2.trans_lt hu2)
    have hEC : ∀ j s, u ≤ s → s ≤ u ^ 2 → E j s ∈ C := fun j s h1 h2 => by
      have key : ∀ k j, E (j + p * k) s = E j s := fun k j => by
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, ← add_assoc, hper _ _ (hu1.trans_le h1), ih]
      have := key (j / p) (j % p)
      rw [Nat.mod_add_div] at this
      rw [this]
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt j hp))) ⟨s, ⟨h1, h2⟩, rfl⟩
    have hEQ : ∀ n j s, 1 < s → s ^ 2 ^ n ≤ u ^ 2 → E j s = Q^[n] (E (j + n) (s ^ 2 ^ n)) := by
      intro n
      induction n with
      | zero => intro j s _ _; simp
      | succ n ih =>
        intro j s h1 h2
        have h3 : s ≤ r := (le_self_pow₀ h1.le (by positivity)).trans (h2.trans hu2.le)
        rw [hE1 j s h1 h3, Function.iterate_succ_apply', ih (j + 1) (s ^ 2) (one_lt_pow₀ h1 two_ne_zero) (by rwa [← pow_mul, ← pow_succ']),
          ← pow_mul, ← pow_succ', show j + 1 + n = j + (n + 1) by omega]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hbas C hCc hCD ε hε
    have h1 : Tendsto (fun s : ℝ => s ^ 2 ^ N) (𝓝[>] 1) (𝓝 1) := by
      have := (continuous_pow (M := ℝ) (2 ^ N)).tendsto 1
      rw [one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1.eventually (gt_mem_nhds hu1)] with s hs hs'
    have hs1 : 1 < s := hs
    have hex := exists_pow_gt hs1 u
    set n := Nat.find hex with hn
    have h2 : u < s ^ 2 ^ n := Nat.find_spec hex
    have h3 : N < n := by
      by_contra h; push Not at h
      exact absurd (h2.trans_le (pow_le_pow_right₀ hs1.le (Nat.pow_le_pow_right two_pos h))) (not_lt.2 hs'.le)
    have h4 : s ^ 2 ^ n ≤ u ^ 2 := by
      have h5 := Nat.find_min hex (show n - 1 < n by omega)
      push Not at h5
      rw [show n = (n - 1) + 1 by omega, pow_succ, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h5 2
    rw [hEQ n i s hs1 h4]
    exact hN n h3.le _ (hEC _ _ h2.le h4)
  · have := (hER (i + 1) (s ^ 2) (one_lt_pow₀ h1 two_ne_zero)).1
    rw [← hstep i s h1, e, fc_zero_eq] at this
    exact this hcR

end

end MLC.Quadratic

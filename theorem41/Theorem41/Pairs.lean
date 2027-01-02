module

public import Theorem41.Expansion
public import MlcTwoPoint.Criterion
public import MlcTwoPoint.OnePair
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
public import TauCeti.Analysis.Complex.Conformal.Moebius

/-! # The two pairs of Section 3 and criterion (3.4)

* `tendsto_diam_primitive` (Section 3.2): a cover of `∂M` by finitely many neighbourhoods on which
  the tunings move points a bounded hyperbolic distance, independent of the level, gives by the
  projection argument and the pigeonhole principle a pair of points of the copy at bounded
  distance and separated by a fixed fraction of the diameter.
* `tendsto_diam_satellite` (Section 3.3): the ends of a diameter of the copy are compared through
  the multiplier chart of the parent component.

Both apply the one-pair lemma of `palomar` (Lemma 2.3), with the primitive test domains
`{‖B_p‖ < 4 ^ p}` and the satellite test domains of periodic multipliers below `e ^ β`. -/

public section

open Set Metric Filter Topology Complex
open MlcTwoPoint
open scoped ComplexConjugate

namespace TwoPoint

/-! ## The Mandelbrot set -/

lemma continuous_orb (n : ℕ) : Continuous fun c => orb c n := by
  induction n with
  | zero => simpa only [orb_zero] using continuous_const
  | succ n ih =>
    rw [show (fun c => orb c (n + 1)) = fun c => orb c n ^ 2 + c from funext fun c => orb_succ n]
    exact (ih.pow 2).add continuous_id

lemma isCompact_Mset : IsCompact Mset := by
  refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset ?_
    fun c hc => by simpa using norm_le_two_of_mem hc
  have : Mset = ⋂ n, {c | ‖orb c n‖ ≤ 2} := by
    ext c
    refine ⟨fun hc => mem_iInter.2 fun n => norm_orb_le_two hc n, fun h => ?_⟩
    exact show Bornology.IsBounded (range (orb c)) from
      isBounded_iff_forall_norm_le.2 ⟨2, by rintro _ ⟨n, rfl⟩; exact mem_iInter.1 h n⟩
  rw [this]
  exact isClosed_iInter fun n => isClosed_le (continuous_orb n).norm continuous_const

lemma frontier_Mset_subset : frontier Mset ⊆ Mset := isCompact_Mset.isClosed.frontier_subset

lemma zero_mem_Mset : (0 : ℂ) ∈ Mset := by
  have h : ∀ n, orb 0 n = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [orb_succ, ih]
  exact show Bornology.IsBounded (range (orb 0)) from
    isBounded_iff_forall_norm_le.2 ⟨0, by rintro _ ⟨n, rfl⟩; simp [h]⟩

lemma neg_one_mem_Mset : (-1 : ℂ) ∈ Mset := by
  have h : ∀ n, orb (-1) n = 0 ∨ orb (-1) n = -1 := fun n => by
    induction n with
    | zero => exact .inl rfl
    | succ n ih => rcases ih with ih | ih <;> simp [orb_succ, ih]
  exact show Bornology.IsBounded (range (orb (-1))) from
    isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨n, rfl⟩; rcases h n with h | h <;> simp [h]⟩

lemma nonempty_frontier_Mset : (frontier Mset).Nonempty :=
  nonempty_frontier_iff.2 ⟨⟨0, zero_mem_Mset⟩, fun h => noncompact_univ ℂ (h ▸ isCompact_Mset)⟩

/-! ## The general steps -/

/-- Two points of the closed half disc seen through a holomorphic map of the disc: recentring at
the first, the second is at hyperbolic distance at most `log 9`. -/
lemma exists_recentre {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {a c : ℂ}
    (ha : ‖a‖ ≤ 1 / 2) (hc : ‖c‖ ≤ 1 / 2) :
    ∃ (h : ℂ → ℂ) (v : ℂ), DifferentiableOn ℂ h (ball 0 1) ∧
      MapsTo h (ball 0 1) (g '' ball 0 1) ∧ h 0 = g a ∧ h v = g c ∧ ‖v‖ < 1 ∧
      Real.log ((1 + ‖v‖) / (1 - ‖v‖)) ≤ Real.log 9 := by
  have ha1 : ‖-a‖ < 1 := by rw [norm_neg]; linarith
  set φ : ℂ → ℂ := fun z => (z - -a) / (1 - conj (-a) * z) with hφ
  set v := (c - a) / (1 - conj a * c) with hv
  have hden : 1 - conj a * c ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have := congrArg norm h
    rw [norm_one, norm_mul, norm_conj] at this
    nlinarith [norm_nonneg a, norm_nonneg c]
  have haa : 1 - conj a * a ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have := congrArg norm h
    rw [norm_one, norm_mul, norm_conj] at this
    nlinarith [norm_nonneg a]
  have hvn : ‖v‖ ≤ 4 / 5 := by
    have h1 := TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul_of_norm_lt_one
      (z := c) (w := a) (by linarith) (by linarith)
    rw [TauCeti.pseudoHyperbolicExpr_def] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hc), norm_nonneg a, norm_nonneg c]
  have hφv : φ v = c := by
    have h1 : v - -a = c * (1 - conj a * a) / (1 - conj a * c) := by
      rw [hv, eq_div_iff hden, sub_neg_eq_add, add_mul, div_mul_cancel₀ _ hden]; ring
    have h2 : 1 - conj (-a) * v = (1 - conj a * a) / (1 - conj a * c) := by
      rw [hv, map_neg, eq_div_iff hden, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden]; ring
    simp only [φ]
    rw [h1, h2, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ _ haa]
  have hmaps : MapsTo φ (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha1
  refine ⟨g ∘ φ, v, hg.comp (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha1)
    hmaps, fun z hz => ⟨φ z, hmaps hz, rfl⟩, by simp [φ], congrArg g hφv,
    hvn.trans_lt (by norm_num), ?_⟩
  have h1 : (0 : ℝ) < 1 - ‖v‖ := by linarith
  refine Real.log_le_log (div_pos (by positivity) h1) ?_
  rw [div_le_iff₀ h1]; linarith

/-- The diameter of a compact set with two points is attained, with one end on the boundary. -/
lemma exists_diam_pair {N : Set ℂ} (hN : IsCompact N) (hne : N.Nontrivial) :
    ∃ x ∈ N, ∃ y ∈ N, x ∈ frontier N ∧ 0 < ‖x - y‖ ∧ diam N ≤ ‖x - y‖ := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (hN.prod hN).exists_isMaxOn
    (hne.nonempty.prod hne.nonempty) (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖) (by fun_prop)
  have hle : ∀ a ∈ N, ∀ b ∈ N, ‖a - b‖ ≤ ‖x - y‖ := fun a ha b hb =>
    isMaxOn_iff.1 hmax (a, b) ⟨ha, hb⟩
  have hpos : 0 < ‖x - y‖ := by
    obtain ⟨a, ha, b, hb, hab⟩ := hne
    exact (norm_pos_iff.2 (sub_ne_zero.2 hab)).trans_le (hle a ha b hb)
  refine ⟨x, hx, y, hy, ?_, hpos, diam_le_of_forall_dist_le (norm_nonneg _)
    fun a ha b hb => by rw [dist_eq_norm]; exact hle a ha b hb⟩
  rw [hN.isClosed.frontier_eq]
  refine ⟨hx, fun hint => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hint
  set t := ε / 2 / ‖x - y‖ with ht
  have ht0 : 0 < t := div_pos (half_pos hε) hpos
  have hz : x + t * (x - y) ∈ N := interior_subset (hball (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg ht0.le,
      ht, div_mul_cancel₀ _ hpos.ne']
    linarith))
  have h1 := hle _ hz y hy
  rw [show x + t * (x - y) - y = (1 + t : ℝ) * (x - y) by push_cast; ring, norm_mul, norm_real,
    Real.norm_of_nonneg (by positivity)] at h1
  nlinarith [mul_pos ht0 hpos]

/-- **The projection argument.** A compact connected set with two points has `m + 1` boundary
points at mutual distance at least `diam / m`. -/
lemma exists_separated {N : Set ℂ} (hN : IsCompact N) (hconn : IsPreconnected N)
    (hne : N.Nontrivial) {m : ℕ} (hm : 0 < m) :
    ∃ x : Fin (m + 1) → ℂ, (∀ k, x k ∈ frontier N) ∧
      ∀ k k', k ≠ k' → diam N / m ≤ ‖x k - x k'‖ := by
  obtain ⟨a, ha, b, hb, -, hpos, hdiam⟩ := exists_diam_pair hN hne
  set D := ‖a - b‖ with hD
  set e := (b - a) / D with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_div, norm_real, Real.norm_of_nonneg hpos.le, norm_sub_rev, ← hD,
      div_self hpos.ne']
  have hee : e * conj e = 1 := by rw [mul_conj', he1]; simp
  set h : ℂ → ℝ := fun z => ((z - a) * conj e).re with hh
  set g : ℂ → ℝ := fun z => ((z - a) * conj e).im
  have hhc : Continuous h := by fun_prop
  have hgc : Continuous g := by fun_prop
  have hha : h a = 0 := by simp [h]
  have hhb : h b = D := by
    have h1 : b - a = D * e := by
      rw [he, mul_div_cancel₀ _ (ofReal_ne_zero.2 hpos.ne')]
    simp only [h, h1, mul_assoc, hee, mul_one, ofReal_re]
  have key : ∀ k : Fin (m + 1), ∃ z ∈ frontier N, h z = D * (k : ℕ) / m := by
    intro k
    have hk : D * (k : ℕ) / m ∈ Icc (h a) (h b) := by
      rw [hha, hhb]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.1 k.2) hpos.le
    obtain ⟨z₀, hz₀, hz₀h⟩ := hconn.intermediate_value ha hb hhc.continuousOn hk
    set S := N ∩ h ⁻¹' {D * (k : ℕ) / m} with hS
    have hSc : IsCompact S := hN.inter_right (isClosed_singleton.preimage hhc)
    obtain ⟨z, hz, hmax⟩ := hSc.exists_isMaxOn ⟨z₀, hz₀, hz₀h⟩ hgc.continuousOn
    refine ⟨z, ?_, hz.2⟩
    rw [hN.isClosed.frontier_eq]
    refine ⟨hz.1, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hint
    set z' := z + (ε / 2 : ℝ) * (I * e) with hz'
    have hz'N : z' ∈ N := interior_subset (hball (by
      rw [mem_ball_iff_norm, hz', add_sub_cancel_left, norm_mul, norm_mul, norm_I, he1, norm_real,
        Real.norm_of_nonneg (half_pos hε).le]
      linarith))
    have h1 : (z' - a) * conj e = (z - a) * conj e + (ε / 2 : ℝ) * I := by
      rw [hz']; linear_combination ((ε / 2 : ℝ) * I) * hee
    have h2 : z' ∈ S := by
      refine ⟨hz'N, ?_⟩
      have : h z' = h z := by
        show ((z' - a) * conj e).re = ((z - a) * conj e).re
        rw [h1, add_re]; simp
      exact this.trans hz.2
    have h3 : g z' ≤ g z := isMaxOn_iff.1 hmax _ h2
    have h4 : g z' = g z + ε / 2 := by
      show ((z' - a) * conj e).im = ((z - a) * conj e).im + ε / 2
      rw [h1, add_im]; simp
    linarith
  choose x hx hxh using key
  refine ⟨x, hx, fun k k' hkk => ?_⟩
  have h1 : |h (x k) - h (x k')| ≤ ‖x k - x k'‖ := by
    have : h (x k) - h (x k') = ((x k - x k') * conj e).re := by
      simp only [h]; rw [← sub_re]; congr 1; ring
    rw [this]
    exact (abs_re_le_norm _).trans (by rw [norm_mul, norm_conj, he1, mul_one])
  have h2 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - (k' : ℕ)| := by
    have h3 : (k : ℕ) ≠ (k' : ℕ) := fun h => hkk (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne h3 with h3 | h3
    · have : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast h3
      rw [abs_sub_comm]; exact le_abs.2 (.inl (by linarith))
    · have : ((k' : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h3
      exact le_abs.2 (.inl (by linarith))
  refine le_trans ?_ h1
  rw [hxh, hxh,
    show D * (k : ℕ) / m - D * (k' : ℕ) / m = D / m * (((k : ℕ) : ℝ) - (k' : ℕ)) by ring,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ D / m)]
  exact (div_le_div_of_nonneg_right hdiam (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) h2)

/-! ## Section 3.2: primitive levels -/

/-- A Riemann map of `H` sending `0` to `a`. -/
structure IsRiemannMap (ω : ℂ → ℂ) (H : Set ℂ) (a : ℂ) : Prop where
  diff : DifferentiableOn ℂ ω (ball 0 1)
  inj : InjOn ω (ball 0 1)
  image : ω '' ball 0 1 = H
  zero : ω 0 = a

/-- **Primitive copies shrink** (Section 3.2 and criterion (3.4)). The copies `τ i '' M` lie in
domains `Ω i` of `{‖B_{p i}‖ ≤ L}` with `p i → ∞`, and near each point of `∂M` all tunings move
points a hyperbolic distance in `Ω i` bounded independently of `i`. -/
theorem tendsto_diam_primitive (hMc : IsPreconnected Mset) {ι : Type*} {l : Filter ι}
    (τ : ι → Mset → Mset) (hτc : ∀ i, Continuous (τ i)) (hτi : ∀ i, Function.Injective (τ i))
    (hfr : ∀ i, frontier (range fun c => (τ i c : ℂ)) ⊆ frontier Mset)
    (p : ι → ℕ) (hp : Tendsto p l atTop)
    (Ω : ι → Set ℂ) (L : ℝ) (hΩ : ∀ i, ∀ c ∈ Ω i, ‖Bp (p i) c‖ ≤ L)
    (hR : ∀ i (y : Mset), ∃ ω, IsRiemannMap ω (Ω i) (τ i y))
    (hnear : ∀ y : Mset, (y : ℂ) ∈ frontier Mset → ∃ V ∈ 𝓝 y, ∀ i ω,
      IsRiemannMap ω (Ω i) (τ i y) → ∀ y' ∈ V, ∃ t : ℂ, ‖t‖ ≤ 1 / 2 ∧ ω t = τ i y') :
    Tendsto (fun i => diam (range fun c => (τ i c : ℂ))) l (𝓝 0) := by
  classical
  have : CompactSpace Mset := isCompact_iff_compactSpace.1 isCompact_Mset
  have : PreconnectedSpace Mset := Subtype.preconnectedSpace hMc
  -- the finite cover of `∂M`
  set B : Set Mset := {y | (y : ℂ) ∈ frontier Mset}
  have hBc : IsCompact B := (isClosed_frontier.preimage continuous_subtype_val).isCompact
  choose V hV hnear' using hnear
  obtain ⟨t, ht⟩ := hBc.elim_finite_subcover (fun y : B => interior (V y.1 y.2))
    (fun _ => isOpen_interior)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hV y hy)⟩)
  have htne : 0 < t.card := by
    obtain ⟨z, hz⟩ := nonempty_frontier_Mset
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht (show (⟨z, frontier_Mset_subset hz⟩ : Mset) ∈ B from hz))
    exact Finset.card_pos.2 ⟨y, hy⟩
  set m := t.card with hm
  have hnt : (univ : Set Mset).Nontrivial :=
    ⟨⟨0, zero_mem_Mset⟩, mem_univ _, ⟨-1, neg_one_mem_Mset⟩, mem_univ _, by
      simp [Subtype.ext_iff]⟩
  -- one pair at each level
  have pair : ∀ i, ∃ (h : ℂ → ℂ) (v : ℂ), DifferentiableOn ℂ h (ball 0 1) ∧
      MapsTo h (ball 0 1) (Ω i) ∧ h 0 ∈ frontier Mset ∧ ‖v‖ < 1 ∧
      Real.log ((1 + ‖v‖) / (1 - ‖v‖)) ≤ Real.log 9 ∧
      diam (range fun c => (τ i c : ℂ)) ≤ m * ‖h 0 - h v‖ := by
    intro i
    set N := range fun c => (τ i c : ℂ) with hN
    have hcont : Continuous fun c => (τ i c : ℂ) := continuous_subtype_val.comp (hτc i)
    have hinj : Function.Injective fun c => (τ i c : ℂ) := Subtype.val_injective.comp (hτi i)
    have hNc : IsCompact N := isCompact_range hcont
    have hNt : N.Nontrivial := by
      rw [hN, ← image_univ]
      exact hnt.image hinj
    obtain ⟨x, hx, hsep⟩ := exists_separated hNc (isPreconnected_range hcont) hNt htne
    have hxN : ∀ k, x k ∈ N := fun k => hNc.isClosed.frontier_subset (hx k)
    choose u hu using hxN
    -- the parameters of the points are on `∂M`, by invariance of domain
    have huB : ∀ k, u k ∈ B := fun k => by
      refine ⟨subset_closure (u k).2, fun hint => ?_⟩
      have hxk := hx k
      rw [hNc.isClosed.frontier_eq] at hxk
      refine hxk.2 ?_
      set φ : ℂ → ℂ := fun z => if h : z ∈ Mset then (τ i ⟨z, h⟩ : ℂ) else 0 with hφ
      have hφM : ∀ y : Mset, φ y = τ i y := fun y => by
        simp only [φ]; rw [dite_eq_left y.2]
      have hφc : ContinuousOn φ Mset := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hcont.congr fun y => (hφM y).symm
      have hφi : InjOn φ Mset := fun a ha b hb e => by
        have h1 := hφM ⟨a, ha⟩
        have h2 := hφM ⟨b, hb⟩
        exact congrArg Subtype.val (hinj (h1.symm.trans (e.trans h2)))
      have hopen : IsOpen (φ '' interior Mset) :=
        IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_interior
          (hφc.mono interior_subset) (hφi.mono interior_subset) rfl
      have hsub : φ '' interior Mset ⊆ N := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, interior_subset hz⟩, (hφM ⟨z, interior_subset hz⟩).symm⟩
      exact interior_maximal hsub hopen ⟨u k, hint, (hφM _).trans (hu k)⟩
    -- two of them lie in one member of the cover
    have hc : ∀ k, ∃ y ∈ t, u k ∈ interior (V y.1 y.2) := fun k => by
      obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (ht (huB k))
      exact ⟨y, hy, h⟩
    choose y hyt hyu using hc
    obtain ⟨k, k', hkk, hy⟩ : ∃ k k', k ≠ k' ∧ y k = y k' := by
      by_contra! h
      have hinj' : Function.Injective fun k => (⟨y k, hyt k⟩ : t) := fun a b e => by
        by_contra hab
        exact h a b hab (congrArg Subtype.val e)
      have := Fintype.card_le_of_injective _ hinj'
      rw [Fintype.card_fin, Fintype.card_coe] at this
      omega
    have hyu' : u k' ∈ interior (V (y k).1 (y k).2) := by rw [hy]; exact hyu k'
    obtain ⟨ω, hω⟩ := hR i (y k).1
    obtain ⟨t₁, ht₁, e₁⟩ := hnear' _ (y k).2 i ω hω (u k) (interior_subset (hyu k))
    obtain ⟨t₂, ht₂, e₂⟩ := hnear' _ (y k).2 i ω hω (u k') (interior_subset hyu')
    obtain ⟨h, v, hh, hmaps, h0, hv, hv1, hlog⟩ := exists_recentre hω.diff ht₁ ht₂
    have e1 : h 0 = x k := by rw [h0, e₁]; exact hu k
    have e2 : h v = x k' := by rw [hv, e₂]; exact hu k'
    refine ⟨h, v, hh, hω.image ▸ hmaps, e1 ▸ hfr i (hx k), hv1, hlog, ?_⟩
    rw [e1, e2]
    have := hsep k k' hkk
    rw [div_le_iff₀ (by exact_mod_cast htne : (0 : ℝ) < m)] at this
    linarith
  choose h v hh hmaps h0 hv hlog hdiam using pair
  have good : ∀ᶠ i in l, L < 4 ^ p i :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp hp).eventually_gt_atTop L
  set g : ι → ℂ → ℂ := fun i => if L < 4 ^ p i then h i else fun _ => 0 with hg
  have htest : ∀ i, L < 4 ^ p i → ∀ z ∈ ball (0 : ℂ) 1, g i z ∈ testDomain (p i) := by
    intro i hi z hz
    simp only [g, ite_eq_left hi]
    exact (hΩ i _ (hmaps i hz)).trans_lt hi
  have hlim := tendsto_norm_sub_of_eventually_omits (ι := ι) (l := l) (M := Mset) (g := g) (v := v)
    (L := Real.log 9)
    (fun i => by
      by_cases hi : L < 4 ^ p i
      · simp only [g, ite_eq_left hi]; exact hh i
      · simp only [g, ite_eq_right hi]; exact differentiableOn_const _)
    (fun i z hz => by
      by_cases hi : L < 4 ^ p i
      · exact testDomain_subset_ball _ (htest i hi z hz)
      · simp [g, ite_eq_right hi])
    (fun b hb => by
      filter_upwards [hp.eventually (eventually_not_mem_testDomain hb), good] with i h1 h2 z hz
      exact h1 _ (htest i h2 z hz))
    (Eventually.of_forall fun i => ⟨hv i, hlog i⟩)
    (good.mono fun i hi => by simp only [g, ite_eq_left hi]; exact h0 i)
  refine squeeze_zero' (Eventually.of_forall fun _ => diam_nonneg) ?_
    (by simpa using hlim.const_mul (m : ℝ))
  filter_upwards [good] with i hi
  simp only [g, ite_eq_left hi]
  exact hdiam i

/-! ## Section 3.3: satellite records -/

/-- Outside `B(0,8)` every periodic orbit of period `n` has multiplier at least `4 ^ n`. -/
lemma four_pow_le_norm_deriv {c z : ℂ} {n : ℕ} (hn : 1 ≤ n) (h : (quad c)^[n] z = z)
    (hc : 8 ≤ ‖c‖) : (4 : ℝ) ^ n ≤ ‖deriv ((quad c)^[n]) z‖ := by
  have step : ∀ w : ℂ, ‖c‖ / 2 < ‖w‖ → 2 * ‖w‖ ≤ ‖quad c w‖ := fun w hw => by
    have h1 : ‖w‖ ^ 2 - ‖c‖ ≤ ‖w ^ 2 + c‖ := by
      have := norm_sub_norm_le (w ^ 2) (-c)
      simpa [norm_pow, sub_neg_eq_add] using this
    show 2 * ‖w‖ ≤ ‖w ^ 2 + c‖
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ ‖w‖ by linarith) (norm_nonneg w)]
  have grow : ∀ w : ℂ, ‖c‖ / 2 < ‖w‖ → ∀ j, 2 ^ j * ‖w‖ ≤ ‖(quad c)^[j] w‖ := by
    intro w hw j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : ‖c‖ / 2 < ‖(quad c)^[j] w‖ :=
        hw.trans_le ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)).trans ih)
      rw [Function.iterate_succ_apply', pow_succ]
      linarith [step _ h1]
  have per : ∀ k, (quad c)^[n] ((quad c)^[k] z) = (quad c)^[k] z := fun k => by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h]
  have small : ∀ k, ‖(quad c)^[k] z‖ ≤ ‖c‖ / 2 := fun k => by
    by_contra! hk
    have h1 := grow _ hk n
    rw [per] at h1
    have h2 : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg ((quad c)^[k] z))]
  have big : ∀ k, 2 ≤ ‖(quad c)^[k] z‖ := fun k => by
    have h1 := small (k + 1)
    rw [Function.iterate_succ_apply'] at h1
    set w := (quad c)^[k] z
    have h2 : ‖c‖ - ‖w ^ 2 + c‖ ≤ ‖w‖ ^ 2 := by
      have := norm_sub_norm_le c (-(w ^ 2))
      rw [norm_neg, norm_pow, sub_neg_eq_add, add_comm c] at this
      linarith
    have h3 : ‖w ^ 2 + c‖ ≤ ‖c‖ / 2 := h1
    nlinarith [norm_nonneg w]
  have key : ∀ k, (4 : ℝ) ^ k ≤ ‖deriv ((quad c)^[k]) z‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : deriv (quad c) ((quad c)^[k] z) = 2 * (quad c)^[k] z := by
        simp
      rw [show k + 1 = 1 + k by ring, deriv_quad_iterate_add, norm_mul, Function.iterate_one, h1,
        norm_mul, Complex.norm_two, pow_add, pow_one]
      exact mul_le_mul (by linarith [big k]) ih (by positivity) (by positivity)
  exact key n

/-- **Satellite copies shrink** (Section 3.3 and criterion (3.4)). The copy `N i` is covered by the
half disc of a chart `Ψ i` whose values are parameters with an orbit of period dividing `n i` and
multiplier below `e ^ (β i)`, where `n i → ∞` and `β i = o(n i)`. -/
theorem tendsto_diam_satellite {ι : Type*} {l : Filter ι} (n : ι → ℕ) (hn : Tendsto n l atTop)
    (β : ι → ℝ) (hβ : Tendsto (fun i => β i / n i) l (𝓝 0))
    (Ψ : ι → ℂ → ℂ) (hΨ : ∀ i, DifferentiableOn ℂ (Ψ i) (ball 0 1))
    (hV : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, ∃ z, (quad (Ψ i u))^[n i] z = z ∧
      ‖deriv ((quad (Ψ i u))^[n i]) z‖ < Real.exp (β i))
    (N : ι → Set ℂ) (hNc : ∀ i, IsCompact (N i)) (hNM : ∀ i, frontier (N i) ⊆ frontier Mset)
    (hNΨ : ∀ i, ∀ x ∈ N i, ∃ u : ℂ, ‖u‖ ≤ 1 / 2 ∧ Ψ i u = x) :
    Tendsto (fun i => diam (N i)) l (𝓝 0) := by
  have good : ∀ᶠ i in l, 1 ≤ n i ∧ Real.exp (β i) ≤ 4 ^ n i := by
    have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    filter_upwards [hn.eventually_ge_atTop 1, hβ.eventually (gt_mem_nhds h4)] with i hi1 hi2
    refine ⟨hi1, ?_⟩
    have hn0 : (0 : ℝ) < n i := by exact_mod_cast hi1
    rw [div_lt_iff₀ hn0] at hi2
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 ^ n i), Real.exp_le_exp, Real.log_pow,
      mul_comm]
    exact hi2.le
  obtain ⟨z₀, hz₀⟩ := nonempty_frontier_Mset
  -- one pair at each level: the ends of a diameter
  have pair : ∀ i, ∃ (g : ℂ → ℂ) (v : ℂ), DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z = z₀ ∨ g z ∈ Ψ i '' ball 0 1) ∧ g 0 ∈ frontier Mset ∧
      ‖v‖ < 1 ∧ Real.log ((1 + ‖v‖) / (1 - ‖v‖)) ≤ Real.log 9 ∧ diam (N i) ≤ ‖g 0 - g v‖ := by
    intro i
    by_cases h : (N i).Nontrivial
    · obtain ⟨x, hx, y, hy, hxf, -, hd⟩ := exists_diam_pair (hNc i) h
      obtain ⟨a, ha, hax⟩ := hNΨ i x hx
      obtain ⟨c, hc, hcy⟩ := hNΨ i y hy
      obtain ⟨g, v, hg, hm, h0, hv, hv1, hlog⟩ := exists_recentre (hΨ i) ha hc
      refine ⟨g, v, hg, fun z hz => .inr (hm hz), ?_, hv1, hlog, ?_⟩
      · rw [h0, hax]; exact hNM i hxf
      · rw [h0, hv, hax, hcy]; exact hd
    · refine ⟨fun _ => z₀, 0, differentiableOn_const _, fun _ _ => .inl rfl, hz₀, by simp, ?_, ?_⟩
      · simp only [norm_zero, add_zero, sub_zero, div_one, Real.log_one]
        exact Real.log_nonneg (by norm_num)
      · rw [not_nontrivial_iff] at h
        simp [diam_subsingleton h]
  choose g v hg himg h0 hv hlog hdiam using pair
  set G : ι → ℂ → ℂ := fun i =>
    if 1 ≤ n i ∧ Real.exp (β i) ≤ 4 ^ n i then g i else fun _ => z₀ with hG
  have hGimg : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, G i z = z₀ ∨
      (1 ≤ n i ∧ Real.exp (β i) ≤ 4 ^ n i) ∧ ∃ u ∈ ball (0 : ℂ) 1, Ψ i u = G i z := by
    intro i z hz
    by_cases hi : 1 ≤ n i ∧ Real.exp (β i) ≤ 4 ^ n i
    · simp only [G, ite_eq_left hi]
      rcases himg i z hz with h | h
      exacts [.inl h, .inr ⟨hi, h⟩]
    · exact .inl (by simp only [G, ite_eq_right hi])
  have hz₀M : z₀ ∈ Mset := frontier_Mset_subset hz₀
  have hlim := tendsto_norm_sub_of_eventually_omits (ι := ι) (l := l) (M := Mset) (g := G) (v := v)
    (L := Real.log 9)
    (fun i => by
      by_cases hi : 1 ≤ n i ∧ Real.exp (β i) ≤ 4 ^ n i
      · simp only [G, ite_eq_left hi]; exact hg i
      · simp only [G, ite_eq_right hi]; exact differentiableOn_const _)
    (fun i z hz => by
      rw [mem_ball_zero_iff]
      rcases hGimg i z hz with h | ⟨⟨h1, h2⟩, u, hu, h⟩
      · rw [h]; exact (norm_le_two_of_mem hz₀M).trans_lt (by norm_num)
      · rw [← h]
        obtain ⟨w, hw, hd⟩ := hV i u hu
        by_contra! h8
        exact (four_pow_le_norm_deriv h1 hw h8).not_gt (hd.trans_le h2))
    (fun b hb => by
      filter_upwards [eventually_exp_le_norm_deriv hb hn hβ] with i hi z hz h
      rcases hGimg i z hz with h' | ⟨-, u, hu, h'⟩
      · exact hb (h ▸ h' ▸ hz₀M)
      · obtain ⟨w, hw, hd⟩ := hV i u hu
        rw [h', h] at hw hd
        exact (hi w hw).not_gt hd)
    (Eventually.of_forall fun i => ⟨hv i, hlog i⟩)
    (Eventually.of_forall fun i => by
      by_cases hi : 1 ≤ n i ∧ Real.exp (β i) ≤ 4 ^ n i
      · simp only [G, ite_eq_left hi]; exact h0 i
      · simp only [G, ite_eq_right hi]; exact hz₀)
  refine squeeze_zero' (Eventually.of_forall fun _ => diam_nonneg) ?_ hlim
  filter_upwards [good] with i hi
  simp only [G, ite_eq_left hi]
  exact hdiam i

end TwoPoint

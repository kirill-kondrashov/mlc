import MlcUnconditional.Islands
import MlcUnconditional.ClassBridges
import MlcUnconditional.ContinuumRing

/-!
# Logarithms and the outer component

For stage 7 of `docs/plans/bounded_satellites.md`; the vertical arcs of `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal; the criterion is Eilenberg's.

* `exists_log_near`: if `x` is in the outer component of the complement of the compact set `T`, then `z - x` has a continuous logarithm on a neighbourhood of `T`. `mem_outer_of_log`: the converse.
* `NoTurn x ℓ ℓ' γ`: along the path `γ` the logarithm of `z - x` goes from the branch `ℓ` to the branch `ℓ'`.
* **`NoTurn.of_sameLifts`**: this is a property of the class of `γ`.
* `noTurn_of_trivial`: it holds for trivial paths, with one branch.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Foundations MLC.Foundations.Riem

noncomputable section

variable {T : Set ℂ} {x : ℂ}

/-- A logarithm of `z - y` for a point `y` far away. -/
lemma exists_far_log (hT : IsCompact T) (x : ℂ) : ∃ y ∈ outer T, (∀ z ∈ T, y - z ∈ slitPlane) ∧ y ≠ x := by
  obtain ⟨R, hR⟩ := hT.isBounded.exists_norm_le
  set r := max R ‖x‖ + 1 with hr
  have hr0 : 0 < r := by have := (norm_nonneg x).trans (le_max_right R ‖x‖); linarith
  have hE : IsPreconnected {w : ℂ | max R ‖x‖ < ‖w‖} := MLC.Research.WV1.isPreconnected_exterior ((norm_nonneg x).trans (le_max_right _ _))
  have hES : {w : ℂ | max R ‖x‖ < ‖w‖} ⊆ Tᶜ := fun w hw h => absurd (hR w h) (not_le.2 ((le_max_left _ _).trans_lt hw))
  have hn : ∀ q : ℝ, 0 ≤ q → ‖(q : ℂ)‖ = q := fun q hq => by rw [norm_real, Real.norm_of_nonneg hq]
  have hrE : (r : ℂ) ∈ {w : ℂ | max R ‖x‖ < ‖w‖} := by show max R ‖x‖ < ‖(r : ℂ)‖; rw [hn _ hr0.le]; linarith
  refine ⟨r, ⟨hES hrE, fun hb => ?_⟩, fun z hz => .inl ?_, fun e => ?_⟩
  · obtain ⟨B, hB⟩ := (hb.subset (hE.subset_connectedComponentIn hrE hES)).exists_norm_le
    have hm : r ≤ max B r := le_max_right _ _
    have := hB (((max B r + 1 : ℝ) : ℂ)) (by show max R ‖x‖ < ‖((max B r + 1 : ℝ) : ℂ)‖; rw [hn _ (by linarith)]; linarith)
    rw [hn _ (by linarith)] at this; linarith [le_max_left B r]
  · have h1 := (re_le_norm z).trans ((hR z hz).trans (le_max_left R ‖x‖))
    rw [sub_re, ofReal_re]; linarith
  · have h1 : ‖(r : ℂ)‖ = ‖x‖ := by rw [e]
    rw [hn _ hr0.le] at h1; linarith [le_max_right R ‖x‖]

/-- **A logarithm on a compact set** from the position of the point. -/
theorem exists_log_on (hT : IsCompact T) (hx : x ∈ outer T) : ∃ L : ℂ → ℂ, ContinuousOn L T ∧ ∀ z ∈ T, exp (L z) = z - x := by
  classical
  obtain ⟨y, hy, hys, -⟩ := exists_far_log hT x
  obtain ⟨L, hL⟩ := (Wind.mem_connectedComponentIn_iff_exists_log hT hx.1 hy.1).1 (by rw [outer_eq hT hx]; exact hy)
  refine ⟨fun z => (if h : z ∈ T then L ⟨z, h⟩ else 0) + (log (y - z) + Real.pi * I), ?_, fun z hz => ?_⟩
  · refine ContinuousOn.add ?_ (((continuous_const.sub continuous_id).continuousOn.clog hys).add continuousOn_const)
    rw [continuousOn_iff_continuous_domRestrict]
    have e : T.domRestrict (fun z => if h : z ∈ T then L ⟨z, h⟩ else 0) = L := funext fun z => by simp
    rw [e]; exact L.continuous
  · have h1 : y - z ≠ 0 := slitPlane_ne_zero (hys z hz)
    have h2 : z - y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h1
    simp only [hz, dite_true]
    rw [exp_add, exp_add, hL ⟨z, hz⟩, exp_log h1, exp_pi_mul_I]
    field_simp; ring

/-- **The converse**: a point with a logarithm is in the outer component. -/
theorem mem_outer_of_log (hT : IsCompact T) (hx : x ∉ T) {L : ℂ → ℂ} (hL : ContinuousOn L T) (hLe : ∀ z ∈ T, exp (L z) = z - x) : x ∈ outer T := by
  obtain ⟨y, hy, hys, -⟩ := exists_far_log hT x
  have hc : ContinuousOn (fun z => L z - (log (y - z) + Real.pi * I)) T := hL.sub (((continuous_const.sub continuous_id).continuousOn.clog hys).add continuousOn_const)
  have h1 : y ∈ connectedComponentIn Tᶜ x := by
    refine (Wind.mem_connectedComponentIn_iff_exists_log hT hx hy.1).2 ⟨⟨T.domRestrict (fun z => L z - (log (y - z) + Real.pi * I)), continuousOn_iff_continuous_domRestrict.1 hc⟩, fun z => ?_⟩
    have h1 : y - z ≠ 0 := slitPlane_ne_zero (hys z z.2)
    have h2 : (z : ℂ) - y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h1
    show exp (L z - (log (y - z) + Real.pi * I)) = _
    rw [exp_sub, exp_add, hLe z z.2, exp_log h1, exp_pi_mul_I]
    field_simp; ring
  rw [← outer_eq hT hy, ← connectedComponentIn_eq h1]
  exact mem_connectedComponentIn hx

lemma outer_anti {T' : Set ℂ} (h : T ⊆ T') : outer T' ⊆ outer T := fun z hz => ⟨fun h' => hz.1 (h h'), fun hb => hz.2 (hb.subset (connectedComponentIn_mono z (compl_subset_compl.2 h)))⟩

/-- **A logarithm near a compact set.** -/
theorem exists_log_near (hT : IsCompact T) (hx : x ∈ outer T) : ∃ (O : Set ℂ) (L : ℂ → ℂ), IsOpen O ∧ T ⊆ O ∧ ContinuousOn L O ∧ ∀ z ∈ O, exp (L z) = z - x := by
  have hT₁ : IsCompact (cthickening 1 T) := hT.cthickening
  obtain ⟨y, hy, -, -⟩ := exists_far_log hT₁ x
  have hyT : y ∈ outer T := outer_anti (self_subset_cthickening T) hy
  have hpc : IsPathConnected (outer T) := (isOpen_outer hT).isConnected_iff_isPathConnected.1 ⟨⟨x, hx⟩, isPreconnected_outer hT⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn x hx y hyT
  -- the path stays away from `T`
  have hd : Disjoint T (range γ) := disjoint_left.2 (by rintro z hz ⟨t, rfl⟩; exact (hγ t).1 hz)
  obtain ⟨δ, hδ, h1⟩ := hd.exists_cthickenings hT (isCompact_range γ.continuous).isClosed
  set ε := min δ 1 with hε
  have hε0 : 0 < ε := lt_min hδ one_pos
  have hT₂ : IsCompact (cthickening ε T) := hT.cthickening
  have hrange : range γ ⊆ (cthickening ε T)ᶜ := fun z hz h => disjoint_left.1 h1 (cthickening_mono (min_le_left _ _) T h) (self_subset_cthickening _ hz)
  have hy₂ : y ∈ outer (cthickening ε T) := outer_anti (cthickening_mono (min_le_right _ _) T) hy
  have hx₂ : x ∈ outer (cthickening ε T) := by
    rw [← outer_eq hT₂ hy₂]
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨1, γ.target⟩ hrange ⟨0, γ.source⟩
  obtain ⟨L, hL, hLe⟩ := exists_log_on hT₂ hx₂
  exact ⟨thickening ε T, L, isOpen_thickening, self_subset_thickening hε0 T, hL.mono (thickening_subset_cthickening ε T), fun z hz => hLe z (thickening_subset_cthickening ε T hz)⟩

/-! ### Paths along which the logarithm does not turn -/

/-- Along `γ` the logarithm of `z - x` goes from the branch `ℓ` to the branch `ℓ'`. -/
def NoTurn (x : ℂ) (ℓ ℓ' : ℂ → ℂ) (γ : ℝ → ℂ) : Prop := ∃ L : ℝ → ℂ, ContinuousOn L (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, exp (L t) = γ t - x) ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), L t = ℓ (γ t)) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), rev L t = ℓ' (rev γ t)

/-- `ℓ` is a branch of the logarithm of `z - x` near `A`. -/
structure LogBranch (x : ℂ) (A : Set ℂ) (ℓ : ℂ → ℂ) : Prop where
  near : ∃ O, IsOpen O ∧ A ⊆ O ∧ ContinuousOn ℓ O ∧ ∀ z ∈ O, exp (ℓ z) = z - x

variable {P P₁ P₂ : ℂ → ℂ} {Y A B : Set ℂ} {ℓ ℓ' : ℂ → ℂ} {γ γ' σ σ' : ℝ → ℂ} {m n : Moebius}

/-- The logarithm of the covering map. -/
lemma exists_log_cover (hP : Dom Y P) (hx : x ∉ Y) : ∃ Λ : ℂ → ℂ, ContinuousOn Λ upper ∧ ∀ z ∈ upper, exp (Λ z) = (P ∘ uncayley) z - x := by
  have hsc : IsSimplyConnected upper := isSimplyConnected_of_convex (convex_halfSpace_im_gt 0) ⟨I, by simp [upper]⟩
  obtain ⟨Λ, h1, h2⟩ := exists_log_of_isSimplyConnected isOpen_upper hsc (hP.cov.halfPlane.1.sub_const x) fun z hz h => hx (sub_eq_zero.1 h ▸ hP.cov.halfPlane.2.1 hz)
  exact ⟨Λ, h1.continuousOn, h2⟩

/-- **On a collar the logarithm of the covering map is one branch.** -/
theorem branch_on_collar (hP : Dom Y P) (hK : RingCov Y A P₁) (hA : IsCompact A) (hAn : A.Nonempty) (hℓ : LogBranch x A ℓ) {Λ : ℂ → ℂ} (hΛ : ContinuousOn Λ upper) (hΛe : ∀ z ∈ upper, exp (Λ z) = (P ∘ uncayley) z - x) (hm : Coord P P₁ m) (b : Begins σ m)
    (h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Λ (σ t) = ℓ ((P ∘ uncayley) (σ t))) (b' : Begins σ' m) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Λ (σ' t) = ℓ ((P ∘ uncayley) (σ' t)) := by
  obtain ⟨O, hO, hAO, hc, he⟩ := hℓ.near
  obtain ⟨ε, hε, h1⟩ := hA.exists_thickening_subset_open hO hAO
  obtain ⟨l, hl⟩ := hK.ring
  obtain ⟨θ, hθ, h2⟩ := exists_low_near hl hε
  have hsu : sector m θ ⊆ upper := by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
  have hmO : MapsTo (P ∘ uncayley) (sector m θ) O := by
    rintro _ ⟨z, ⟨hz, hza⟩, rfl⟩
    refine h1 ((mem_thickening_iff_infDist_lt hAn).2 ?_)
    rw [hm z hz]; exact h2 z hz hza
  obtain ⟨n, hn⟩ := log_unique_on (isPreconnected_sector m θ) (hΛ.mono hsu) (hc.comp (hP.cov.halfPlane.1.continuousOn.mono hsu) hmO) fun z hz => by rw [hΛe z (hsu hz)]; exact (he _ (hmO hz)).symm
  have hn0 : n = 0 := by
    obtain ⟨t, t1, t2⟩ := (h0.and (b θ hθ)).exists
    have h3 : Λ (σ t) = ℓ ((P ∘ uncayley) (σ t)) + n * (2 * Real.pi * I) := hn _ t2
    rw [t1] at h3
    have h4 : (n : ℂ) * (2 * Real.pi * I) = 0 := by linear_combination -h3
    exact_mod_cast (mul_eq_zero.1 h4).resolve_right two_pi_I_ne_zero
  filter_upwards [b' θ hθ] with t ht
  have h5 : Λ (σ' t) = ℓ ((P ∘ uncayley) (σ' t)) + n * (2 * Real.pi * I) := hn _ ht
  rw [h5, hn0, Int.cast_zero, zero_mul, add_zero]

lemma tendsto_rev : MapsTo (fun t : ℝ => 1 - t) (Ioo 0 1) (Ioo 0 1) := fun _ ht => mem_rev ht

/-- **The turning is a property of the class of the path.** -/
theorem NoTurn.of_sameLifts (hP : Dom Y P) (hK : RingCov Y A P₁) (hK₂ : RingCov Y B P₂) (hA : IsCompact A) (hAn : A.Nonempty) (hB : IsCompact B) (hBn : B.Nonempty) (hx : x ∉ Y) (hℓ : LogBranch x A ℓ) (hℓ' : LogBranch x B ℓ') (h : SameLifts P P₁ P₂ γ γ') (hγ : NoTurn x ℓ ℓ' γ) : NoTurn x ℓ ℓ' γ' := by
  obtain ⟨σ, σ', m, n, l1, l2, hm, hn, b1, b2, e1, e2⟩ := h
  obtain ⟨L, L1, L2, L3, L4⟩ := hγ
  obtain ⟨Λ₀, hΛ₀, hΛ₀e⟩ := exists_log_cover hP hx
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  -- shift the logarithm of the covering map to that of the path
  have hpre : PreconnectedSpace (Ioo (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  obtain ⟨k, hk⟩ := Wind.continuous_log_unique (continuousOn_iff_continuous_domRestrict.1 L1) (continuousOn_iff_continuous_domRestrict.1 (hΛ₀.comp l1.cont l1.maps)) fun t : Ioo (0 : ℝ) 1 => by
    show exp (L t) = exp (Λ₀ (σ t))
    rw [L2 t t.2, hΛ₀e _ (l1.maps t.2), l1.eq t t.2]
  set Λ : ℂ → ℂ := fun z => Λ₀ z + k * (2 * Real.pi * I) with hΛd
  have hΛ : ContinuousOn Λ upper := hΛ₀.add continuousOn_const
  have hΛe : ∀ z ∈ upper, exp (Λ z) = (P ∘ uncayley) z - x := fun z hz => by simp only [hΛd]; rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, hΛ₀e z hz]
  have hLσ : ∀ t ∈ Ioo (0 : ℝ) 1, L t = Λ (σ t) := fun t ht => hk ⟨t, ht⟩
  refine ⟨fun t => Λ (σ' t), hΛ.comp l2.cont l2.maps, fun t ht => by rw [hΛe _ (l2.maps ht), l2.eq t ht], ?_, ?_⟩
  · have h1 := branch_on_collar hP hK hA hAn hℓ hΛ hΛe hm b1 (by filter_upwards [L3, hI] with t ht ht1; rw [← hLσ t ht1, ht, l1.eq t ht1]) b2
    filter_upwards [h1, hI] with t ht ht1; rw [ht, l2.eq t ht1]
  · have h1 := branch_on_collar (σ := rev σ) (σ' := rev σ') hP hK₂ hB hBn hℓ' hΛ hΛe hn e1 (by filter_upwards [L4, hI] with t ht ht1; rw [l1.reverse.eq t ht1, ← ht]; exact (hLσ _ (mem_rev ht1)).symm) e2
    filter_upwards [h1, hI] with t ht ht1
    rw [l2.reverse.eq t ht1] at ht; exact ht

/-- **Trivial paths do not turn.** -/
theorem noTurn_of_trivial (hP : Dom Y P) (hK : RingCov Y A P₁) (hA : IsCompact A) (hAn : A.Nonempty) (hx : x ∉ Y) (hℓ : LogBranch x A ℓ) (hγ : IsPath Y A A γ) (h : Trivial Y A γ) : NoTurn x ℓ ℓ γ := by
  obtain ⟨m, n, hmn⟩ := exists_hasMarks hP hK hK hγ
  have heq := (trivial_iff hP hK hmn).1 h
  obtain ⟨σ, l1, hm, hn, b1, b2⟩ := hmn
  obtain ⟨Λ₀, hΛ₀, hΛ₀e⟩ := exists_log_cover hP hx
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  -- choose the logarithm of the covering map to be the branch at the beginning
  obtain ⟨O, hO, hAO, hc, he⟩ := hℓ.near
  obtain ⟨ε, hε, h1⟩ := hA.exists_thickening_subset_open hO hAO
  obtain ⟨l, hl⟩ := hK.ring
  obtain ⟨θ, hθ, h2⟩ := exists_low_near hl hε
  have hsu : sector m θ ⊆ upper := by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
  have hmO : MapsTo (P ∘ uncayley) (sector m θ) O := by
    rintro _ ⟨z, ⟨hz, hza⟩, rfl⟩
    refine h1 ((mem_thickening_iff_infDist_lt hAn).2 ?_)
    rw [hm z hz]; exact h2 z hz hza
  obtain ⟨k, hk⟩ := log_unique_on (isPreconnected_sector m θ) (hc.comp (hP.cov.halfPlane.1.continuousOn.mono hsu) hmO) (hΛ₀.mono hsu) fun z hz => by rw [hΛ₀e z (hsu hz)]; exact he _ (hmO hz)
  set Λ : ℂ → ℂ := fun z => Λ₀ z + k * (2 * Real.pi * I) with hΛd
  have hΛe : ∀ z ∈ upper, exp (Λ z) = (P ∘ uncayley) z - x := fun z hz => by simp only [hΛd]; rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, hΛ₀e z hz]
  refine ⟨fun t => Λ (σ t), (hΛ₀.add continuousOn_const).comp l1.cont l1.maps, fun t ht => by rw [hΛe _ (l1.maps ht), l1.eq t ht], ?_, ?_⟩
  · filter_upwards [b1 θ hθ, hI] with t ht ht1
    rw [← l1.eq t ht1]; exact (hk _ ht).symm
  · filter_upwards [((heq _).2 b2) θ hθ, hI] with t ht ht1
    rw [← l1.reverse.eq t ht1]; exact (hk _ ht).symm

end

end MLC.Waves

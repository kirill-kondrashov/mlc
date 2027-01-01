import TauCeti.Topology.Continuum
import MlcUnconditional.QcFamily
import MlcUnconditional.RayCore
import Mlc.Foundations.FDynWakeConnected

/-!
# If the parameters in all copies are quasiconformally conjugate, there is only one

For stage 11 of `docs/plans/bounded_satellites.md`; Proposition "Open and closed" of `docs/independent`, Section 13. No code of Kurik, no result of Jaswal; no theorem on invariant line fields.

* `QcConj x y`: `z² + x` and `z² + y` are conjugate by a quasiconformal map that is conformal near infinity.
* `subset_closure_of_finite`: a connected open set in `M` that comes near a point of an open set `P` is in the closure of `P`, if `M` meets the frontier of `P` in a finite set.
* **`subsingleton_of_qcConj`**: let `Q` be a compact intersection of closures of such sets `P`, in `M`. If any two different points of `Q` are conjugate in this way, `Q` is a point: by the family of an invariant coefficient every point of `Q` is an inner point of `Q`.
* **`locallyConnectedAt_of_qcConj`**: so `M` is locally connected at a parameter with puzzle periods without a bound, if the parameters that are in all copies at `c` are conjugate to each other.
-/

open Set Filter Topology Metric NoWanderingDomains

namespace MLC.Qc

open MLC.Quadratic MLC.Necklace

/-- A quasiconformal conjugacy that is conformal near infinity. -/
def QcConj (x y : ℂ) : Prop := ∃ (h : ℂ → ℂ) (b : BeltramiCoeff) (R : ℝ), IsQCAnalytic h b ∧ (∀ z : ℂ, R < ‖z‖ → b.μ z = 0) ∧ ∀ z, h (fc x z) = fc y (h z)

/-- A connected open set in `M` near a point of `P` is in the closure of `P`. -/
theorem subset_closure_of_finite {V P : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (hVM : V ⊆ MandelbrotSet) (hP : IsOpen P) (hfin : (MandelbrotSet ∩ frontier P).Finite) (hmeet : (V ∩ closure P).Nonempty) : V ⊆ closure P := by
  -- the part in the closure is open in `V`
  have hloc : ∀ z ∈ V ∩ closure P, closure P ∈ 𝓝 z := fun z ⟨hzV, hzP⟩ => by
    by_cases hz : z ∈ P
    · exact mem_of_superset (hP.mem_nhds hz) subset_closure
    have hzf : z ∈ frontier P := ⟨hzP, by rwa [hP.interior_eq]⟩
    have h1 : V ∩ ((MandelbrotSet ∩ frontier P) \ {z})ᶜ ∈ 𝓝 z := inter_mem (hV.mem_nhds hzV) ((hfin.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 h1
    have h2 : IsPreconnected (ball z ε \ {z}) := isPreconnected_ball_diff_center z hε
    have h3 : Disjoint (ball z ε \ {z}) (frontier P) := disjoint_left.2 fun w hw hwf => (hB hw.1).2 ⟨⟨hVM (hB hw.1).1, hwf⟩, hw.2⟩
    obtain ⟨w, hw, hwP⟩ := mem_closure_iff.1 hzP _ isOpen_ball (mem_ball_self hε)
    have hwz : w ≠ z := fun e => hz (e ▸ hwP)
    have h4 : ball z ε \ {z} ⊆ P := by
      refine h2.subset_left_of_subset_union hP isClosed_closure.isOpen_compl (disjoint_left.2 fun a ha ha' => ha' (subset_closure ha)) (fun a ha => ?_) ⟨w, ⟨hw, hwz⟩, hwP⟩
      by_cases h : a ∈ closure P
      · exact .inl (by_contra fun h' => disjoint_left.1 h3 ha ⟨h, by rwa [hP.interior_eq]⟩)
      · exact .inr h
    refine mem_of_superset (ball_mem_nhds z hε) fun a ha => ?_
    by_cases h : a = z
    · rw [h]; exact hzP
    · exact subset_closure (h4 ⟨ha, h⟩)
  have h5 : V ⊆ interior (closure P) := by
    refine hVc.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl (disjoint_left.2 fun a ha ha' => ha' (interior_subset ha)) (fun a ha => ?_) ?_
    · by_cases h : a ∈ closure P
      · exact .inl (mem_interior_iff_mem_nhds.2 (hloc a ⟨ha, h⟩))
      · exact .inr h
    · obtain ⟨z, hz⟩ := hmeet
      exact ⟨z, hz.1, mem_interior_iff_mem_nhds.2 (hloc z hz)⟩
  exact h5.trans interior_subset

/-- **An open connected set of parameters of `M` around `x`**, if `x` is conjugate to another parameter. -/
theorem exists_open_of_qcConj {x y : ℂ} (hx : x ∈ MandelbrotSet) (hxy : x ≠ y) (h : QcConj x y) : ∃ V : Set ℂ, IsOpen V ∧ IsPreconnected V ∧ V ⊆ MandelbrotSet ∧ x ∈ V := by
  obtain ⟨h, b, R, h1, h2, h3⟩ := h
  obtain ⟨κ, k1, k2, k3, k4⟩ := exists_family h2 (preserves_of_conj h1 h3)
  set Ω : Set ℂ := {t : ℂ | ‖t‖ * b.normInf < 1} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt (by fun_prop) continuous_const
  have hn := b.normInf_nonneg
  have h0 : (0 : ℂ) ∈ Ω := by simp [hΩ]
  have h1' : (1 : ℂ) ∈ Ω := by simpa [hΩ] using b.normInf_lt_one
  have hΩc : IsPreconnected Ω := by
    refine Convex.isPreconnected fun s hs t ht u v hu hv huv => ?_
    have hs' : ‖s‖ * b.normInf < 1 := hs
    have ht' : ‖t‖ * b.normInf < 1 := ht
    show ‖u • s + v • t‖ * b.normInf < 1
    have e1 : ‖u • s + v • t‖ ≤ u * ‖s‖ + v * ‖t‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    have e2 : ‖u • s + v • t‖ * b.normInf ≤ u * (‖s‖ * b.normInf) + v * (‖t‖ * b.normInf) := (mul_le_mul_of_nonneg_right e1 hn).trans (le_of_eq (by ring))
    rcases hu.eq_or_lt with rfl | hu'
    · rw [zero_add] at huv; subst huv; linarith
    · nlinarith
  refine ⟨κ '' Ω, ?_, hΩc.image _ k1.continuousOn, ?_, ⟨0, h0, k2⟩⟩
  · rcases k1.is_constant_or_isOpen hΩc with ⟨w, hw⟩ | ho
    · exact absurd (k2.symm.trans ((hw 0 h0).trans ((hw 1 h1').symm.trans (k4 y h h1 h3)))) hxy
    · exact ho Ω Subset.rfl hΩo
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨ψ, p1, p2, p3⟩ := k3 t ht
    have horb : ∀ n, (fc (κ t))^[n] 0 = ψ ((fc x)^[n] 0) := fun n => by
      induction n with
      | zero => exact p2.symm
      | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', p3]
    obtain ⟨A, hA⟩ := hx
    obtain ⟨A', hA'⟩ := ((isCompact_closedBall (0 : ℂ) A).image p1.continuous).isBounded.exists_norm_le
    refine ⟨A', fun n => ?_⟩
    show ‖(fc (κ t))^[n] 0‖ ≤ A'
    rw [horb]
    exact hA' _ ⟨_, mem_closedBall_zero_iff.2 (hA n), rfl⟩

/-- The open and closed argument uses only interior membership. -/
theorem subsingleton_of_interior_off_countable {ι : Type*} {P : ι → Set ℂ} (hP : ∀ i, IsOpen (P i)) (hfin : ∀ i, (MandelbrotSet ∩ frontier (P i)).Finite) {Q : Set ℂ} (hQ : Q = ⋂ i, closure (P i)) (hQc : IsCompact Q) {E : Set ℂ} (hE : E.Countable) (h : ∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x ≠ y → x ∈ interior MandelbrotSet) : (Q \ E).Subsingleton := by
  by_contra hne
  rw [not_subsingleton_iff] at hne
  have hint : Q \ E ⊆ interior Q := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hne.exists_ne x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (h x hx y hy hyx.symm))
    have v4 := mem_ball_self (x := x) hr
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (ball_mem_nhds x hr) fun z hz => ?_)
    have hxQ := hx.1
    rw [hQ] at hxQ ⊢
    exact mem_iInter.2 fun i => subset_closure_of_finite isOpen_ball (convex_ball x r).isPreconnected hball (hP i) (hfin i)
      ⟨x, v4, mem_iInter.1 hxQ i⟩ hz
  have hconn := hE.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨x,hx⟩ := hne.nonempty
  have hall : Eᶜ ⊆ interior Q := by
    refine hconn.isPreconnected.subset_left_of_subset_union isOpen_interior
      hQc.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) ?_ ⟨x,hx.2,hint hx⟩
    intro z hz
    by_cases h : z ∈ Q
    · exact Or.inl (hint ⟨h,hz⟩)
    · exact Or.inr h
  have hfull := closure_minimal (hall.trans interior_subset) hQc.isClosed
  rw [(hE.dense_compl ℝ).closure_eq, univ_subset_iff] at hfull
  exact noncompact_univ ℂ (hfull ▸ hQc)

/-- Even without connectedness of the intersection there is at most one
nonexceptional point. The conjugacy family may pass through exceptional points. -/
theorem subsingleton_of_qcConj_off_countable {ι : Type*} {P : ι → Set ℂ} (hP : ∀ i, IsOpen (P i)) (hfin : ∀ i, (MandelbrotSet ∩ frontier (P i)).Finite) {Q : Set ℂ} (hQ : Q = ⋂ i, closure (P i)) (hQc : IsCompact Q) (hQM : Q ⊆ MandelbrotSet) {E : Set ℂ} (hE : E.Countable) (h : ∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x ≠ y → QcConj x y) : (Q \ E).Subsingleton := by
  refine subsingleton_of_interior_off_countable hP hfin hQ hQc hE fun x hx y hy hxy => ?_
  obtain ⟨V,ho,_,hs,hv⟩ := exists_open_of_qcConj (hQM hx.1) hxy (h x hx y hy hxy)
  exact interior_maximal hs ho hv

/-- **Open and closed.** -/
theorem subsingleton_of_qcConj {ι : Type*} {P : ι → Set ℂ} (hP : ∀ i, IsOpen (P i)) (hfin : ∀ i, (MandelbrotSet ∩ frontier (P i)).Finite) {Q : Set ℂ} (hQ : Q = ⋂ i, closure (P i)) (hQc : IsCompact Q) (hQM : Q ⊆ MandelbrotSet) (h : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → QcConj x y) : Q.Subsingleton := by
  simpa using subsingleton_of_qcConj_off_countable hP hfin hQ hQc hQM countable_empty
    (fun x hx y hy => h x hx.1 y hy.1)

private theorem locallyConnectedAt_of_interior_off_countable {c : ℂ} (hc : c ∈ MandelbrotSet) (hunb : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q) {E : Set ℂ} (hE : E.Countable) (h : ∀ x y : ℂ, x ∉ E → y ∉ E → (∀ (q : ℕ) (C : RayCopy c q), x ∈ C.carrier ∧ y ∈ C.carrier) → x ≠ y → x ∈ interior MandelbrotSet) : Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  classical
  set ι := (Σ q : ℕ, RayCopy c q) × ℕ with hι
  set P : ι → Set ℂ := fun i => i.1.2.para i.2 with hP
  set Q : Set ℂ := ⋂ i, closure (P i) with hQ
  have hmem : ∀ x, x ∈ Q ↔ ∀ (q : ℕ) (C : RayCopy c q), x ∈ C.carrier := fun x =>
    ⟨fun hx q C => mem_iInter.2 fun n => mem_iInter.1 hx (⟨q, C⟩, n), fun hx => mem_iInter.2 fun i => mem_iInter.1 (hx _ i.1.2) i.2⟩
  obtain ⟨q₀, -, hq₀⟩ := hunb 0
  obtain ⟨C₀⟩ := exists_rayCopy hc hq₀
  have hQ0 : Q ⊆ C₀.carrier := fun x hx => (hmem x).1 hx _ C₀
  have hQc : IsCompact Q := C₀.isCompact.of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) hQ0
  have hp : IsPreconnected Q := by
    let : Nonempty (Σ q, RayCopy c q) := ⟨⟨q₀,C₀⟩⟩
    have eq : Q = ⋂ i : Σ q, RayCopy c q, i.2.carrier := by
      ext z
      rw [hmem, mem_iInter]
      exact ⟨fun h i => h _ i.2, fun h q C => h ⟨q,C⟩⟩
    rw [eq]
    refine TauCeti.isPreconnected_iInter_of_directed ?_ (fun i => i.2.isCompact)
      (fun i => i.2.isPreconnected)
    intro i j
    obtain ⟨a,ha⟩ := i.2.exists_carrier_subset hc
    obtain ⟨b,hb⟩ := j.2.exists_carrier_subset hc
    obtain ⟨q,hq,hper⟩ := hunb (max a b)
    obtain ⟨C⟩ := exists_rayCopy hc hper
    exact ⟨⟨q,C⟩, ha q C ((le_max_left _ _).trans_lt hq), hb q C ((le_max_right _ _).trans_lt hq)⟩
  have hsmall := subsingleton_of_interior_off_countable (P := P) (fun i => i.1.2.isOpen_para i.2)
    (fun i => i.1.2.finite_frontier i.2) hQ hQc hE
    fun x hx y hy => h x y hx.2 hy.2 (fun q C => ⟨(hmem x).1 hx.1 q C, (hmem y).1 hy.1 q C⟩)
  have hsub := (hsmall.countable.union hE).isTotallyDisconnected Q (by grind) hp
  have hcQ : c ∈ Q := (hmem c).2 fun q C => C.self_mem
  -- finitely many pieces are enough
  refine locallyConnectedAt_of_small hc fun ε hε => ?_
  have hKc : IsCompact (C₀.carrier \ ball c (ε / 3)) := C₀.isCompact.diff isOpen_ball
  obtain ⟨u, hu⟩ := hKc.elim_finite_subfamily_closed (fun i => closure (P i)) (fun _ => isClosed_closure) (disjoint_left.2 fun x h1 h2 => h1.2 (by rw [hsub h2 hcQ]; exact mem_ball_self (by positivity)))
  choose N hN using fun i : ι => i.1.2.exists_carrier_subset hc
  obtain ⟨N₀, hN₀⟩ := C₀.exists_carrier_subset hc
  obtain ⟨q, hq, hqp⟩ := hunb (max N₀ (u.sup N))
  obtain ⟨C⟩ := exists_rayCopy hc hqp
  have hCb : C.carrier ⊆ ball c (ε / 3) := fun x hx => by
    by_contra hxb
    have h1 : x ∈ (C₀.carrier \ ball c (ε / 3)) ∩ ⋂ i ∈ u, closure (P i) := by
      refine ⟨⟨hN₀ q C ((le_max_left _ _).trans_lt hq) hx, hxb⟩, mem_iInter₂.2 fun i hi => ?_⟩
      exact mem_iInter.1 (hN i q C (((Finset.le_sup hi).trans (le_max_right _ _)).trans_lt hq) hx) i.2
    exact disjoint_left.1 hu h1.1 h1.2
  refine ⟨q, C, ?_⟩
  calc diam C.carrier ≤ diam (ball c (ε / 3)) := diam_mono hCb isBounded_ball
    _ ≤ 2 * (ε / 3) := diam_ball (by positivity)
    _ < ε := by linarith

/-- **Local connectivity from conjugacies.** `c` has puzzle periods without a bound, and outside a countable set any two parameters that are in all copies at `c` are conjugate by a quasiconformal map that is conformal near infinity. -/
theorem locallyConnectedAt_of_qcConj_off_countable {c : ℂ} (hc : c ∈ MandelbrotSet) (hunb : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q) {E : Set ℂ} (hE : E.Countable) (h : ∀ x y : ℂ, x ∉ E → y ∉ E → (∀ (q : ℕ) (C : RayCopy c q), x ∈ C.carrier ∧ y ∈ C.carrier) → x ≠ y → QcConj x y) : Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  refine locallyConnectedAt_of_interior_off_countable hc hunb hE fun x y hx hy hxy hne => ?_
  obtain ⟨q,_,hp⟩ := hunb 0
  obtain ⟨C⟩ := exists_rayCopy hc hp
  obtain ⟨V,ho,_,hs,hv⟩ := exists_open_of_qcConj (C.subset_mandelbrot (hxy q C).1)
    hne (h x y hx hy hxy hne)
  exact interior_maximal hs ho hv

/-- Countably many common boundary points suffice. -/
theorem locallyConnectedAt_of_countable_boundary {c : ℂ} (hc : c ∈ MandelbrotSet)
    (hunb : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q)
    (h : {x ∈ frontier MandelbrotSet | ∀ q, ∀ C : RayCopy c q, x ∈ C.carrier}.Countable) :
    Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  refine locallyConnectedAt_of_interior_off_countable hc hunb h fun x y hx _ hxy _ => ?_
  obtain ⟨q,_,hp⟩ := hunb 0
  obtain ⟨C⟩ := exists_rayCopy hc hp
  by_contra hi
  exact hx ⟨⟨subset_closure (C.subset_mandelbrot (hxy q C).1),hi⟩,fun i D => (hxy i D).1⟩

/-- The version with no exceptional parameters. -/
theorem locallyConnectedAt_of_qcConj {c : ℂ} (hc : c ∈ MandelbrotSet) (hunb : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q) (h : ∀ x y : ℂ, (∀ (q : ℕ) (C : RayCopy c q), x ∈ C.carrier ∧ y ∈ C.carrier) → x ≠ y → QcConj x y) : Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  exact locallyConnectedAt_of_qcConj_off_countable hc hunb countable_empty fun x y _ _ => h x y

/-- Only the open pieces of a chosen sequence of copies matter for the conjugacy. -/
theorem locallyConnectedAt_of_qcConj_on_pieces {c : ℂ} (hc : c ∈ MandelbrotSet)
    (hunb : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q) {q : ℕ → ℕ} (C : ∀ n, RayCopy c (q n))
    (h : ∀ x y : ℂ, (∀ n m, x ∈ (C n).para m ∧ y ∈ (C n).para m) → x ≠ y → QcConj x y) :
    Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  let E := ⋃ n, ⋃ m, MandelbrotSet ∩ frontier ((C n).para m)
  have hE : E.Countable := countable_iUnion fun n => countable_iUnion fun m =>
    ((C n).finite_frontier m).countable
  refine locallyConnectedAt_of_qcConj_off_countable hc hunb hE fun x y hx hy hxy => h x y ?_
  intro n m
  have inside : ∀ z ∈ (C n).carrier, z ∉ E → z ∈ (C n).para m := by
    intro z hz he
    by_contra ho
    exact he (mem_iUnion₂.2 ⟨n,m,(C n).subset_mandelbrot hz, mem_iInter.1 hz m,
      fun hi => ho (interior_subset hi)⟩)
  exact ⟨inside x (hxy _ (C n)).1 hx, inside y (hxy _ (C n)).2 hy⟩

end MLC.Qc

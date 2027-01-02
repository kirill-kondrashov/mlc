module

public import Theorem41.Expansion
public import Theorem41.Pairs
public import MLC.Main

/-! # The cited inputs of Theorem 4.1, from K. Kurik's library

The inputs of Section 3.1 for the tunings of Douady and Hubbard, in the form the two-point argument
of `Theorem41.Pairs` uses.

* `frontier_copy`: the boundary of a small copy lies in `∂M` (the wake argument of Lemma 2.4);
* `satellite_charts_of`: the satellite comparison (3.2) at large records: the multiplier chart of
  the parent component reaches the whole child copy near the attachment, and the multipliers of the
  periodic orbits along it are given by the chart coordinate;
* `data`: the primitive comparison [JasP, Section 8, Corollary 9.2] in test domains
  `Ω ⊆ {‖B_p‖ ≤ L}`, and `satellite_charts_of` for these tunings.

None of the size bounds of the library is used.

`recordInputs'` and `data` are adapted from `MLC/WrA.lean` (`recordInputsW`) and `MLC/BdG.lean`
(`sizes₁`, `primitive_sizes₁`) of K. Kurik, `mandelbrot-mlc`, Apache-2.0 (see `NOTICE`). The
constructions are his; the conclusions are changed to keep the charts, multipliers and domains
instead of the size bounds that he derives from them. -/

@[expose] public section

open Set Filter Topology Metric Complex Polynomial
open scoped Real

namespace MLC.Theorem41

open MLC.Bd

/-- The tuning maps of Douady and Hubbard, prime small copies and their straightenings. -/
noncomputable abbrev T : TuningData := Tn.TT Tn.dht

/-! ## The boundary of a small copy -/

/-- the parameters whose critical orbit is eventually periodic are countable -/
lemma countable_preperiodic :
    {c : ℂ | ∃ i m, 0 < m ∧ (f c)^[m + i] 0 = (f c)^[i] 0}.Countable := by
  have hr : ∀ n, (f 3)^[n] 0 = (((fun x : ℝ => x ^ 2 + 3)^[n] 0 : ℝ) : ℂ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp [f]
  have hm : StrictMono fun n => (fun x : ℝ => x ^ 2 + 3)^[n] 0 := strictMono_nat_of_lt_succ
    fun n => by
      rw [Function.iterate_succ_apply']
      nlinarith [sq_nonneg ((fun x : ℝ => x ^ 2 + 3)^[n] 0 - 1 / 2)]
  have hsub : {c : ℂ | ∃ i m, 0 < m ∧ (f c)^[m + i] 0 = (f c)^[i] 0} ⊆
      ⋃ (i : ℕ) (m : ℕ) (_ : 0 < m), {c | (Zpoly (m + i) - Zpoly i).IsRoot c} := by
    rintro c ⟨i, m, hm0, h⟩
    refine mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨m, hm0, ?_⟩⟩
    simp only [mem_ofPred_eq, IsRoot.def, eval_sub, eval_Zpoly, sub_eq_zero]
    exact h
  refine (countable_iUnion fun i => countable_iUnion fun m => countable_iUnion fun hm0 =>
    (finite_setOfPred_isRoot fun h => ?_).countable).mono hsub
  have h1 := congrArg (fun p : ℂ[X] => p.eval 3) h
  simp only [eval_sub, eval_Zpoly, eval_zero, sub_eq_zero, hr, ofReal_inj] at h1
  have := hm.injective h1
  omega

/-- a non-empty open subset of `M` is uncountable, as `M` is connected -/
lemma not_countable_of_isOpen {O : Set M} (hO : IsOpen O) (hne : O.Nonempty) : ¬ O.Countable := by
  intro hc
  have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 Btt.conn_M.isPreconnected
  obtain ⟨u, hu⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO u hu
  obtain ⟨v, hv⟩ : ∃ v : M, v ≠ u := by
    have h0 : (⟨0, zero_mem_M⟩ : M) ≠ ⟨-1, TwoPoint.neg_one_mem_Mset⟩ := by
      simp [Subtype.ext_iff]
    rcases eq_or_ne (⟨0, zero_mem_M⟩ : M) u with h | h
    exacts [⟨_, fun h' => h0 (h.trans h'.symm)⟩, ⟨_, h⟩]
  set δ := min ε (dist v u) with hδ
  have hδ0 : 0 < δ := lt_min hε (dist_pos.2 hv)
  have hsub : Ioo 0 δ ⊆ (fun y => dist y u) '' O := fun t ht => by
    have h1 : t ∈ Icc (dist u u) (dist v u) := by
      rw [dist_self]; exact ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
    obtain ⟨y, hy⟩ := intermediate_value_univ u v (continuous_id.dist continuous_const) h1
    exact ⟨y, hball (by rw [mem_ball, show dist y u = t from hy]; exact ht.2.trans_le (min_le_left _ _)),
      hy⟩
  have h1 := Cardinal.le_aleph0_iff_set_countable.2 ((hc.image _).mono hsub)
  rw [Cardinal.mk_Ioo_real hδ0] at h1
  exact h1.not_gt Cardinal.aleph0_lt_continuum

/-- **The boundary of a small copy lies in `∂M`.** A component of the interior of `M` that meets
the copy contains a point of the copy with infinite critical orbit, hence lies in the copy. -/
lemma frontier_copy (w : List T.P) (i : T.P) :
    frontier (range fun c => ((T.comp (w ++ [i]) c : M) : ℂ)) ⊆ frontier M := by
  obtain ⟨s, s', P, h, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
  have himg : (range fun c => ((T.comp (w ++ [i]) c : M) : ℂ)) =
      Tun.Co (T.wordPeriod (w ++ [i])) s s' (T.root (w ++ [i])) := by
    rw [← h.img, ← range_comp]; rfl
  have hcont : Continuous (T.comp (w ++ [i])) := T.continuous_comp _
  have hNc : IsCompact (range fun c => ((T.comp (w ++ [i]) c : M) : ℂ)) := by
    have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
    exact isCompact_range (continuous_subtype_val.comp hcont)
  intro x hx
  rw [hNc.isClosed.frontier_eq] at hx
  obtain ⟨⟨u, rfl⟩, hint⟩ := hx
  refine ⟨subset_closure (T.comp (w ++ [i]) u).2, fun hxM => hint ?_⟩
  set W := connectedComponentIn (interior M) (T.comp (w ++ [i]) u : ℂ) with hW
  have hWo : IsOpen W := isOpen_interior.connectedComponentIn
  have huW : (T.comp (w ++ [i]) u : ℂ) ∈ W := mem_connectedComponentIn hxM
  obtain ⟨c, hc, hci⟩ : ∃ c : M, (T.comp (w ++ [i]) c : ℂ) ∈ W ∧
      (T.comp (w ++ [i]) c : ℂ) ∉ {c : ℂ | ∃ i m, 0 < m ∧ (f c)^[m + i] 0 = (f c)^[i] 0} := by
    set O : Set M := {c | (T.comp (w ++ [i]) c : ℂ) ∈ W}
    have hO : IsOpen O := hWo.preimage (continuous_subtype_val.comp hcont)
    by_contra! h'
    refine not_countable_of_isOpen hO ⟨u, huW⟩ ?_
    have hinj : InjOn (fun c => (T.comp (w ++ [i]) c : ℂ)) O :=
      (Subtype.val_injective.comp (T.comp_injective _)).injOn
    refine MapsTo.countable_of_injOn (t := {c : ℂ | ∃ i m, 0 < m ∧ (f c)^[m + i] 0 = (f c)^[i] 0})
      (fun c hc => h' c hc) hinj countable_preperiodic
  have h1 := Re.int_copy P (connectedComponentIn_subset _ _ hc)
    (himg ▸ mem_range_self c) (fun j m hm hp => hci ⟨j, m, hm, by
      rw [Function.iterate_add_apply]; exact hp⟩)
  rw [← connectedComponentIn_eq hc, ← himg] at h1
  exact interior_maximal h1 hWo huW

/-! ## The satellite comparison (3.2) -/

section RecordData

open MLC.SatFam MLC.SatRoot MLC.FinOrb

/-- [Jas26b, Section 22]: the data at a large record with small positive rotation number, for
the given charts `ψ` and multipliers `μ`. -/
def RecordData (T : TuningData) (rot : T.P → ℝ) (θ : ℝ) (ψ : List T.P → ℂ → ℂ)
    (μ : List T.P → T.P → ℂ → ℂ) (Φ : ℂ → ℂ) : Prop :=
  ∃ C C₀ RT r₁ : ℝ, ∃ J₀ p₀ : ℕ, Crossing.Consts C C₀ RT r₁ ∧
    ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) →
    ∀ n, 1 ≤ n → p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) →
    (T.period (l n) : ℝ) ^ θ ≤ T.period (l (n - 1)) →
    0 < rot (l n) → rot (l n) ≤ (T.period (l n) : ℝ) ^ (-θ) →
    ∀ ψ₀, Unif ψ₀ (T.main (T.pre l n)) (T.center (T.pre l n)) → ∃ ϑ₀ ϑ₁ γ : ℝ,
      Crossing.Inputs (T.main (T.pre l n)) (T.main (T.pre l (n - 1)))
        (Subtype.val '' T.copy (T.pre l (n + 1))) (T.root (T.pre l n)) (T.center (T.pre l n))
        (T.root (T.pre l (n + 1))) ‖deriv ψ₀ 0‖ (ψ (T.pre l n)) (μ (T.pre l n) (l n)) Φ
        (rot (l n)) ϑ₀ ϑ₁ γ (T.lvlPeriod l n) (Crossing.qp θ (T.period (l n))) C C₀ RT r₁
        (Crossing.Up (T.period (l n))) J₀

end RecordData

section RecordInputs

open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.SatFam
  MLC.RecordWire
open MLC.Crossing (rayG rayPt coord ExtMap IsGreen Up qp cut)

/-- Adapted from `MLC.RecordWire.recordInputsW`, keeping the charts `ψ` and multipliers `μ`. -/
theorem recordInputs' (hU : _root_.MLC.Cusp.Uniformization) (hU' : CuspUniformization)
    (hGB : GaussBonnet) (hS : Near.Schottky) (hL : LeauFatou) (hSl : Moving.Slodkowski)
    (hB : BasinFact) (hP : ParabolicFact) (hJ : JordanFact) {T : TuningData} [T.Quarter]
    {rot : T.P → ℝ} {Φ : ℂ → ℂ} (hΦ : ExtMap Φ)
    {Y : ℂ → ℂ → ℂ} (hY : Boe Y) (hYΦ : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z)
    (hPA : PortraitAngles Y) {A B : List T.P → ℕ} (Q : Param T rot Φ A B)
    (h113 : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ εF : ℝ, 0 < εF → εF ≤ κ → Prop113b Y κ εF) {θ : ℝ}
    (hθ : 0 < θ) (h215 : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), Prop215W T rot θ Φ A B κ)
    {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    {ψ : List T.P → ℂ → ℂ} (hψ0 : ψ [] = Chart.cardioid)
    (hW : ∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w))
    (hX : ∀ w i, (∀ j ∈ w, T.satellite j) → T.satellite i →
      ∃ X : SatComp κ εF, IsSatComp T rot ψ w i X)
    {μ : List T.P → T.P → ℂ → ℂ} {V : List T.P → T.P → Set ℂ} (hSC : SatCharts T rot κ ψ μ V) :
    RecordData T rot θ ψ μ Φ := by
  have hpi := Real.pi_gt_three
  obtain ⟨C', hC', hD⟩ := exists_delaySat hS hB hP hκ hεF hFκ
  obtain ⟨C₁, hC₁, hAt⟩ := exists_att hS hB hP hκ hεF hFκ
  obtain ⟨C₂, hC₂, h22, -⟩ := Chart.lemma_2_2 koebe hκ
  obtain ⟨ε₁, hε₁, HF⟩ := exists_full hS hSl hB hP hJ hL hU' hU hGB hκ hεF hFκ hY
    (h113 κ hκ εF hεF hFκ) hC'
  set ε := min ε₁ (κ / 2) with hεdef
  have hε : 0 < ε := lt_min hε₁ (by linarith [hκ.1])
  obtain ⟨Cδ, hCδ, 𝓒, hE, HF⟩ := HF ε hε (min_le_left _ _)
  have h0 : 0 < C₁ := by linarith
  obtain ⟨k₁, J₀, Cε, h164⟩ := Visits.lemma_16_4 (Λ := Real.log ε) hCδ hS (ε := π / 2)
    (by linarith) (by linarith)
  obtain ⟨k₂, K₀, hK₀, hcr⟩ := Full.crossing_fields hCδ hS hE hC₂ (Chart.C₀_pos h0)
    (Chart.RT_pos (κ := κ) h0)
  set C := C₂ + |Cε| + K₀ with hC
  have hCε := abs_nonneg Cε
  have K := consts hκ hC₁ (C := C) (by linarith)
  obtain ⟨p₁, hp₁⟩ := Crossing.exists_large K hθ J₀
  obtain ⟨p₂, hp₂⟩ := eventually_atTop.1 (((tendsto_rpow_atTop hθ).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop ((max k₁ k₂ : ℕ) : ℝ))
  obtain ⟨p₃, hp₃⟩ := h215 κ hκ
  refine ⟨C, Chart.C₀ C₁, Chart.RT κ C₁, Chart.r₁ κ C₁, J₀, max p₁ (max p₂ p₃), K,
    fun l hl n hn hp hlt hpow ht0 ht ψ₀ hψ₀ => ?_⟩
  simp only [max_le_iff] at hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpre : ∀ m, T.pre l (m + 1) = T.pre l m ++ [l m] := fun m => by
    simp [TuningData.pre, List.range_succ]
  have hmem : ∀ m, ∀ j ∈ T.pre l m, ∃ k < m, l k = j := fun m j hj => by
    simpa [TuningData.pre] using hj
  have hsat : ∀ m, ∀ j ∈ T.pre l m, T.satellite j := fun m j hj => by
    obtain ⟨k, -, rfl⟩ := hmem m j hj; exact hl k
  have hLg := (hp₁ _ hp.1).2 _ ht0 ht
  have hsib := hp₃ l hl (m + 1) hn hp.2.2 hlt hpow ht0 ht _ (hW _ (hsat _))
  rw [Nat.add_sub_cancel] at hpow ⊢
  -- the component
  obtain ⟨S, e1, e2, e3, e4, e5⟩ := hX (T.pre l m) (l m) (hsat m) (hl m)
  obtain ⟨φ, hφ⟩ := hPA S.core hκ
  have hper : S.k * S.nm = T.wordPeriod (T.pre l m ++ [l m]) := by
    rw [e3, e4, Prim.wordPeriod_snoc, mul_comm]
  have hch : Delay.Chain κ C' (T.period (l (m + 1))) S.ψ (S.k * S.nm) := by
    rw [hper, e2, ← hpre]
    refine chain_word hψ0 hX hD _ (hsat _) fun j hj => ?_
    obtain ⟨k, hk, rfl⟩ := hmem _ j hj
    exact (hlt k hk)
  obtain ⟨X, x1, x2, x3, x4, x5, x6⟩ := HF _ S φ hch (by rw [e4]; exact (hlt m (by omega))) hφ
  rw [hper] at x3
  rw [e2] at x2
  have hk : max k₁ k₂ ≤ X.k := by
    rw [x4, e4]
    have := (hp₂ _ hp.2.1).trans hpow
    exact_mod_cast this
  have hKC : K₀ ≤ C := by rw [hC]; linarith
  have hcr' := hcr C hKC X x1 ((le_max_right _ _).trans hk) Φ
  have hgr : ∀ J : ℕ, J₀ ≤ J → ∀ s : ℂ, ‖J * s‖ ≤ 3 * π / 2 → ∀ g, IsGreen (X.Y.ψ (exp s)) g →
      g ≤ C * (2 : ℝ) ^ (-(J * X.n : ℝ)) := fun J hJ s hs g hg =>
    ((h164 X.Y ((le_max_left _ _).trans hk) J hJ s (by linarith)).2 g hg).trans
      (mul_le_mul_of_nonneg_right (by rw [hC]; linarith [le_abs_self Cε]) (by positivity))
  rw [← Prim.wordPeriod_pre' l (m + 1)] at hsib ⊢
  rw [hpre (m + 1)]
  rw [hpre m] at hsib hψ₀ ⊢
  exact ⟨_, _, _, inputs_of Q hΦ hκ hC₁ (by rw [hC]; linarith) hε (min_le_right _ _) hψ0 hW hSC hX
    hAt (fun ψ h => ⟨(h22 ψ h).1, fun μ hμ => ⟨((h22 ψ h).2.1 μ hμ).1, ((h22 ψ h).2.1 μ hμ).2.1⟩⟩)
    (hsat m) (hl m) (hl (m + 1)) hLg hψ₀ hYΦ X x2 x3 x5 (by rw [x6, e2]) hgr hcr' hsib⟩

end RecordInputs

section Satellite

open MLC.SatFam MLC.SatRoot MLC.FinOrb

/-- the chart of a component carries an orbit with multiplier `u` at the parameter `ψ u` -/
lemma exists_periodic {κ : ℝ} {ψ : ℂ → ℂ} {n : ℕ} (h : FinOrb.Comp κ ψ n) (hκ : 0 < κ) {u : ℂ}
    (hu : ‖u‖ < 1 + κ) :
    ∃ z, (TwoPoint.quad (ψ u))^[n] z = z ∧ deriv ((TwoPoint.quad (ψ u))^[n]) z = u := by
  rcases eq_or_ne u 1 with rfl | h1
  · obtain ⟨l, r, z, m, hn, hm, -, hc⟩ := h.root hκ
    have hz : (f (ψ 1))^[l] z = z := by
      have := Function.isPeriodicPt_minimalPeriod (f (ψ 1)) z
      rwa [hc.per] at this
    have hd : DifferentiableAt ℂ (f (ψ 1))^[l] z :=
      (TwoPoint.differentiable_quad_iterate l z)
    refine ⟨z, ?_, ?_⟩
    · show (f (ψ 1))^[n] z = z
      rw [hn, Function.iterate_mul, Function.iterate_fixed hz]
    · show deriv (f (ψ 1))^[n] z = 1
      have h2 := hd.hasDerivAt.iterate z hz r
      rw [hc.mult, hm] at h2
      rw [hn, Function.iterate_mul]
      exact h2.deriv
  · obtain ⟨w, -, hw⟩ := h.continues hκ hu h1
    have hc := hw.self_of_nhds
    refine ⟨w u, ?_, hc.mult⟩
    have := Function.isPeriodicPt_minimalPeriod (f (ψ u)) (w u)
    rwa [hc.per] at this

/-- **The satellite comparison (3.2).** At every sufficiently large record the chart of the parent
component, extended beyond the disc, reaches the whole child copy from an `ε`-neighbourhood of a
point of the circle. -/
theorem satellite_charts_of {T : TuningData} [T.Quarter] {κ θ : ℝ} {rot : T.P → ℝ}
    {ψ : List T.P → ℂ → ℂ} {μ : List T.P → T.P → ℂ → ℂ} {U : List T.P → T.P → Set ℂ}
    {Φ : ℂ → ℂ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hθ : 0 < θ) (hF : TuningFacts T)
    (hM : IsPreconnected M) (hW : ∀ w, (∀ i ∈ w, T.satellite i) → WordChart T κ w (ψ w))
    (hSC : SatCharts T rot κ ψ μ U) (hE : ExponentBoundW T rot θ μ)
    (hR : Crossing.RotFacts T rot) (hΦ : Crossing.ExtMap Φ) (hD : RecordData T rot θ ψ μ Φ) :
    ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → ∀ ε > (0 : ℝ), ∃ p₀ : ℕ, ∀ n, 1 ≤ n →
      p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) →
      ∃ (Ψ : ℂ → ℂ) (ξ : ℂ), ‖ξ‖ = 1 ∧ DifferentiableOn ℂ Ψ (ball 0 (1 + κ)) ∧
        (∀ u ∈ ball (0 : ℂ) (1 + κ), ∃ z,
          (TwoPoint.quad (Ψ u))^[T.wordPeriod (T.pre l n)] z = z ∧
          deriv ((TwoPoint.quad (Ψ u))^[T.wordPeriod (T.pre l n)]) z = u) ∧
        ∀ c ∈ T.copy (T.pre l (n + 1)), ∃ u, ‖u - ξ‖ ≤ ε ∧ Ψ u = (c : ℂ) := by
  intro l hl ε hε
  obtain ⟨A, pA, hA, hbound⟩ := hE
  obtain ⟨C, C₀, RT, r₁, J₀, pD, K, hdata⟩ := hD
  obtain ⟨pL, hlarge⟩ := Crossing.exists_large K hθ J₀
  -- the two asymptotic conditions on the denominator
  have hp1 : ∀ᶠ p : ℕ in atTop, Real.exp (A * (p : ℝ) ^ (1 / 10 : ℝ) / p) - 1 ≤
      min (min ε (κ / 2)) ((p : ℝ) ^ (-(1 / 4) : ℝ) / 4) := by
    have h1 : Tendsto (fun p : ℕ => 2 * (A * (p : ℝ) ^ (-(9 / 10) : ℝ))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * A)
      simpa [mul_assoc, Function.comp_def] using this
    have h2 : Tendsto (fun p : ℕ => 8 * A * (p : ℝ) ^ (-(13 / 20) : ℝ)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 20)).comp
        tendsto_natCast_atTop_atTop).const_mul (8 * A)
      simpa [Function.comp_def] using this
    have hε' : 0 < min (min ε (κ / 2)) 1 := lt_min (lt_min hε (by linarith [hκ.1])) one_pos
    filter_upwards [h1.eventually (gt_mem_nhds hε'), h2.eventually (gt_mem_nhds one_pos),
      eventually_gt_atTop 0] with p e1 e2 e3
    have hp : (0 : ℝ) < p := by exact_mod_cast e3
    have hx : A * (p : ℝ) ^ (1 / 10 : ℝ) / p = A * (p : ℝ) ^ (-(9 / 10) : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hp.ne']
      norm_num
    rw [hx]
    set x := A * (p : ℝ) ^ (-(9 / 10) : ℝ) with hxdef
    have hx0 : 0 ≤ x := mul_nonneg hA (Real.rpow_nonneg hp.le _)
    have hx1 : x ≤ 1 := by linarith [e1.trans_le (min_le_right _ _)]
    have hexp : Real.exp x - 1 ≤ 2 * x := by
      have := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg hx0])
      rw [abs_of_nonneg hx0] at this
      exact (le_abs_self _).trans this
    refine le_min (hexp.trans (e1.le.trans (min_le_left _ _))) (hexp.trans ?_)
    have h3 : x = A * (p : ℝ) ^ (-(13 / 20) : ℝ) * (p : ℝ) ^ (-(1 / 4) : ℝ) := by
      rw [hxdef, mul_assoc, ← Real.rpow_add hp]; norm_num
    have h4 : 0 ≤ (p : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hp.le _
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_right e2.le h4]
  have hp2 : ∀ᶠ p : ℕ in atTop, 20 * π / (Crossing.qp θ p : ℝ) ≤ ε := by
    have h1 : Tendsto (fun p : ℕ => (Crossing.qp θ p : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_nat_floor_atTop.comp
        ((tendsto_rpow_atTop (half_pos hθ)).comp tendsto_natCast_atTop_atTop)
    exact (tendsto_const_nhds.div_atTop h1).eventually (ge_mem_nhds hε)
  obtain ⟨pE, hpE⟩ := eventually_atTop.1 (hp1.and hp2)
  refine ⟨max pA (max pD (max pL pE)), fun n hn hp hr => ?_⟩
  simp only [max_le_iff] at hp
  obtain ⟨hpA, hpD, hpL, hpE'⟩ := hp
  obtain ⟨hsmall, hq⟩ := hpE _ hpE'
  have hsat : ∀ (l : ℕ → T.P), (∀ n, T.satellite (l n)) → ∀ n, ∀ j ∈ T.pre l n, T.satellite j := by
    intro l hl n j hj
    obtain ⟨k, -, rfl⟩ : ∃ k < n, l k = j := by simpa [TuningData.pre] using hj
    exact hl k
  have hpre : ∀ (l : ℕ → T.P) n, T.pre l (n + 1) = T.pre l n ++ [l n] := fun l n => by
    simp [TuningData.pre, List.range_succ]
  have hchart : ∀ w, (∀ i ∈ w, T.satellite i) → DifferentiableOn ℂ (ψ w) (ball 0 (1 + κ)) :=
    fun w hw => (hW w hw).comp.chart.diff
  have hnorm : ∀ t, ‖Chart.e t‖ = 1 := fun t => by
    rw [Chart.e, Complex.norm_exp]; simp [mul_re, mul_im]
  by_cases hcase : (T.period (l (n - 1)) : ℝ) < (T.period (l n) : ℝ) ^ θ ∨
      (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|
  · -- the first estimate and the identity theorem
    set w := T.pre l n with hw
    set ξ := Chart.e (rot (l n)) with hξ
    set m := μ w (l n) with hm
    set N := Subtype.val '' T.copy (T.pre l (n + 1)) with hN
    have hsw := hsat l hl n
    have hS := hSC.sat w (l n) hsw (hl n)
    rw [← hpre l n, ← hN] at hS
    have hroot : T.root (T.pre l (n + 1)) = ψ w ξ := by
      rw [hpre l n]; exact hSC.root w (l n) hsw (hl n)
    have hrootN : ψ w ξ ∈ N := by
      have := hS.root_mem
      rwa [← hξ] at this
    set u : ℂ → ℝ := fun c => ‖m c - ξ‖ with hu
    set ρ := (T.period (l n) : ℝ) ^ (-(1 / 4) : ℝ) / 2 with hρ
    have hp0 : (0 : ℝ) < T.period (l n) := by
      have := T.two_le_period (l n); exact_mod_cast (by omega : 0 < T.period (l n))
    have hρ0 : 0 < ρ := div_pos (Real.rpow_pos_of_pos hp0 _) two_pos
    have huc : ContinuousOn u N := ((hS.diff.continuousOn.mono hS.sub).sub continuousOn_const).norm
    have hμr : m (ψ w ξ) = ξ := hS.μ_root
    have hua : u (ψ w ξ) = 0 := by simp only [u, hμr, sub_self, norm_zero]
    have hQ : ∀ c ∈ connectedComponentIn {c ∈ N | u c ≤ ρ} (ψ w ξ), u c ≤
        Real.exp (A * (T.period (l n) : ℝ) ^ (1 / 10 : ℝ) / T.period (l n)) - 1 := by
      intro c hc
      rcases eq_or_ne c (ψ w ξ) with rfl | hne
      · rw [hua, sub_nonneg]
        exact Real.one_le_exp (div_nonneg (mul_nonneg hA (Real.rpow_nonneg hp0.le _)) hp0.le)
      · have := hbound l hl n hn hpA hr hcase c
        rw [← hw, ← hm, ← hξ, ← hN, hroot, ← hρ] at this
        exact this hc hne
    have hquarter : Real.exp (A * (T.period (l n) : ℝ) ^ (1 / 10 : ℝ) / T.period (l n)) - 1 < ρ := by
      refine (hsmall.trans (min_le_right _ _)).trans_lt ?_
      rw [hρ]
      have := Real.rpow_pos_of_pos hp0 (-(1 / 4) : ℝ)
      linarith
    obtain ⟨hlt, hQeq⟩ := Record.lt_of_component hS.compact hS.conn huc hrootN
      (ρ := ρ) (by rw [hua]; exact hρ0.le) fun c hc => ((hQ c hc).trans_lt hquarter).ne
    have hsmallN : ∀ c ∈ N, u c ≤ min ε (κ / 2) := fun c hc =>
      (hQ c (by rw [hQeq]; exact hc)).trans (hsmall.trans (min_le_left _ _))
    -- `ψ (m c) = c` on the copy
    have hNU : N ⊆ U w (l n) := hS.sub
    set W := connectedComponentIn (U w (l n) ∩ m ⁻¹' ball ξ κ) (ψ w ξ) with hWdef
    have hopen : IsOpen (U w (l n) ∩ m ⁻¹' ball ξ κ) :=
      hS.diff.continuousOn.isOpen_inter_preimage hS.U_open isOpen_ball
    have hWo : IsOpen W := hopen.connectedComponentIn
    have hNW : N ⊆ W := hS.conn.subset_connectedComponentIn hrootN fun c hc => ⟨hNU hc, by
      rw [mem_preimage, mem_ball_iff_norm]
      exact (hsmallN c hc).trans_lt ((min_le_right _ _).trans_lt (by linarith [hκ.1]))⟩
    have hbig : ball ξ κ ⊆ ball 0 (1 + κ) := fun z hz => by
      rw [mem_ball_iff_norm] at hz
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' z ξ
      rw [hnorm] at this
      linarith
    have hmaps : MapsTo m W (ball 0 (1 + κ)) := fun c hc =>
      hbig (connectedComponentIn_subset _ _ hc).2
    have hWU : W ⊆ U w (l n) := fun c hc => (connectedComponentIn_subset _ _ hc).1
    have hg : DifferentiableOn ℂ (fun c => ψ w (m c)) W :=
      (hchart w hsw).comp (hS.diff.mono hWU) hmaps
    have hrootW : ψ w ξ ∈ W := hNW hrootN
    -- the parent component near the attachment
    have hinv : ∀ᶠ c in 𝓝 (ψ w ξ), c ∈ ψ w '' ball 0 1 → ψ w (m c) = c := hS.inv
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ ∈ W ∧ ∀ᶠ c in 𝓝 c₀, ψ w (m c) = c := by
      have hHo : IsOpen (ψ w '' ball 0 1) :=
        IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball
          ((hchart w hsw).continuousOn.mono (ball_subset_ball (by linarith [hκ.1])))
          (hW w hsw).inj rfl
      have hcl : ψ w ξ ∈ closure (ψ w '' ball 0 1) := by
        have h1 : ξ ∈ closure (ball (0 : ℂ) 1) := by
          rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hnorm]
        have h2 : ContinuousAt (ψ w) ξ := ((hchart w hsw).differentiableAt
          (isOpen_ball.mem_nhds (hbig (mem_ball_self hκ.1)))).continuousAt
        exact h2.continuousWithinAt.mem_closure_image h1
      obtain ⟨V, hV, hVo, hVm⟩ := _root_.eventually_nhds_iff.1 hinv
      obtain ⟨c₀, ⟨h1, h2⟩, h3⟩ := mem_closure_iff.1 hcl (V ∩ W) (hVo.inter hWo) ⟨hVm, hrootW⟩
      refine ⟨c₀, h2, ?_⟩
      filter_upwards [hVo.mem_nhds h1, hHo.mem_nhds h3] with c e1 e2
      exact hV c e1 e2
    have hid : EqOn (fun c => ψ w (m c)) id W :=
      (hg.analyticOnNhd hWo).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
        isPreconnected_connectedComponentIn hc₀.1 hc₀.2
    refine ⟨ψ w, ξ, hnorm _, hchart w hsw, fun u hu => ?_, fun c hc => ?_⟩
    · exact exists_periodic (hW w hsw).comp hκ.1 (mem_ball_zero_iff.1 hu)
    · have hcN : (c : ℂ) ∈ N := mem_image_of_mem _ hc
      exact ⟨m c, (hsmallN _ hcN).trans (min_le_left _ _), hid (hNW hcN)⟩
  · -- the second estimate
    push Not at hcase
    obtain ⟨hk, ht⟩ := hcase
    have hpos : ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → pD ≤ T.period (l n) → pL ≤ T.period (l n) →
        (∀ k < n, T.period (l k) ≤ T.period (l n)) →
        (T.period (l n) : ℝ) ^ θ ≤ T.period (l (n - 1)) → 0 < rot (l n) →
        rot (l n) ≤ (T.period (l n) : ℝ) ^ (-θ) →
        20 * π / (Crossing.qp θ (T.period (l n)) : ℝ) ≤ ε →
        ∀ c ∈ T.copy (T.pre l (n + 1)), ∃ u, ‖u - 1‖ ≤ ε ∧ ψ (T.pre l n) u = (c : ℂ) := by
      intro l hl hpD hpL hr hk ht0 ht hq c hc
      obtain ⟨ψ₀, hψ₀⟩ := hF.unif (T.pre l n)
      obtain ⟨ϑ₀, ϑ₁, γ, S⟩ := hdata l hl n hn hpD hr hk ht0 ht ψ₀ hψ₀
      have L := (hlarge _ hpL).2 _ ht0 ht
      have hH : IsPreconnected (T.main (T.pre l n)) := by
        rw [← hψ₀.image]
        exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ hψ₀.diff.continuousOn
      have Bs := Crossing.basic T hM l n
      have h1 := (S.prop_22_1 K Bs L hΦ hH (norm_nonneg _)).1
      set N := Subtype.val '' T.copy (T.pre l (n + 1)) with hN
      have hroot := h1 _ Bs.c_mem
      rw [S.mult_root] at hroot
      have h2 := S.mult_chart _ hroot.1 L.r_le
      have hsub : N ⊆ {c ∈ N | ‖μ (T.pre l n) (l n) c - 1‖ ≤
          20 * π / (Crossing.qp θ (T.period (l n)) : ℝ)} := fun c hc => ⟨hc, (h1 c hc).1.le⟩
      have hcN : (c : ℂ) ∈ N := mem_image_of_mem _ hc
      have h3 := h2 c (Bs.N_conn.subset_connectedComponentIn Bs.c_mem hsub hcN)
      exact ⟨_, ((h1 c hcN).1.le).trans hq, h3.symm⟩
    rcases lt_or_gt_of_ne (hR.rot_ne _ (hl n)) with hneg | hpos'
    · obtain ⟨σ, hσ⟩ := hR.conj
      have hσ' := fun i x => (hσ i).2.2.2 x
      have hhalf : |rot (l n)| < 1 / 2 := ht.trans_lt (hlarge _ hpL).1
      have hrot : rot (σ (l n)) = -rot (l n) := (hσ (l n)).2.2.1 (hl n) hhalf
      have hper : ∀ i, T.period (σ i) = T.period i := fun i => (hσ i).1
      have hpm : ∀ m, T.pre (σ ∘ l) m = (T.pre l m).map σ := fun m => by simp [TuningData.pre]
      have hsat' : ∀ n, T.satellite ((σ ∘ l) n) := fun n => (hσ _).2.1 (hl n)
      rw [abs_of_neg hneg] at ht
      have h1 := hpos (σ ∘ l) hsat' (by simpa [hper] using hpD) (by simpa [hper] using hpL)
        (by simpa [hper] using hr) (by simpa [hper] using hk)
        (by simp only [Function.comp_apply, hrot]; linarith)
        (by simp only [Function.comp_apply, hrot, hper]; exact ht)
        (by simpa [hper] using hq)
      set Ψ' := ψ (T.pre (σ ∘ l) n) with hΨ'
      have hsw' := hsat (σ ∘ l) hsat' n
      have hwp : T.wordPeriod (T.pre (σ ∘ l) n) = T.wordPeriod (T.pre l n) := by
        rw [hpm]
        induction T.pre l n with
        | nil => rfl
        | cons i w ih =>
          simp only [List.map_cons, TuningData.wordPeriod, List.map_cons, List.prod_cons, hper] at ih ⊢
          rw [ih]
      set Ψ : ℂ → ℂ := fun z => starRingEnd ℂ (Ψ' (starRingEnd ℂ z)) with hΨ
      have hΨd : DifferentiableOn ℂ Ψ (ball 0 (1 + κ)) := fun z hz => by
        have hz' : starRingEnd ℂ z ∈ ball (0 : ℂ) (1 + κ) := by
          rwa [mem_ball_zero_iff, Complex.norm_conj, ← mem_ball_zero_iff]
        have h := ((hchart _ hsw').differentiableAt (isOpen_ball.mem_nhds hz')).conj_conj
        rw [Complex.conj_conj] at h
        exact h.differentiableWithinAt
      refine ⟨Ψ, 1, norm_one, hΨd, fun u hu => ?_, fun c hc => ?_⟩
      · have hu' : ‖starRingEnd ℂ u‖ < 1 + κ := by
          rw [Complex.norm_conj]; exact mem_ball_zero_iff.1 hu
        obtain ⟨z, hz, hd⟩ := exists_periodic (hW _ hsw').comp hκ.1 hu'
        rw [hwp] at hz hd
        have hsemi : ∀ c y : ℂ, ∀ k, (TwoPoint.quad (starRingEnd ℂ c))^[k] (starRingEnd ℂ y) =
            starRingEnd ℂ ((TwoPoint.quad c)^[k] y) := fun c y k => by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
            simp [TwoPoint.quad]
        refine ⟨starRingEnd ℂ z, ?_, ?_⟩
        · show (TwoPoint.quad (starRingEnd ℂ (Ψ' (starRingEnd ℂ u))))^[_] (starRingEnd ℂ z) = _
          rw [hsemi, hz]
        · show deriv (TwoPoint.quad (starRingEnd ℂ (Ψ' (starRingEnd ℂ u))))^[_] (starRingEnd ℂ z) = u
          have h2 : (TwoPoint.quad (starRingEnd ℂ (Ψ' (starRingEnd ℂ u))))^[T.wordPeriod (T.pre l n)] =
              fun y => starRingEnd ℂ ((TwoPoint.quad (Ψ' (starRingEnd ℂ u)))^[T.wordPeriod (T.pre l n)]
                (starRingEnd ℂ y)) := funext fun y => by
            rw [← hsemi, Complex.conj_conj]
          have h3 := ((TwoPoint.differentiable_quad_iterate (b := Ψ' (starRingEnd ℂ u))
            (T.wordPeriod (T.pre l n)) z).hasDerivAt)
          rw [← Complex.conj_conj z] at h3
          have h4 := h3.conj_conj
          rw [Complex.conj_conj] at h4
          rw [h2, Complex.conj_conj] at *
          exact h4.deriv.trans (by rw [hd, Complex.conj_conj])
      · obtain ⟨u, hu, hcu⟩ := h1 (Crossing.conjM c) (by
          rw [hpm]; exact Crossing.conj_mem_copy hσ' hc)
        refine ⟨starRingEnd ℂ u, ?_, ?_⟩
        · rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]; exact hu
        · simp only [Ψ, Complex.conj_conj, hcu]
          exact Complex.conj_conj _
    · refine ⟨ψ (T.pre l n), 1, norm_one, hchart _ (hsat l hl n), fun u hu => ?_, fun c hc => ?_⟩
      · exact exists_periodic (hW _ (hsat l hl n)).comp hκ.1 (mem_ball_zero_iff.1 hu)
      · exact hpos l hl hpD hpL hr hk hpos' ((le_abs_self _).trans ht) hq c hc

end Satellite

/-! ## The two comparisons of Section 3.1 -/

section Data

open MLC.Fib MLC.StarRot MLC.Wr
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Lit
open MLC.Tun (Po Co Tuned)
open MLC.LitRen (SameOrb)
open MLC.Tn (Sys TT RR KK)
open MLC.Ly (Lyu417B TransverseB ChartsAtB NearB)

/-- the normalized critical value of [JasP] is `B_p` of Section 3.2 -/
lemma eval_Bpoly {p : ℕ} (hp : 1 ≤ p) (c : ℂ) : (Bpoly p).eval c = MlcTwoPoint.Bp p c := by
  have h : ∀ n, (Zpoly n).eval c = MlcTwoPoint.orb c n := fun n => eval_Zpoly n c
  simp only [Bpoly, eval_mul, eval_C, eval_prod, h, MlcTwoPoint.Bp]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_succ_top hp, mul_assoc]

/-- **The two comparisons of Section 3.1** for the tunings of Douady and Hubbard.

* Primitive levels ([JasP, Section 8, Corollary 9.2]): domains `Ω w i` of `{‖B_p‖ ≤ L}` with
  Riemann maps at the points of the copy, such that near each point of `∂M` all tunings move points
  a bounded hyperbolic distance in `Ω w i`.
* Satellite records ((3.2), from [JasS]): the chart of the parent component, extended to the disc of
  radius `1 + κ`, reaches the whole child copy from an `ε`-neighbourhood of a point of the circle.

Adapted from `MLC.Bd.sizes₁` and `MLC.Bd.primitive_sizes₁`.

The last three conclusions are the classical facts on the nest that the proof of Theorem 4.1 uses:
the renormalization facts, the periods of the levels, and the separation of a parameter that is
alone in its nest (Lemma 2.4). -/
theorem data :
    (∃ (Ω : List T.P → T.P → Set ℂ) (L : ℝ),
      (∀ w i, ¬ T.satellite i → ∀ y : M, ∃ ω, Unif ω (Ω w i) (T.comp (w ++ [i]) y : M)) ∧
      (∀ w i, ¬ T.satellite i → ∀ c ∈ Ω w i, ‖MlcTwoPoint.Bp (T.wordPeriod (w ++ [i])) c‖ ≤ L) ∧
      NearB T Ω) ∧
    (∃ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → ∀ ε > (0 : ℝ),
      ∃ p₀ : ℕ, ∀ n, 1 ≤ n → p₀ ≤ T.period (l n) → (∀ k < n, T.period (l k) ≤ T.period (l n)) →
      ∃ (Ψ : ℂ → ℂ) (ξ : ℂ), ‖ξ‖ = 1 ∧ DifferentiableOn ℂ Ψ (ball 0 (1 + κ)) ∧
        (∀ u ∈ ball (0 : ℂ) (1 + κ), ∃ z,
          (TwoPoint.quad (Ψ u))^[T.wordPeriod (T.pre l n)] z = z ∧
          deriv ((TwoPoint.quad (Ψ u))^[T.wordPeriod (T.pre l n)]) z = u) ∧
        ∀ c ∈ T.copy (T.pre l (n + 1)), ∃ u, ‖u - ξ‖ ≤ ε ∧ Ψ u = (c : ℂ)) ∧
    LitRen T ∧ (∀ c l, T.Itin c l → ∀ n, 1 ≤ n → T.lvlPeriod l n ∈ renPeriods c) ∧
    (∀ c l, T.Itin c l → (∀ c', T.Itin c' l → c' = c) → LCAt c) := by
  have G := Tn.good_of Tn.dht TnI.tuneRay
  have hAll := (Tn.sys Tn.dht).allCenters Tn.dht
  have A'' := copyLit Tn.dht
  have h417 := Ly.lyu417B_graphs (Lg.graphs Ly.matingF Ly.uniqLine)
  have hTr : CopyFacts T → TransverseB T := fun F =>
    Ly.transverseB (Lg.graphs Ly.matingF Ly.uniqLine) F.renorm F.fin F.period
  have hCop := G.copies
  have hJ := G.nil
  have S := G.sat
  have D := G.ang
  have hhalf := G.half
  have hD := G.disks
  have hDou := TnI.douadyFact
  -- from here on, as in `MLC.Bd.sizes₁`
  have E : BaseFacts := Fbr.base
  have hPU := E.unif
  have hRM := E.riemann
  have hSch := E.schottky
  have Gm : SurfaceMin := ((((((SurfaceI.mk Sf.arcBound_all).full.full).full E.schoenflies).full E.schoenflies).full).full).full
  have M71 := McL.mcM71
  have C := McL.mcM94P McL.almost
  have hRQ := RingD.ringQc_of_unif hPU
  have hBR := BersR.motionQc hSch
  have hMo := Slod.motionExt hSch hBR
  have hPJ := ParaJ.paraJordan schoenflies E.flower Btt.boe
  have hRL := RayL.raysLand E.flower
  have hO1 := RootMap.oneCycle E.flower
  have hC := juliaRays hRM
  have hQ := QcCompo.qSmall hRQ hPU (extRiemann hRM)
  have hH := Gauss.hempel hPU
  have hQD := Mori.qcDisk hPU hRM hRQ
  have hQcC := QcCompo.qcComp hRQ hPU (extRiemann hRM) E.schoenflies
  -- rays, portraits, `LitRen`
  have hRays := Btt.rays
  have hBoe := Btt.boe
  have hRY := Btt.hRY
  have hΦ := Btt.extMap
  have hN := MilS.mil00bL Qch.charts MilS.mil00bS
  have N' : ParamFacts.Mil00bOrbit Btt.Phi Btt.Rb := MilS.itf.mil_orbit
  have N := hN.full E hΦ N'
  have P₁ := RootP.mil00bU.full RayL.janiszewski hRays hBoe hRY hRL hΦ Btt.dh
  have P₂ := P₁.full hRM RayL.janiszewski hRays hBoe hRY hRL
  have P₃ := P₂.full E.flower RayL.janiszewski hRays hBoe hRY hRL
  have P₄ := (P₃.full RayL.janiszewski hRays hBoe hRY hRL).full E.flower hRays hBoe hRY hRL
  have W := words₁ hPU E.flower E.charts hN.boundary hRays A'' Gehr.hybHol S hAll
  have hU := Str.strUnique
  have L : LitRen T := litRen_of RectF.uniformization E.schoenflies E.flower hRays hBoe hRY hRL hN P₄ C Str.strExists
    (LitRen.portCopies_of' ⟨hRM, hRays, hBoe, hRY, hRL, hN, P₄, C⟩ W hΦ (fun _ hq => ParamFacts.first N hq) hCop)
  have hLev := level₁ A'' S
  have A₀ := A''
  have H := Gehr.hybHol
  -- `mlc₂₇`, `mlc₂₆`
  obtain ⟨hq, hT, F, hrot, P⟩ := base₁ A'' (renormAnyP L hU M71 A''.tuning) S hO1 H E.charts E.riemann hRays hBoe hRY hRL
  have : T.Quarter := ⟨hq⟩
  have hd := NoSize.card_disj A₀.small A₀.card S
  have hr : Crossing.RotFacts T (RR T) := ⟨hrot, conjFact L hLev hU M71 A₀.tuning S A₀.small F N.limb hhalf hq
    (fun i hi => NoSize.not_attached A₀.card hq hd [] hi) (fun i hi => NoSize.attached A₀.card hd [] hi)⟩
  have hPar := PlaneRest.parabolicFact E.flower
  have hF : PortraitFacts := portraitFacts hPar E.sat.unif' E.sat.gaussBonnet N N' hRays hBoe hRY
  have hA : RecordWire.PortraitAngles Btt.Yb := portraitAngles hPar E.sat.unif' E.sat.gaussBonnet N N' hRays hRY
  have B₀ : RayRest Btt.Yb Btt.Phi := ⟨Slod.moving hSch, hBoe, Btt.dh, hA⟩
  have h31 : Height.Theorem31 := theorem31_min E Gm B₀ hC
  have h3 := period_three hT S D F
  have hRC : HC.RenormCopy T := renormCopy P.small P.touch P.renorm
  have hCe : CenterFacts T Btt.Rb := BasinDisj.centerFacts E.schoenflies (KahnTree.basinJordan E.schoenflies E.riemann E.hyp) (MFacts.modelFacts' E.plane B₀ (hC.vertex E)) F P.small P.tuning P.star
  -- `mlc₂₁`, …, `mlc₁₅`
  have hPl := E.plane
  have B' := E.sat
  have hY := ParamFacts.ext_of_boe hBoe
  have hco := CoverFacts.centerCoord hPl.riemann hPl.cara hPl.hyp
  have hB := CoverFacts.basinFact hPl.riemann
  have B := hPl.textbook
  have hRT := B₀.full hPl
  have hCF : ArmWire.CenterFacts := ((hC.vertex E).full hPl).full B' hB hPar hRT.jordan hco.basins (ParamFacts.motion_of_boe hBoe)
  have hcc := ParamFacts.hasCharts hY hMo hQD (ChartsBase.hasCharts₀ hPl.riemann hPl.cara hPl.hyp)
  obtain ⟨r₁, hr₁, hRE⟩ := exists_rootExt B.riemann B'
  have hRF : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ C₁ : ℝ, 1 ≤ C₁ → Centers.RootFacts κ C₁ := fun _ hκ _ _ => RootMap.rootFacts E.flower hPJ hO1 hRL hκ.1
  have h107 := fun κ (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) => ArmTen.prop_107' hCF hY hQ hMo hQD hH hcc hco hRL B'.leauFatou B'.charts hF hr₁ hRE hκ (hRF κ hκ)
  have hSL := ParamFacts.satLink B' H hRays S F
  have hWC := ParamFacts.wakeCycle N N' hΦ B' H hRays hRY S F
  have hl := ContainB.transported_hl hCF B'.leauFatou B'.charts hF hr₁ hRE hRQ E.schoenflies (extRiemann B.riemann) h107
    (fun _ hκ _ h1 h2 => Transport.motion123 hCF (transport_slodkowski hRT.slodkowski) hMo hQcC (PlaneRest.movingUniformization hPU) (MotionFacts.motionQI hMo hRQ hPl.unif hPl.riemann)
      (MotionFacts.motionModulus hMo hRQ) Displace.displacement hBoe hκ h1 h2) hSL P.small hD
  -- `mlc₁₄`, …, `mlc₈`
  obtain ⟨a, b, Wd⟩ := ParamFacts.exists_words N B' H hRays S F
  have hPa := ParamFacts.param N hΦ H hRays S D F Wd
  have hE := extRiemann B.riemann
  -- `mlc₇`, …, `mlc₄`
  obtain ⟨κ, hκ, εF, hε, hεκ, HX⟩ := SatFam.exists_satComps B'.unif B'.unif' B'.gaussBonnet B'.schottky B'.leauFatou B'.charts hF hr₁ hRE
  obtain ⟨ψ, hψ0, hW, hR⟩ := HX hSL
  obtain ⟨μ, U, hμ⟩ := exists_copyMult hPa.copyWake hκ hW (fun w i hw hi => (hR w i hw hi).1) (fun w i hw hi => (hR w i hw hi).2)
  have J : SmallReturns T (RR T) (KK T) μ := smallReturns B'.unif' E.schoenflies hCF.index hE Btt.conn_M.isPreconnected P.small hD (fun c hc => ArmWire.boe_boettcher hBoe (FinOrb.Gr_eq_zero hc)) hWC hSL hμ
  have J' : SmallJulias T (RR T) μ (ell T (KK T)) := ⟨J.self, J.parent, ell_nil hE P.small hJ⟩
  obtain ⟨Cs, hCs, hL⟩ : ∃ Cs, 1 ≤ Cs ∧ LoopLengths T ψ (ell T (KK T)) Cs := by
    obtain ⟨C₂₁, c₈, εF, C, C₁₁, h1, h2, h3, h4, h5⟩ := hl κ hκ
    exact loopLengths h1 h2 h3 h4 (h5 ψ hW)
  have Sc := hμ.satCharts F hW (fun w i hw hi => (hR w i hw hi).1) Btt.conn_M.isPreconnected
  have hJu := juliaInputsW hκ hε hεκ B'.schottky hB hPar hSL hhalf Sc (fun w i hw hi => (hR w i hw hi).2) J' hL
  have hM := Btt.conn_M.isPreconnected
  have hFib : ∀ c l, T.Itin c l → (∀ c', T.Itin c' l → c' = c) → LCAt c := fun c l hl hu =>
    Fib.lcAt_of_rfiber hΦ Btt.conn_M c.2 (Fbr.itin_fiber (cx₁ hAll A'' S hCop) c l hl hu)
  refine ⟨?_, ⟨κ, hκ, satellite_charts_of hκ (theta_pos hCs) hT hM hW Sc (exponentBoundW hCs hJu) hr hΦ
    (recordInputs' B'.unif B'.unif' B'.gaussBonnet B'.schottky B'.leauFatou hRT.slodkowski hB hPar
      hRT.jordan hΦ hBoe hRT.dh hRT.portrait hPa
      (fun κ hκ _ h1 h2 => ArmWire.prop113b hCF hBoe hκ h1 h2 (h107 κ hκ)) (theta_pos hCs)
      (fun κ hκ => Sib21.prop215_actualW hCF hRT hΦ B'.leauFatou B'.charts hF hr₁ hRE hPl.riemann
        hDou N N' hRays hRY H S F hSL E.flower (TwoRiemann.riemann hPl.riemann) hRF hY h107 Wd hPa
        (theta_pos hCs) (theta_lt hCs) hκ)
      hκ hε hεκ hψ0 hW (fun w i hw hi => (hR w i hw hi).2) Sc)⟩, L, level_mem hq hLev, hFib⟩
  -- the primitive comparison, as in `MLC.Bd.primitive_sizes₁`
  obtain ⟨b₁, hb₁, D₁, hD₁, h⟩ := Height.apriori_of_amplification h31
  obtain ⟨b₂, hb₂, D₂, hD₂, θ, hθ, h8⟩ := new8 h31 B.qc B.covers B.riemann B.disk B.collapse B.jordan B.arc M71
  set L₂ := 2 * (D₂ ^ 2 / b₂ ^ 2) + 1 with hL₂
  have h0 : 0 < L₂ := by positivity
  set D' := max D₁ (b₁ * √L₂) with hD'
  have hL₂' : L₂ ≤ D' ^ 2 / b₁ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc L₂ * b₁ ^ 2 = (b₁ * √L₂) ^ 2 := by rw [mul_pow, Real.sq_sqrt h0.le]; ring
      _ ≤ D' ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
  have k3 := primitiveCopies B.disk B.collapse B.jordan B.arc B.conf M71 hM F P.small P.tuning hRays hCe
  have A8 : Lit8B T := ⟨h417, A''.lyu413, McM.mcm511, hRC, hTr ⟨hRC, hT, F, h3, fin_of F⟩, h3⟩
  have k4 : ChartsAtB T (Omega T (D' ^ 2 / b₁ ^ 2 + 1)) :=
    chartsAtB hb₂ hD₂ hθ (by linarith) A8 (h8 hM F P.small P.tuning hRays hCe)
  have hAP : APriori T b₁ D' := fun w i hi y => by
    obtain ⟨d, hd', h3', h4⟩ := h T k3 w i hi y
    have h5 : D₁ * d ≤ D' * d := mul_le_mul_of_nonneg_right (le_max_left _ _) hd'.le
    exact ⟨d, hd', fun z hz => (h3' z hz).trans h5, h4.trans h5⟩
  have hSB := sizeBase hM F (lemniscateRiemann B.riemann)
    (returnBound hb₁ (hD₁.le.trans (le_max_left _ _)) hAP)
  refine ⟨Omega T (D' ^ 2 / b₁ ^ 2 + 1), D' ^ 2 / b₁ ^ 2 + 1,
    fun w i hi y => hSB.riemann w i hi _ (hSB.copy_sub w i hi y), fun w i hi c hc => ?_,
    Ly.nearB hSB k4⟩
  rw [← eval_Bpoly (T.one_le_wordPeriod _)]
  exact hSB.bound w i hi c hc

end Data

end MLC.Theorem41

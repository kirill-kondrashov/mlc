import MlcUnconditional.IslandWalks
import MlcUnconditional.Levels
import MlcUnconditional.Tripods
import Mlc.Research.Wave.WV1Hull

/-!
# The preimages of a full continuum

For stage 7 of `docs/plans/bounded_satellites.md`; the islands of `docs/independent`, Sections 9 and 11. No code of Kurik, no result of Jaswal.

* `isPreconnected_compl_preimage`: the preimage of a compact set with connected complement under `f_c` has connected complement.
* `isPreconnected_compl_of_union`: one of two disjoint continua whose union does not separate the plane does not separate it.
* **`exists_two_islands`**: the preimage of a full continuum without the critical value consists of two disjoint full continua, each of which is mapped onto it.
* **`exists_islands`**: the islands over finitely many disjoint full continua, as a finite family.
-/

open Set Filter Topology Metric Complex

namespace MLC.Tiles

open MLC.Quadratic

noncomputable section

variable {c : ℂ} {K : Set ℂ}

lemma continuous_fc' (c : ℂ) : Continuous (fc c) := by
  have : fc c = fun z => z ^ 2 + c := funext fun z => fc_eq c z
  rw [this]; fun_prop

lemma isCompact_preimage_fc (hK : IsCompact K) : IsCompact (fc c ⁻¹' K) := by
  have h := isBounded_preimage_iterate_fc c 1 hK.isBounded
  rw [Function.iterate_one] at h
  exact Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage (continuous_fc' c)) h

lemma exists_fc_eq (c w : ℂ) : ∃ z, fc c z = w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) (n := 2) (by norm_num)
  exact ⟨z, by rw [fc_eq, hz]; ring⟩

/-- **The preimage does not separate the plane.** -/
theorem isPreconnected_compl_preimage (hK : IsCompact K) (hKf : IsPreconnected Kᶜ) : IsPreconnected (fc c ⁻¹' K)ᶜ := by
  set S := fc c ⁻¹' K with hS
  have hSc : IsCompact S := isCompact_preimage_fc hK
  obtain ⟨R, hR⟩ := hSc.isBounded.exists_norm_le
  set R' := max R 0 with hR'
  have hE : IsPreconnected {w : ℂ | R' < ‖w‖} := MLC.Research.WV1.isPreconnected_exterior (le_max_right _ _)
  have hES : {w : ℂ | R' < ‖w‖} ⊆ Sᶜ := fun w hw h => absurd (hR w h) (not_le.2 ((le_max_left _ _).trans_lt hw))
  -- every component is unbounded
  have hunb : ∀ z ∈ Sᶜ, ¬ Bornology.IsBounded (connectedComponentIn Sᶜ z) := by
    intro z hz hb
    set U := connectedComponentIn Sᶜ z with hU
    have hUo : IsOpen U := hSc.isClosed.isOpen_compl.connectedComponentIn
    have hzU : z ∈ U := mem_connectedComponentIn hz
    have hUs : U ⊆ Sᶜ := connectedComponentIn_subset _ _
    have hopen : IsOpen (fc c '' U) := by
      have hd : Differentiable ℂ (fc c) := by unfold fc; fun_prop
      have han : AnalyticOnNhd ℂ (fc c) univ := hd.differentiableOn.analyticOnNhd isOpen_univ
      rcases (han.mono (subset_univ U)).is_constant_or_isOpen isPreconnected_connectedComponentIn with ⟨w, hw⟩ | h
      · -- the map is not constant
        exfalso
        have hinf : U.Infinite := by
          obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hUo z hzU
          exact (infinite_of_mem_nhds z (ball_mem_nhds z hr)).mono h1
        have hfin : {v : ℂ | fc c v = w}.Finite := by
          have := encard_iterate_le c 1 w
          exact finite_of_encard_le_coe this
        exact hinf (hfin.subset fun v hv => hw v hv)
      · exact h U Subset.rfl hUo
    have hcl : fc c '' U = fc c '' closure U ∩ Kᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, subset_closure hv, rfl⟩, hUs hv⟩
      · rintro _ ⟨⟨v, hv, rfl⟩, hvK⟩
        refine ⟨v, ?_, rfl⟩
        -- a point of the closure that is not in `S` is in the component
        have hvS : v ∈ Sᶜ := hvK
        have h1 : connectedComponentIn Sᶜ v ∈ 𝓝 v := hSc.isClosed.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hvS)
        obtain ⟨u, hu1, hu2⟩ := mem_closure_iff_nhds.1 hv _ h1
        rw [hU, connectedComponentIn_eq hu2, ← connectedComponentIn_eq hu1]
        exact mem_connectedComponentIn hvS
    have hcc : IsCompact (fc c '' closure U) := (hb.isCompact_closure).image (continuous_fc' c)
    -- so the image is everything
    have hall : Kᶜ ⊆ fc c '' U := by
      by_contra hno
      obtain ⟨w, hw, hwU⟩ := not_subset.1 hno
      obtain ⟨x, hx, hx1, hx2⟩ := hKf (fc c '' U) (fc c '' closure U)ᶜ hopen hcc.isClosed.isOpen_compl (fun x hx => by
        by_cases h : x ∈ fc c '' closure U
        · left; rw [hcl]; exact ⟨h, hx⟩
        · exact .inr h) ⟨_, hUs hzU, mem_image_of_mem _ hzU⟩ ⟨w, hw, fun h => hwU (by rw [hcl]; exact ⟨h, hw⟩)⟩
      exact hx2 (image_mono subset_closure hx1)
    -- but the complement of `K` is not bounded
    have h1 : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self K]; exact hK.isBounded.union ((hcc.isBounded.subset (image_mono subset_closure)).subset hall)
    exact NormedSpace.unbounded_univ ℝ ℂ h1
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  have key : ∀ z ∈ Sᶜ, {w : ℂ | R' < ‖w‖} ⊆ connectedComponentIn Sᶜ z := fun z hz => by
    have : ∃ w ∈ connectedComponentIn Sᶜ z, R' < ‖w‖ := by
      by_contra hno
      push Not at hno
      exact hunb z hz (isBounded_iff_forall_norm_le.2 ⟨R', hno⟩)
    obtain ⟨w, hw, hwR⟩ := this
    rw [connectedComponentIn_eq hw]
    exact hE.subset_connectedComponentIn hwR hES
  have hne : (((R' + 1 : ℝ) : ℂ)) ∈ {w : ℂ | R' < ‖w‖} := by
    have : (0 : ℝ) ≤ R' := le_max_right _ _
    show R' < ‖((R' + 1 : ℝ) : ℂ)‖
    rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  refine ⟨connectedComponentIn Sᶜ p, connectedComponentIn_subset _ _, mem_connectedComponentIn hp, ?_, isPreconnected_connectedComponentIn⟩
  rw [connectedComponentIn_eq (key p hp hne), ← connectedComponentIn_eq (key q hq hne)]
  exact mem_connectedComponentIn hq

/-- **One of two disjoint continua** whose union does not separate the plane does not separate it. -/
theorem isPreconnected_compl_of_union {A B : Set ℂ} (hB : IsCompact B) (hBc : IsPreconnected B) (hA : IsCompact A) (hAB : Disjoint A B) (h : IsPreconnected (A ∪ B)ᶜ) : IsPreconnected Aᶜ := by
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · rwa [union_empty] at h
  -- a point of `B` that is a limit of outer points
  obtain ⟨b, hb, hbcl⟩ : ∃ b ∈ B, b ∈ closure (A ∪ B)ᶜ := by
    by_contra hno
    push Not at hno
    have hBo : IsOpen B := by
      rw [isOpen_iff_mem_nhds]
      intro b hb
      have h1 : (closure (A ∪ B)ᶜ)ᶜ ∈ 𝓝 b := isClosed_closure.isOpen_compl.mem_nhds (hno b hb)
      have h2 : Aᶜ ∈ 𝓝 b := hA.isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 hAB h hb
      filter_upwards [h1, h2] with x hx hxA
      by_contra hxB
      exact hx (subset_closure fun h => h.elim hxA hxB)
    have : B = univ := IsClopen.eq_univ ⟨hB.isClosed, hBo⟩ hBn
    exact NormedSpace.unbounded_univ ℝ ℂ (this ▸ hB.isBounded)
  have h1 : IsPreconnected (insert b (A ∪ B)ᶜ) := h.subset_closure (subset_insert _ _) (insert_subset hbcl subset_closure)
  have h2 := h1.union b (mem_insert _ _) hb hBc
  have e : insert b (A ∪ B)ᶜ ∪ B = Aᶜ := by
    ext x; constructor
    · rintro ((rfl | hx) | hx)
      · exact fun h => disjoint_left.1 hAB h hb
      · exact fun h => hx (.inl h)
      · exact fun h => disjoint_left.1 hAB h hx
    · intro hx
      by_cases hxB : x ∈ B
      · exact .inr hxB
      · exact .inl (.inr fun h => h.elim hx hxB)
  rwa [e] at h2

/-- A closed connected unbounded set through a point off `K`, that does not meet `K`. -/
lemma exists_ray_off (hK : IsCompact K) (hKf : IsPreconnected Kᶜ) (hc : c ∉ K) : ∃ E : Set ℂ, IsClosed E ∧ IsPreconnected E ∧ ¬ Bornology.IsBounded E ∧ c ∈ E ∧ Disjoint E K := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set R' := max R 0 + 1 with hR'
  have hR0 : (0 : ℝ) ≤ max R 0 := le_max_right _ _
  set o : ℂ := ((R' + 1 : ℝ) : ℂ) with ho
  have hon : ‖o‖ = R' + 1 := by rw [ho, norm_real, Real.norm_of_nonneg (by linarith)]
  have hoK : o ∈ Kᶜ := fun h => by have := hR o h; rw [hon] at this; linarith [le_max_left R 0]
  have hpc : IsPathConnected Kᶜ := (hK.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨⟨c, hc⟩, hKf⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn c hc o hoK
  have hEc : IsPreconnected {w : ℂ | R' ≤ ‖w‖} := by
    have h1 : IsPreconnected {w : ℂ | R' < ‖w‖} := MLC.Research.WV1.isPreconnected_exterior (by linarith)
    refine h1.subset_closure (fun w (hw : R' < ‖w‖) => hw.le) fun w hw => ?_
    have hw' : R' ≤ ‖w‖ := hw
    have hw0 : 0 < ‖w‖ := by linarith
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((1 + ε / (2 * ‖w‖) : ℝ) : ℂ) * w, ?_, ?_⟩
    · show R' < ‖((1 + ε / (2 * ‖w‖) : ℝ) : ℂ) * w‖
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      have : (1 + ε / (2 * ‖w‖)) * ‖w‖ = ‖w‖ + ε / 2 := by field_simp
      rw [this]; linarith
    · have e : w - ((1 + ε / (2 * ‖w‖) : ℝ) : ℂ) * w = -(((ε / (2 * ‖w‖) : ℝ) : ℂ) * w) := by push_cast; ring
      rw [dist_eq_norm, e, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      have : ε / (2 * ‖w‖) * ‖w‖ = ε / 2 := by field_simp
      rw [this]; linarith
  have hoE : o ∈ {w : ℂ | R' ≤ ‖w‖} := by show R' ≤ ‖o‖; rw [hon]; linarith
  refine ⟨range γ ∪ {w : ℂ | R' ≤ ‖w‖}, (isCompact_range γ.continuous).isClosed.union (isClosed_le continuous_const continuous_norm), (isPreconnected_range γ.continuous).union o ⟨1, γ.target⟩ hoE hEc, fun hb => ?_, .inl ⟨0, γ.source⟩, disjoint_left.2 ?_⟩
  · obtain ⟨B, hB⟩ := hb.exists_norm_le
    set v : ℂ := ((max B 0 + R' + 1 : ℝ) : ℂ) with hv
    have hB0 : (0 : ℝ) ≤ max B 0 := le_max_right _ _
    have hvn : ‖v‖ = max B 0 + R' + 1 := by rw [hv, norm_real, Real.norm_of_nonneg (by linarith)]
    have := hB v (.inr (by show R' ≤ ‖v‖; rw [hvn]; linarith))
    rw [hvn] at this; linarith [le_max_left B 0]
  · rintro _ (⟨t, rfl⟩ | hw) hwK
    · exact hγ t hwK
    · have := hR _ hwK
      have hw' : R' ≤ _ := hw
      linarith [le_max_left R 0]

/-- **Two islands** over a full continuum without the critical value. -/
theorem exists_two_islands (hK : IsCompact K) (hKc : IsPreconnected K) (hKf : IsPreconnected Kᶜ) (hc : c ∉ K) :
    ∃ I : Bool → Set ℂ, (∀ σ, IsCompact (I σ) ∧ IsPreconnected (I σ) ∧ IsPreconnected (I σ)ᶜ ∧ fc c '' I σ = K) ∧ Disjoint (I true) (I false) ∧ fc c ⁻¹' K = I true ∪ I false := by
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := exists_ray_off hK hKf hc
  obtain ⟨U, u1, u2, u3, u4⟩ := exists_halves h1 h2 h3 h4
  have hS := isCompact_preimage_fc (c := c) hK
  have hcov : ∀ z ∈ fc c ⁻¹' K, z ∈ U true ∨ z ∈ U false := fun z hz => by
    obtain ⟨σ, hσ⟩ := (u3 z).1 fun h => disjoint_left.1 h5 h hz
    cases σ; exacts [.inr hσ, .inl hσ]
  set I : Bool → Set ℂ := fun σ => fc c ⁻¹' K ∩ U σ with hI
  have hdU : ∀ σ, Disjoint (U σ) (U (!σ)) := fun σ => by cases σ; exacts [u2.symm, u2]
  have hId : ∀ σ, I σ = fc c ⁻¹' K \ U (!σ) := fun σ => by
    ext z; constructor
    · exact fun h => ⟨h.1, disjoint_left.1 (hdU σ) h.2⟩
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      have := hcov z h
      cases σ
      · exact this.resolve_left h'
      · exact this.resolve_right h'
  have hIc : ∀ σ, IsCompact (I σ) := fun σ => by rw [hId]; exact hS.diff (u1 _)
  have hIK : ∀ σ, fc c '' I σ = K := fun σ => by
    refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.1) fun w hw => ?_
    obtain ⟨z, rfl⟩ := exists_fc_eq c w
    have hneg : fc c (-z) = fc c z := by rw [fc_eq, fc_eq]; ring
    by_cases hz : z ∈ U σ
    · exact ⟨z, ⟨hw, hz⟩, rfl⟩
    · refine ⟨-z, ⟨by show fc c (-z) ∈ K; rw [hneg]; exact hw, ?_⟩, hneg⟩
      have hw' : -z ∈ fc c ⁻¹' K := by show fc c (-z) ∈ K; rw [hneg]; exact hw
      by_contra h
      have a1 : z ∈ U (!σ) := by have := hcov z hw; cases σ; exacts [this.resolve_right hz, this.resolve_left hz]
      have a2 : -z ∈ U (!σ) := by have := hcov _ hw'; cases σ; exacts [this.resolve_right h, this.resolve_left h]
      have a3 := u4 _ a1 a2 hneg.symm
      rw [← a3] at h
      -- then `z = 0` and `c ∈ K`
      have a4 : z = 0 := by have : z + z = 0 := by nth_rw 1 [a3]; ring
                            linear_combination this / 2
      rw [a4] at hw
      have : fc c 0 = c := by rw [fc_eq]; ring
      exact hc (this ▸ hw)
  have hIp : ∀ σ, IsPreconnected (I σ) := fun σ => by
    have : CompactSpace (I σ) := isCompact_iff_compactSpace.1 (hIc σ)
    have hcont : Continuous fun z : I σ => fc c z := (continuous_fc' c).comp continuous_subtype_val
    have hinj : Function.Injective fun z : I σ => fc c z := fun x y e => Subtype.ext (u4 σ x.2.2 y.2.2 e)
    have h := hKc.preimage_of_isClosedMap hinj hcont.isClosedMap (by
      rw [← hIK σ]; rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩)
    have e : (fun z : I σ => fc c z) ⁻¹' K = univ := eq_univ_of_forall fun z => z.2.1
    rw [e] at h
    exact isPreconnected_iff_preconnectedSpace.2 ⟨h⟩
  have hun : fc c ⁻¹' K = I true ∪ I false := by
    ext z; exact ⟨fun h => (hcov z h).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩, fun h => h.elim And.left And.left⟩
  have hd : Disjoint (I true) (I false) := u2.mono inter_subset_right inter_subset_right
  have hf := isPreconnected_compl_preimage (c := c) hK hKf
  rw [hun] at hf
  refine ⟨I, fun σ => ⟨hIc σ, hIp σ, ?_, hIK σ⟩, hd, hun⟩
  cases σ
  · rw [union_comm] at hf; exact isPreconnected_compl_of_union (hIc true) (hIp true) (hIc false) hd.symm hf
  · exact isPreconnected_compl_of_union (hIc false) (hIp false) (hIc true) hd hf

/-- **The islands** over finitely many disjoint full continua. -/
theorem exists_islands {k : ℕ} {K : Fin k → Set ℂ} (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k), k ≤ k' ∧ k' ≤ 2 * k ∧ (∀ a, IsCompact (I a) ∧ IsPreconnected (I a) ∧ IsPreconnected (I a)ᶜ ∧ (I a).Nontrivial ∧ MapsTo (fc c) (I a) (K (b a))) ∧ (∀ a a', a ≠ a' → Disjoint (I a) (I a')) ∧ ∀ i y, fc c y ∈ K i → ∃ a, b a = i ∧ y ∈ I a := by
  classical
  -- over each set
  have hone : ∀ i, ∃ J : Bool → Set ℂ, (∀ σ, (c ∈ K i → σ = true) → IsCompact (J σ) ∧ IsPreconnected (J σ) ∧ IsPreconnected (J σ)ᶜ ∧ fc c '' J σ = K i) ∧ (c ∉ K i → Disjoint (J true) (J false)) ∧ ∀ y, fc c y ∈ K i → ∃ σ, (c ∈ K i → σ = true) ∧ y ∈ J σ := fun i => by
    by_cases hc : c ∈ K i
    · refine ⟨fun _ => fc c ⁻¹' K i, fun σ _ => ⟨isCompact_preimage_fc (hK i), ?_, isPreconnected_compl_preimage (hK i) (hKf i), ?_⟩, fun h => absurd hc h, fun y hy => ⟨true, fun _ => rfl, hy⟩⟩
      · have h1 := isPreconnected_quadratic_preimage (hKc i) (hK i).isClosed hc
        have e : fc c ⁻¹' K i = {z : ℂ | z ^ 2 + c ∈ K i} := by ext z; show fc c z ∈ K i ↔ z ^ 2 + c ∈ K i; rw [fc_eq]
        rw [e]; exact h1
      · exact image_preimage_eq (K i) (f := fc c) fun w => exists_fc_eq c w
    · obtain ⟨J, h1, h2, h3⟩ := exists_two_islands (hK i) (hKc i) (hKf i) hc
      refine ⟨J, fun σ _ => h1 σ, fun _ => h2, fun y hy => ?_⟩
      have : y ∈ J true ∪ J false := h3 ▸ hy
      rcases this with h | h
      exacts [⟨true, fun h' => absurd h' hc, h⟩, ⟨false, fun h' => absurd h' hc, h⟩]
  choose J hJ hJd hJc using hone
  set N := {x : Fin k × Bool // c ∈ K x.1 → x.2 = true} with hN
  set e := Fintype.equivFin N with he
  refine ⟨Fintype.card N, fun a => J (e.symm a).1.1 (e.symm a).1.2, fun a => (e.symm a).1.1, ?_, ?_, fun a => ?_, fun a a' haa => ?_, fun i y hy => ?_⟩
  · have := Fintype.card_le_of_injective (fun i : Fin k => (⟨(i, true), fun _ => rfl⟩ : N)) fun i j h => congrArg (fun x : N => x.1.1) h
    rwa [Fintype.card_fin] at this
  · have := Fintype.card_subtype_le fun x : Fin k × Bool => c ∈ K x.1 → x.2 = true
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    have h2 : Fintype.card N ≤ k * 2 := this
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := hJ _ _ (e.symm a).2
    refine ⟨h1, h2, h3, ?_, fun y hy => by rw [← h4]; exact ⟨y, hy, rfl⟩⟩
    have := hKn (e.symm a).1.1
    rw [← h4] at this
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := this
    exact ⟨x, hx, y, hy, fun h => hxy (h ▸ rfl)⟩
  · have hne : e.symm a ≠ e.symm a' := fun h => haa (e.symm.injective h)
    obtain ⟨-, -, -, h4⟩ := hJ _ _ (e.symm a).2
    obtain ⟨-, -, -, h4'⟩ := hJ _ _ (e.symm a').2
    by_cases hi : (e.symm a).1.1 = (e.symm a').1.1
    · have hs : (e.symm a).1.2 ≠ (e.symm a').1.2 := fun h => hne (Subtype.ext (Prod.ext hi h))
      have hc : c ∉ K (e.symm a).1.1 := fun h => hs (((e.symm a).2 h).trans ((e.symm a').2 (hi ▸ h)).symm)
      have hd := hJd _ hc
      show Disjoint (J (e.symm a).1.1 (e.symm a).1.2) (J (e.symm a').1.1 (e.symm a').1.2)
      rw [← hi]
      generalize (e.symm a).1.2 = s at *
      generalize (e.symm a').1.2 = s' at *
      cases s <;> cases s'
      exacts [absurd rfl hs, hd.symm, hd, absurd rfl hs]
    · refine disjoint_left.2 fun y hy hy' => disjoint_left.1 (hKd _ _ hi) (h4 ▸ mem_image_of_mem _ hy) (h4' ▸ mem_image_of_mem _ hy')
  · obtain ⟨σ, h1, h2⟩ := hJc i y hy
    exact ⟨e ⟨(i, σ), h1⟩, by simp, by simpa using h2⟩

end

end MLC.Tiles

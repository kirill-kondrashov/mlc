import MlcUnconditional.NestedCollars
import MlcUnconditional.PrimitiveFrame
import MlcUnconditional.GreenNest
import Mlc.Research.RenormalizationPeriod

/-!
# The return map of a bush of a primitive level is quadratic-like

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "The return map of a bush". No code of Kurik, no result of Jaswal.

* `PrimCycle.isReturn`: the hypotheses of `Return` hold for the bush of `0` of a primitive cycle of `z² + c`, `c ∈ M`.
* **`PrimCycle.exists_return`**: the bush of `0` has a disc `V` around it, disjoint from the other bushes, on which `f ^ k` is a quadratic-like map from a disc `U`, with the closure of `U` in `V`; the capacity of the bush in `V` is at most an absolute constant times its annular width.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering

noncomputable section

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- A point of the surface whose image under `f ^ q`, `q ≥ 1`, is not in the surface. -/
lemma exists_leaving_point (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) (hc : c ∈ MandelbrotSet) {q : ℕ} (hq : 1 ≤ q) : ∃ y ∈ surface c K 1, (fc c)^[q] y ∉ surface c K 1 := by
  obtain ⟨y, hy⟩ : ∃ y, green_function c y = 1 / 2 := by
    have h0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
    obtain ⟨z, hz⟩ : ∃ z, 1 ≤ green_function c z := by
      by_contra hno
      push Not at hno
      exact NormedSpace.unbounded_univ ℝ ℂ ((isBounded_sublevel (c := c) 1).subset fun z _ => hno z)
    have h1 := isPreconnected_univ.intermediate_value (mem_univ (0 : ℂ)) (mem_univ z) (continuous_green_function c).continuousOn
    obtain ⟨y, -, hy⟩ := h1 (show (1 / 2 : ℝ) ∈ Icc _ _ from ⟨by rw [h0]; norm_num, by linarith⟩)
    exact ⟨y, hy⟩
  refine ⟨y, ⟨by show green_function c y < 1; rw [hy]; norm_num, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [(green_function_eq_zero_iff_mem_K c y).2 (hKJ i hi)] at hy; norm_num at hy
  · have h1 : green_function c ((fc c)^[q] y) < 1 := h.1
    rw [green_iterate, hy] at h1
    have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
    linarith

/-- The bushes are isolated in their preimages. -/
lemma PrimCycle.exists_isolated (H : PrimCycle (Homeomorph.refl ℂ) c K next) (i : Fin k) (q : ℕ) : ∃ O, IsOpen O ∧ K i ⊆ O ∧ ∀ y ∈ O, (fc c)^[q] y ∈ K i → y ∈ K i := by
  obtain ⟨k', I, b, -, -, hI, hId, hfib⟩ := exists_islands_iterate (c := c) H.compact H.conn H.full H.nontrivial H.disj q
  have hinv : MapsTo (fc c)^[q] (⋃ i, K i) (⋃ i, K i) := H.mapsTo.iterate q
  have hsub : K i ⊆ ⋃ a, I a := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hinv (mem_iUnion.2 ⟨i, hz⟩))
    obtain ⟨a, -, ha⟩ := hfib j z hj
    exact mem_iUnion.2 ⟨a, ha⟩
  obtain ⟨x, hx⟩ := H.nonempty i
  obtain ⟨d, hd⟩ := mem_iUnion.1 (hsub hx)
  have h1 : I d ⊆ K i := H.island q (hI d).2.1 (fun z hz => mem_iUnion.2 ⟨b d, (hI d).2.2.2.2 hz⟩) ⟨x, hd, hx⟩
  have h2 : K i ⊆ I d := subset_one (fun a => (hI a).1.isClosed) hId (H.conn i) hsub ⟨x, hx, hd⟩
  have hcl : IsClosed (⋃ a : {a // a ≠ d}, I a) := isClosed_iUnion_of_finite fun a => (hI a).1.isClosed
  refine ⟨(⋃ a : {a // a ≠ d}, I a)ᶜ, hcl.isOpen_compl, fun z hz h => ?_, fun y hy hF => ?_⟩
  · obtain ⟨⟨a, ha⟩, hz'⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hId a d ha) hz' (h2 hz)
  · obtain ⟨a, -, ha⟩ := hfib i y hF
    by_cases had : a = d
    · exact h1 (had ▸ ha)
    · exact absurd (mem_iUnion.2 ⟨⟨a, had⟩, ha⟩) hy

/-- **The return map** of the bush of `0`. -/
theorem PrimCycle.isReturn (H : PrimCycle (Homeomorph.refl ℂ) c K next) (hc : c ∈ MandelbrotSet) (h3 : 3 ≤ k) (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) {i₀ : Fin k} (h0 : (0 : ℂ) ∈ K i₀) (hret : next^[k] i₀ = i₀) {P₀ P₁ : ℂ → ℂ} {Pa : Fin k → ℂ → ℂ} {l : Fin (k + 1) → ℝ}
    (S : HoleSystem (surface c K 1) (Fin.cons (levelSet c 1) K : Fin (k + 1) → Set ℂ) (Fin.cons P₁ Pa) l 0 P₀) {g : ℝ} (hcov : IsDiscCov (Pa i₀) (ball 0 1) (surface c K 1)) (hg : RingEnd (Pa i₀ ∘ uncayley) (surface c K 1) (K i₀) g) (hgen : IsGen (Pa i₀ ∘ uncayley) g) :
    Return c k (Pa i₀) (surface c K 1) (K i₀) g := by
  have hs : ∀ i, K i ⊆ {z | green_function c z < 1} := fun i z hz => by show green_function c z < 1; rw [(green_function_eq_zero_iff_mem_K c z).2 (hKJ i hz)]; exact one_pos
  obtain ⟨z₀, Pa', HD⟩ := holedDomain_green hc h3 H.compact H.conn H.full H.nontrivial H.disj one_pos hs
  have himg : ∀ (n : ℕ) (i : Fin k), MapsTo (fc c)^[n] (K i) (K (next^[n] i)) := fun n => by
    induction n with
    | zero => exact fun i z hz => hz
    | succ n ih => intro i z hz; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← H.image]; exact mem_image_of_mem _ (ih i hz)
  refine ⟨hcov, HD.isOpen, HD.connY, hg, hgen, fun y => ?_, fun j _ _ h => h.2 (mem_iUnion.2 ⟨_, himg j i₀ h0⟩), exists_leaving_point hKJ hc (by omega), ?_, HD.off i₀, H.compact i₀, H.conn i₀, H.full i₀, h0, fun z hz w hw he => ?_, fun z hz => ?_, H.exists_isolated i₀ k⟩
  · have : ∀ n, ∀ y, (fc c)^[n] y ∈ surface c K 1 → y ∈ surface c K 1 := fun n => by
      induction n with
      | zero => exact fun y hy => hy
      | succ n ih => exact fun y hy => H.mem_surface (ih _ (by rwa [Function.iterate_succ_apply] at hy))
    exact this k y
  · have e1 : K i₀ ∪ surface c K 1 = {z | green_function c z < 1} \ ⋃ j : {j // j ≠ i₀}, K j := by
      ext z; constructor
      · rintro (hz | ⟨h1, h2⟩)
        · refine ⟨hs i₀ hz, fun h4 => ?_⟩
          obtain ⟨⟨j, hj⟩, h5⟩ := mem_iUnion.1 h4
          exact disjoint_left.1 (H.disj j i₀ hj) h5 hz
        · exact ⟨h1, fun h4 => by obtain ⟨⟨j, hj⟩, h5⟩ := mem_iUnion.1 h4; exact h2 (mem_iUnion.2 ⟨j, h5⟩)⟩
      · rintro ⟨h1, h2⟩
        by_cases hz : z ∈ K i₀
        · exact .inl hz
        · refine .inr ⟨h1, fun h4 => ?_⟩
          obtain ⟨j, hj⟩ := mem_iUnion.1 h4
          by_cases hji : j = i₀
          · exact hz (hji ▸ hj)
          · exact h2 (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
    rw [e1]
    exact (isOpen_lt (continuous_green_function c) continuous_const).sdiff (isClosed_iUnion_of_finite fun j => (H.compact j).isClosed)
  · exact (quad_meet S (Fin.succ_ne_zero i₀) (Fin.succ_ne_zero i₀) hz hw he).2
  · have := himg k i₀ hz; rwa [hret] at this

/-- **The return map of a bush is quadratic-like.** -/
theorem PrimCycle.exists_return : ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ), 3 ≤ k → ∀ (c : ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k), PrimCycle (Homeomorph.refl ℂ) c K next → c ∈ MandelbrotSet → (∀ i, K i ⊆ MLC.Quadratic.K c) → (∀ i j, ∃ n, next^[n] i = j) →
    ∀ i₀, (0 : ℂ) ∈ K i₀ → ∃ (P₁ : ℂ → ℂ) (g : ℝ), RingEnd (P₁ ∘ uncayley) (surface c K 1) (K i₀) g ∧ IsGen (P₁ ∘ uncayley) g ∧ IsDiscCov P₁ (ball 0 1) (surface c K 1) ∧
      ∃ F : Research.WDY.QuadraticLike, F.toFun = (fc c)^[k] ∧ K i₀ ⊆ F.dom ∧ closure F.dom ⊆ F.cod ∧ F.cod ⊆ {z | green_function c z < 1} ∧ (∀ j ≠ i₀, Disjoint (K j) F.cod) ∧ cap (K i₀) F.cod ≤ ENNReal.ofReal (A * Real.log g) := by
  obtain ⟨A, hA, hcap⟩ := cap_bushDisc_le
  refine ⟨A, hA, fun k h3 c K next H hc hKJ horb i₀ h0 => ?_⟩
  obtain ⟨P₀, P₁, Pa, l, S, hR, -⟩ := (nest_green H hc h3 hKJ horb).exists_frame
  rw [tsurf_green_zero] at S hR
  obtain ⟨l', hl'⟩ := (hR i₀).ring
  obtain ⟨g, hg, hgen⟩ := exists_generator (hR i₀).cov hl'
  -- the bushes in their cyclic order
  obtain ⟨e, he, hstep, he1⟩ := exists_enum horb i₀
  have hiter : ∀ (r : ℕ) (b : ZMod k), next^[r] (e b) = e (b + r) := fun r => by
    induction r with
    | zero => intro b; simp
    | succ r ih => intro b; rw [Function.iterate_succ_apply', ih, hstep]; congr 1; push_cast; ring
  have hret : next^[k] i₀ = i₀ := by rw [← he1, hiter]; simp
  have hret' : ∀ j, 0 < j → j < k → next^[j] i₀ ≠ i₀ := fun j h1 h2 h => by
    rw [← he1, hiter] at h
    have h4 : ((j : ℕ) : ZMod k) = 0 := by simpa using he.injective h
    rw [ZMod.natCast_eq_zero_iff] at h4
    exact absurd (Nat.le_of_dvd h1 h4) (not_le.2 h2)
  have D := H.isReturn hc h3 hKJ h0 hret S (hR i₀).cov hg hgen
  have hpi := Real.pi_pos
  have hpi2 : 0 < Real.pi / 2 := by positivity
  set V := bushDisc (Pa i₀ ∘ uncayley) (K i₀) (Real.pi / 2) with hV
  have hRm : MapsTo (Pa i₀ ∘ uncayley) upper (surface c K 1) := (hR i₀).cov.halfPlane.2.1
  have hVG : V ⊆ {z | green_function c z < 1} := by
    rintro _ (hz | ⟨z, hz, rfl⟩)
    · show green_function c _ < 1
      rw [(green_function_eq_zero_iff_mem_K c _).2 (hKJ i₀ hz)]; exact one_pos
    · exact (hRm hz.1).1
  have hoffV : ∀ j ≠ i₀, Disjoint (K j) V := fun j hj => by
    rw [disjoint_left]
    rintro y hy (hz | ⟨z, hz, rfl⟩)
    · exact disjoint_left.1 (H.disj j i₀ hj) hy hz
    · exact (hRm hz.1).2 (mem_iUnion.2 ⟨j, hy⟩)
  have himg : ∀ (n : ℕ) (i : Fin k), MapsTo (fc c)^[n] (K i) (K (next^[n] i)) := fun n => by
    induction n with
    | zero => exact fun i z hz => hz
    | succ n ih => intro i z hz; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← H.image]; exact mem_image_of_mem _ (ih i hz)
  have hcl := D.closure_subset hpi2 le_rfl
  have h0V : (fc c)^[k] 0 ∈ V := .inl (D.maps h0)
  obtain ⟨F, F1, F2, F3⟩ := exists_quadraticLike (c := c) (by omega : 1 ≤ k) (isOpen_bushDisc D.cov D.ring D.union hpi2) (isSimplyConnected_bushDisc D.cov D.ring D.union D.off D.compact D.connB D.full D.nonemptyB D.inj) ((isBounded_sublevel (c := c) 1).subset hVG)
    (fun j h1 h2 h => disjoint_left.1 (hoffV _ (hret' j h1 h2)) (himg j i₀ h0) h) h0V hcl
  refine ⟨Pa i₀, g, hg, hgen, (hR i₀).cov, F, F3, ?_, by rw [F1, F2]; exact hcl, by rw [F2]; exact hVG, by rw [F2]; exact hoffV, ?_⟩
  · rw [F1]
    exact (H.conn i₀).subset_connectedComponentIn h0 fun z hz => .inl (D.maps hz)
  · rw [F2]
    exact hcap D.cov D.ring D.union D.off (((isBounded_sublevel (c := c) 1)).subset fun z hz => hz.1) D.compact D.nonemptyB D.inj hgen

end

end MLC.Waves

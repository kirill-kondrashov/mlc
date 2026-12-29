import MlcUnconditional.QuadraticNest
import MlcUnconditional.PrimitiveGrowth
import MlcUnconditional.BushReturn

/-!
# Primitive levels inside a bush

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Primitive levels inside a bush". No code of Kurik, no result of Jaswal.

* `AnnGen.le_of_conformal`: the annular width of a bush in a conformal coordinate of a part of the surface is at least the width in the surface.
* `iterate_eq_iff`: the numbering of a cycle by the iterates of `next`.
* `PrimCycle.iterate_crit`: in the bush of `0` the return map has only one preimage of the next bush.
* **`PrimCycle.width_inside`**: the annular width at a primitive level of the period `q p` is at most `A / p` times the one of the period `q`, plus a constant that depends on `p` only.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering MLC.Research.WDY MLC.Foundations.Riem MLC.Qc

noncomputable section

/-- **The annular width in a coordinate** of a part of the surface is at least the one in the surface. -/
theorem AnnGen.le_of_conformal {W A Y Y' : Set ℂ} {φ Ψ : ℂ → ℂ} {g g' : ℝ} (hI : Iso W (ball 0 1) φ Ψ) (hA : IsCompact A) (hAn : A.Nonempty) (hAW : A ⊆ W) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hY' : Y' ⊆ ball 0 1) (hsub : MapsTo Ψ Y' Y) (h' : AnnGen Y' (φ '' A) g') (h : AnnGen Y A g) : g ≤ g' := by
  obtain ⟨P, h1, h2, -⟩ := h'
  have hm := h1.halfPlane.2.1
  refine h.le_of_map hY hYc (S := Ψ ∘ (P ∘ uncayley)) (hI.holo'.comp h1.halfPlane.1 fun z hz => hY' (hm hz)) (hsub.comp hm) h2.one_lt (fun z hz => congrArg Ψ (h2.dil z hz)) fun ε hε => ?_
  have hO : IsOpen (ball (0 : ℂ) 1 ∩ Ψ ⁻¹' thickening ε A) := hI.holo'.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_thickening
  have hcA : IsCompact (φ '' A) := hA.image_of_continuousOn (hI.holo.continuousOn.mono hAW)
  obtain ⟨δ, hδ, h3⟩ := hcA.exists_thickening_subset_open hO (by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨hI.maps (hAW ha), ?_⟩
    show Ψ (φ a) ∈ thickening ε A
    rw [hI.left a (hAW ha)]; exact self_subset_thickening hε A ha)
  obtain ⟨θ, hθ, h4⟩ := exists_low_near h2 hδ
  exact ⟨θ, hθ, fun z hz hza => (mem_thickening_iff_infDist_lt hAn).1 (h3 ((mem_thickening_iff_infDist_lt (hAn.image φ)).2 (h4 z hz hza))).2⟩

/-- Coordinates of a disc. -/
lemma exists_iso_ball {W : Set ℂ} {φ : ℂ → ℂ} (hW : IsOpen W) (hφ : IsConformalOntoDisc W φ) : ∃ Ψ, Iso W (ball 0 1) φ Ψ := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hd : DifferentiableOn ℂ (Function.invFunOn φ W) (ball 0 1) := by rw [← h3]; exact h1.invFunOn hW h2
  exact ⟨Function.invFunOn φ W, hW, isOpen_ball, h1, hd, fun z hz => h3 ▸ mem_image_of_mem φ hz, fun t ht => Function.invFunOn_mem (h3.symm ▸ ht : t ∈ φ '' W), h2.leftInvOn_invFunOn, fun t ht => Function.invFunOn_eq (h3.symm ▸ ht : t ∈ φ '' W)⟩

/-- The capacity in a coordinate. -/
lemma cap_image_le {W A : Set ℂ} {φ Ψ : ℂ → ℂ} (hI : Iso W (ball 0 1) φ Ψ) (hAW : A ⊆ W) {h : ℂ → ℝ} (hh : TestIn W h) (h1 : ∀ z ∈ A, h z = 1) : cap (φ '' A) (ball 0 1) ≤ energy h := by
  obtain ⟨h2, h3⟩ := hI.symm.test hh
  refine le_trans (iInf₂_le (MLC.Covering.pull (ball 0 1) Ψ h) ⟨h2, ?_⟩) h3
  rintro _ ⟨a, ha, rfl⟩
  rw [pull_of_mem (hI.maps (hAW ha)), hI.left a (hAW ha)]; exact h1 a ha

/-- Every bush has an annular covering with a generator. -/
lemma Nest.exists_annGen {ω : ℂ ≃ₜ ℂ} {c : ℂ} {Δ Γ : Set ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k} (N : Nest ω c Δ Γ K next) (i : Fin k) : ∃ g, AnnGen (tsurf ω c Δ K 0) (K i) g := by
  obtain ⟨P₀, P₁, Pa, l, S, hR, -⟩ := N.exists_frame
  obtain ⟨l', hl'⟩ := (hR i).ring
  obtain ⟨g, h1, h2⟩ := exists_generator (hR i).cov hl'
  exact ⟨g, Pa i, (hR i).cov, h1, h2⟩

/-- **The numbering of a cycle.** -/
lemma iterate_eq_iff {k : ℕ} {next : Fin k → Fin k} (horb : ∀ i j, ∃ n, next^[n] i = j) (i : Fin k) (a b : ℕ) : next^[a] i = next^[b] i ↔ a ≡ b [MOD k] := by
  obtain ⟨e, he, hstep, he1⟩ := exists_enum horb i
  have hiter : ∀ (r : ℕ) (b : ZMod k), next^[r] (e b) = e (b + r) := fun r => by
    induction r with
    | zero => intro b; simp
    | succ r ih => intro b; rw [Function.iterate_succ_apply', ih, hstep]; congr 1; push_cast; ring
  rw [← he1, hiter, hiter, he.injective.eq_iff, add_right_inj, ZMod.natCast_eq_natCast_iff]

section Cycle

variable {c : ℂ} {m : ℕ} {K : Fin m → Set ℂ} {next : Fin m → Fin m}

lemma PrimCycle.image_iterate (H : PrimCycle (Homeomorph.refl ℂ) c K next) (n : ℕ) (i : Fin m) : (fc c)^[n] '' K i = K (next^[n] i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ, image_comp, Function.iterate_succ_apply, ← ih, ← H.image]; rfl

/-- The bush of `0` is symmetric. -/
lemma PrimCycle.neg_mem (H : PrimCycle (Homeomorph.refl ℂ) c K next) {i₀ : Fin m} (h0 : (0 : ℂ) ∈ K i₀) {y : ℂ} (hy : y ∈ K i₀) : -y ∈ K i₀ := by
  have h1 : fc c 0 ∈ K (next i₀) := by rw [← H.image]; exact mem_image_of_mem (fc c) h0
  have h2 : c ∈ K (next i₀) := by rwa [show fc c 0 = c by rw [fc_eq]; ring] at h1
  refine H.prim i₀ h2 ?_
  show fc c (-y) ∈ K (next i₀)
  rw [show fc c (-y) = fc c y by rw [fc_eq, fc_eq]; ring, ← H.image]; exact mem_image_of_mem (fc c) hy

/-- **The only preimage of the bush after the bush of `0`** under the return map. -/
lemma PrimCycle.iterate_crit (H : PrimCycle (Homeomorph.refl ℂ) c K next) {i₀ : Fin m} (h0 : (0 : ℂ) ∈ K i₀) {q : ℕ} (hq : 1 ≤ q) {F : QuadraticLike} (hF : F.toFun = (fc c)^[q]) (hd : deriv F.toFun 0 = 0) (hKF : K i₀ ⊆ F.dom) {z : ℂ} (hz : z ∈ F.dom) (hzK : F.toFun z ∈ K (next^[q] i₀)) : z ∈ K i₀ := by
  rw [hF, ← H.image_iterate q i₀] at hzK
  obtain ⟨y, hy, hyz⟩ := hzK
  have hyz' : F.toFun y = F.toFun z := by rw [hF]; exact hyz
  by_cases hy0 : y = 0
  · subst hy0
    rw [(order_critical F (hKF h0) hd).2 z hz hyz'.symm]; exact h0
  by_contra hno
  have hny := H.neg_mem h0 hy
  have hneg : F.toFun (-y) = F.toFun z := by
    rw [← hyz', hF]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    congr 1; rw [fc_eq, fc_eq]; ring
  refine not_three F (F.mapsTo hz) (z₁ := z) (z₂ := y) (z₃ := -y) ⟨hz, rfl⟩ ⟨hKF hy, hyz'⟩ ⟨hKF hny, hneg⟩ (fun h => hno (h ▸ hy)) (fun h => hno (h ▸ hny)) fun h => hy0 ?_
  linear_combination h / 2

end Cycle

lemma deriv_iterate_zero {c : ℂ} {q : ℕ} (hq : 1 ≤ q) : deriv ((fc c)^[q]) 0 = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hd : Differentiable ℂ (fc c) := by
    have : fc c = fun z => z ^ 2 + c := funext fun z => fc_eq c z
    rw [this]; fun_prop
  have h0 : HasDerivAt (fc c) 0 0 := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * 0) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).pow 2).add_const c
    rw [mul_zero] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun z => fc_eq c z)
  rw [Function.iterate_succ]
  have h2 := ((hd.iterate r).differentiableAt (x := fc c 0)).hasDerivAt.comp (0 : ℂ) h0
  rw [h2.deriv, mul_zero]

/-- The successor in `Fin p`. -/
def cycNext {p : ℕ} (hp : 0 < p) (a : Fin p) : Fin p := ⟨(a + 1) % p, Nat.mod_lt _ hp⟩

lemma cycNext_iterate {p : ℕ} (hp : 0 < p) (n : ℕ) (a : Fin p) : (((cycNext hp)^[n] a : Fin p) : ℕ) = (a + n) % p := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt a.2]
  | succ n ih => rw [Function.iterate_succ_apply']; show ((((cycNext hp)^[n] a : Fin p) : ℕ) + 1) % p = _; rw [ih, Nat.mod_add_mod, add_assoc]

lemma cycNext_orb {p : ℕ} (hp : 0 < p) (a b : Fin p) : ∃ n, (cycNext hp)^[n] a = b := by
  refine ⟨b + (p - a), Fin.ext ?_⟩
  rw [cycNext_iterate, show (a : ℕ) + (b + (p - a)) = b + p by have := a.2; omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]

/-- **The cycle inside a bush.** The bushes `K` of the period `q p` in the bush `J j₀` of `0` of the period `q` are the ones with a number that `q` divides. -/
lemma PrimCycle.subset_iff {c : ℂ} {q m : ℕ} {J : Fin q → Set ℂ} {nextJ : Fin q → Fin q} {K : Fin m → Set ℂ} {next : Fin m → Fin m} (HJ : PrimCycle (Homeomorph.refl ℂ) c J nextJ) (H : PrimCycle (Homeomorph.refl ℂ) c K next) (horbJ : ∀ i j, ∃ n, nextJ^[n] i = j)
    (hKJ : ∀ i, ∃ j, K i ⊆ J j) {j₀ : Fin q} {i₀ : Fin m} (h0J : (0 : ℂ) ∈ J j₀) (h0 : (0 : ℂ) ∈ K i₀) (n : ℕ) : K (next^[n] i₀) ⊆ J j₀ ↔ q ∣ n := by
  have h1 : (fc c)^[n] 0 ∈ K (next^[n] i₀) := by rw [← H.image_iterate]; exact mem_image_of_mem _ h0
  have h2 : (fc c)^[n] 0 ∈ J (nextJ^[n] j₀) := by rw [← HJ.image_iterate]; exact mem_image_of_mem _ h0J
  have huniq : ∀ {a b : Fin q}, ∀ z ∈ J a, z ∈ J b → a = b := fun {a b} z ha hb => by
    by_contra hab; exact disjoint_left.1 (HJ.disj a b hab) ha hb
  have h3 : nextJ^[n] j₀ = j₀ ↔ q ∣ n := by
    rw [show (nextJ^[n] j₀ = j₀) ↔ nextJ^[n] j₀ = nextJ^[0] j₀ from Iff.rfl, iterate_eq_iff horbJ, Nat.modEq_zero_iff_dvd]
  rw [← h3]
  constructor
  · exact fun h => huniq _ h2 (h h1)
  · intro h
    obtain ⟨j, hj⟩ := hKJ (next^[n] i₀)
    rw [h] at h2
    rwa [huniq _ (hj h1) h2] at hj

/-- **A primitive level inside a bush.** The bushes of the period `q p` in the bush of `0` of the period `q`, as a `Nest` in a coordinate `φ` of a disc `W` in the range of a quadratic-like restriction of the return map. -/
theorem PrimCycle.exists_inner_nest {c : ℂ} {q p : ℕ} {J : Fin q → Set ℂ} {nextJ : Fin q → Fin q} {K : Fin (q * p) → Set ℂ} {next : Fin (q * p) → Fin (q * p)} (h1q : 1 ≤ q) (h3p : 3 ≤ p) (HJ : PrimCycle (Homeomorph.refl ℂ) c J nextJ) (H : PrimCycle (Homeomorph.refl ℂ) c K next) (horbJ : ∀ i j, ∃ n, nextJ^[n] i = j) (horb : ∀ i j, ∃ n, next^[n] i = j)
    (hKJ : ∀ i, ∃ j, K i ⊆ J j) {j₀ : Fin q} {i₀ : Fin (q * p)} (h0J : (0 : ℂ) ∈ J j₀) (h0 : (0 : ℂ) ∈ K i₀) (F : QuadraticLike) (hF : F.toFun = (fc c)^[q]) (hJF : J j₀ ⊆ F.dom) (hne : F.cod ≠ univ) {C : Set ℂ} (hC : IsCompact C) (hCc : C ⊆ F.cod) :
    ∃ (W : Set ℂ) (φ : ℂ → ℂ) (ω : ℂ ≃ₜ ℂ), IsOpen W ∧ IsPreconnected W ∧ W ⊆ F.cod ∧ C ⊆ W ∧ (∀ a : Fin p, K (next^[q * a] i₀) ⊆ W) ∧ IsConformalOntoDisc W φ ∧ Nest ω 0 (ball 0 1) (sphere 0 1) (fun a : Fin p => φ '' K (next^[q * a] i₀)) (cycNext (by omega)) := by
  have hp : 0 < p := by omega
  have hd : deriv F.toFun 0 = 0 := by rw [hF]; exact deriv_iterate_zero h1q
  have hsub : ∀ a : ℕ, K (next^[q * a] i₀) ⊆ J j₀ := fun a => (HJ.subset_iff H horbJ hKJ h0J h0 _).2 (dvd_mul_right _ _)
  have hi₀ : K i₀ ⊆ F.dom := (hsub 0).trans hJF
  have hnext : ∀ a : Fin p, next^[q * (cycNext hp a : Fin p)] i₀ = next^[q] (next^[q * a] i₀) := fun a => by
    rw [← Function.iterate_add_apply, iterate_eq_iff horb]
    have h1 : (cycNext hp a : ℕ) ≡ a + 1 [MOD p] := Nat.mod_modEq _ _
    have h2 := h1.mul_left' q
    rwa [mul_add, mul_one, add_comm] at h2
  have hval : F.toFun 0 ∈ K (next^[q] i₀) := by rw [hF, ← H.image_iterate]; exact mem_image_of_mem _ h0
  refine exists_nest F hne (hi₀ h0) hd h3p (K := fun a : Fin p => K (next^[q * a] i₀)) (fun a => H.compact _) (fun a => H.conn _) (fun a => H.full _) (fun a => H.nontrivial _) (fun a b hab => H.disj _ _ fun h => hab ?_) (fun a => (hsub a).trans hJF) (fun a => ?_) ?_ (fun a ha z hz hzK => ?_) (cycNext_orb hp) hC hCc
  · rw [iterate_eq_iff horb] at h
    have h1 := Nat.ModEq.mul_left_cancel' (by omega : q ≠ 0) h
    exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h1)
  · show F.toFun '' K _ = K (next^[q * (cycNext hp a : Fin p)] i₀)
    rw [hF, H.image_iterate, hnext]
  · refine mem_iUnion.2 ⟨⟨1, by omega⟩, ?_⟩
    show F.toFun 0 ∈ K (next^[q * 1] i₀)
    rwa [mul_one]
  · -- the bush before the critical value is the one of `0`
    replace ha : F.toFun 0 ∈ K (next^[q * (cycNext hp a : Fin p)] i₀) := ha
    replace hzK : F.toFun z ∈ K (next^[q * (cycNext hp a : Fin p)] i₀) := hzK
    have h1 : next^[q * (cycNext hp a : Fin p)] i₀ = next^[q] i₀ := by
      by_contra hno; exact disjoint_left.1 (H.disj _ _ hno) ha hval
    have h2 : next^[q * a] i₀ = i₀ := by
      rw [hnext, ← Function.iterate_add_apply, iterate_eq_iff horb] at h1
      have h3 : q * (a : ℕ) ≡ 0 [MOD q * p] := Nat.ModEq.add_left_cancel' q (by simpa using h1)
      exact (iterate_eq_iff horb i₀ _ 0).2 h3
    show z ∈ K (next^[q * a] i₀)
    rw [h2]
    exact H.iterate_crit h0 h1q hF hd hi₀ hz (h1 ▸ hzK)

/-- **The annular width at a primitive level inside a bush.** -/
theorem PrimCycle.width_inside : ∃ A : ℝ, 0 < A ∧ ∀ p : ℕ, 3 ≤ p → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q m : ℕ), 3 ≤ q → m = q * p → ∀ (c : ℂ) (J : Fin q → Set ℂ) (nextJ : Fin q → Fin q) (K : Fin m → Set ℂ) (next : Fin m → Fin m), c ∈ MandelbrotSet →
    PrimCycle (Homeomorph.refl ℂ) c J nextJ → PrimCycle (Homeomorph.refl ℂ) c K next → (∀ i j, ∃ n, nextJ^[n] i = j) → (∀ i j, ∃ n, next^[n] i = j) → (∀ j, J j ⊆ MLC.Quadratic.K c) → (∀ i, ∃ j, K i ⊆ J j) →
    ∀ j₀ i₀, (0 : ℂ) ∈ J j₀ → (0 : ℂ) ∈ K i₀ → ∀ g g', AnnGen (surface c J 1) (J j₀) g → AnnGen (surface c K 1) (K i₀) g' → Real.log g' ≤ A / p * Real.log g + C := by
  obtain ⟨A₁, hA₁, hret⟩ := PrimCycle.exists_return
  obtain ⟨A₂, hA₂, hann⟩ := Nest.annular_le
  refine ⟨A₂ * A₁, by positivity, fun p h3p => ?_⟩
  obtain ⟨C, hC, hann⟩ := hann p h3p
  refine ⟨A₂ / p + C, by positivity, fun q m h3q hm c J nextJ K next hc HJ H horbJ horb hJK hKJ j₀ i₀ h0J h0 g g' hg hg' => ?_⟩
  subst hm
  have hp : 0 < p := by omega
  have hs : ∀ {n : ℕ} {B : Fin n → Set ℂ}, (∀ i, B i ⊆ MLC.Quadratic.K c) → ∀ i, B i ⊆ {z | green_function c z < 1} := fun hB i z hz => by show green_function c z < 1; rw [(green_function_eq_zero_iff_mem_K c z).2 (hB i hz)]; exact one_pos
  have hKK : ∀ i, K i ⊆ MLC.Quadratic.K c := fun i => by obtain ⟨j, hj⟩ := hKJ i; exact hj.trans (hJK j)
  -- the disc around the outer bush
  obtain ⟨P₁, g₁, r1, r2, r3, F, F1, F2, -, F4, F5, F6⟩ := hret q h3q c J nextJ HJ hc hJK horbJ j₀ h0J
  obtain ⟨_, _, HDJ⟩ := holedDomain_green hc h3q HJ.compact HJ.conn HJ.full HJ.nontrivial HJ.disj one_pos (hs hJK)
  have hgg : g₁ = g := AnnGen.unique ⟨P₁, r3, r1, r2⟩ hg HDJ.isOpen HDJ.connY
  subst hgg
  have hlog : 0 < Real.log g₁ := Real.log_pos hg.one_lt
  have hX : cap (J j₀) F.cod < ENNReal.ofReal (A₁ * Real.log g₁ + 1) := F6.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _))
  obtain ⟨h₀, t1, t2, t3⟩ := exists_test_of_cap_lt hX
  have hne : F.cod ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ (isBounded_sublevel (c := c) 1).subset F4)
  -- the inner level in round coordinates
  obtain ⟨W, φ, ω, w1, w2, w3, w4, w5, w6, N⟩ := HJ.exists_inner_nest (by omega) h3p H horbJ horb hKJ h0J h0 F F1 F2 hne t1.compact.isCompact t1.sub
  obtain ⟨Ψ, hI⟩ := exists_iso_ball w1 w6
  have hsub : ∀ a : ℕ, K (next^[q * a] i₀) ⊆ J j₀ := fun a => (HJ.subset_iff H horbJ hKJ h0J h0 _).2 (dvd_mul_right _ _)
  have hcap : cap (⋃ a : Fin p, φ '' K (next^[q * a] i₀)) (ball 0 1) < ENNReal.ofReal (A₁ * Real.log g₁ + 1) := by
    rw [← image_iUnion]
    refine (cap_image_le hI (iUnion_subset w5) ⟨t1.smooth, t1.compact, w4, t1.nonneg, t1.le_one⟩ fun z hz => ?_).trans_lt t3
    obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    exact t2 z (hsub a ha)
  obtain ⟨g₂, hg₂⟩ := N.exists_annGen ⟨0, hp⟩
  have h1 := hann ω 0 _ _ _ _ N _ hcap ⟨0, hp⟩ g₂ hg₂
  -- the comparison
  obtain ⟨_, _, HD⟩ := holedDomain_green hc (by nlinarith : 3 ≤ q * p) H.compact H.conn H.full H.nontrivial H.disj one_pos (hs hKK)
  have h2 : g' ≤ g₂ := by
    refine AnnGen.le_of_conformal (A := K i₀) (Y := surface c K 1) (Y' := tsurf ω 0 (ball 0 1) (fun a : Fin p => φ '' K (next^[q * a] i₀)) 0) hI (H.compact i₀) (H.nonempty i₀) (w5 ⟨0, hp⟩) HD.isOpen HD.connY (fun z hz => hz.1) (fun w hw => ?_) hg₂ hg'
    have hwB : w ∈ ball (0 : ℂ) 1 := hw.1
    have hwW := hI.maps' hwB
    refine ⟨F4 (w3 hwW), fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨n, rfl⟩ := horb i₀ i
    obtain ⟨j, hj⟩ := hKJ (next^[n] i₀)
    have hjj : j = j₀ := by
      by_contra hno
      exact disjoint_left.1 (F5 j hno) (hj hi) (w3 hwW)
    subst hjj
    obtain ⟨a, rfl⟩ := (HJ.subset_iff H horbJ hKJ h0J h0 n).1 hj
    have h3 : next^[q * a] i₀ = next^[q * (a % p)] i₀ := (iterate_eq_iff horb _ _ _).2 ((Nat.mod_modEq a p).symm.mul_left' q)
    refine hw.2 (mem_iUnion.2 ⟨⟨a % p, Nat.mod_lt _ hp⟩, Ψ w, ?_, hI.right w hwB⟩)
    show Ψ w ∈ K (next^[q * (a % p)] i₀)
    rwa [← h3]
  have h3 : Real.log g' ≤ Real.log g₂ := Real.log_le_log (by linarith [hg'.one_lt]) h2
  refine (h3.trans h1).trans (le_of_eq ?_)
  ring

end

end MLC.Waves

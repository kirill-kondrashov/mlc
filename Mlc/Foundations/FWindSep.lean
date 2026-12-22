import Mlc.Foundations.FWindHolo
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Separation of the plane by compact sets: Eilenberg's criterion and Janiszewski's theorem

For a compact set `K ⊂ ℂ` and points `x, y ∉ K`:

* `mem_connectedComponentIn_iff_exists_log` (**Eilenberg's criterion**, Borsuk–Eilenberg):
  `x` and `y` lie in the same component of `ℂ ∖ K` if and only if the function
  `z ↦ (z - x)/(z - y)` has a continuous logarithm on `K`
  (Newman, *Elements of the topology of plane sets of points*, Ch. V; Pommerenke, *Boundary
  behaviour of conformal maps*, §1.1);
* `arc_not_separates`, `isConnected_compl_arc`: **arcs do not separate the plane**;
* `janiszewski` (**Janiszewski's theorem**): if `A, B` are compact, `A ∩ B` is (pre)connected,
  and neither `A` nor `B` separates `x` from `y`, then `A ∪ B` does not separate `x` from `y`.

Proof of the criterion. (⇒) A path from `x` to `y` in `ℂ ∖ K` gives a homotopy on `K` from `1`
to `(z - x)/(z - y)` in `ℂ ∖ {0}`, which lifts through `exp` (homotopy lifting). (⇐) If the
component `C` of `x` is bounded and misses `y`, extend the logarithm `L` to `ℂ` (Tietze) and put
`Φ = (z - x)/(z - y) · e^{-L}` on `C̄`, `Φ = 1` outside `C`. `Φ` is continuous, vanishes only at
`x`; its winding along small circles around `x` is `1`, along large circles `0`, a contradiction
with homotopy invariance. If the component of `x` is unbounded, the component of `y` is bounded
(spheres around `0` of large radius are connected) and the roles are exchanged.
-/

open Complex Set Topology Metric
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- Homotopy lifting through `exp`: a nonvanishing homotopy `H : I × A → ℂ` starting at
`H (0, ·) = 1` has a continuous logarithm. -/
theorem exists_log_of_homotopy_one {A : Type*} [TopologicalSpace A] (H : C(𝕀 × A, ℂ))
    (hH : ∀ x, H x ≠ 0) (h0 : ∀ a, H (0, a) = 1) : ∃ L : C(𝕀 × A, ℂ), ∀ x, exp (L x) = H x := by
  let H' : C(𝕀 × A, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨H x, hH x⟩, by fun_prop⟩
  have H0 : ∀ a, H' (0, a) = expPunctured ((ContinuousMap.const A (0 : ℂ)) a) := fun a =>
    Subtype.ext (by simp [H', expPunctured, h0 a])
  refine ⟨isCoveringMap_exp.liftHomotopy H' _ H0, fun x => ?_⟩
  exact congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts H' _ H0) x)

/-- The closure of a component of the complement of a closed set `K` lies in the component and
`K`. -/
theorem closure_connectedComponentIn_compl_subset {K : Set ℂ} (hK : IsClosed K) (x : ℂ) :
    closure (connectedComponentIn Kᶜ x) ⊆ connectedComponentIn Kᶜ x ∪ K := by
  intro z hz
  by_cases hzK : z ∈ K
  · exact Or.inr hzK
  left
  have hopen : IsOpen (connectedComponentIn Kᶜ z) := hK.isOpen_compl.connectedComponentIn
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz _ hopen (mem_connectedComponentIn hzK)
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
  exact mem_connectedComponentIn hzK

theorem norm_circleLoop_zero_one (t : 𝕀) : ‖circleLoop 0 1 1 t‖ = 1 := by
  simpa using norm_circleLoop_sub 0 1 1 t

/-- The core of the (⇐) direction: if the component `C` of `x` in `ℂ ∖ K` is bounded and does
not contain `y`, then `(z - x)/(z - y)` has no continuous logarithm on `K`. -/
theorem not_exists_log_of_isBounded {K : Set ℂ} (hK : IsCompact K) {x y : ℂ} (hx : x ∉ K)
    (hy : y ∉ K) (hb : Bornology.IsBounded (connectedComponentIn Kᶜ x))
    (hxy : y ∉ connectedComponentIn Kᶜ x) :
    ¬ ∃ L : C(K, ℂ), ∀ z : K, exp (L z) = (z - x) / (z - y) := by
  rintro ⟨L, hL⟩
  set C := connectedComponentIn Kᶜ x with hC
  have hCo : IsOpen C := hK.isClosed.isOpen_compl.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hcl := closure_connectedComponentIn_compl_subset hK.isClosed x
  have hycl : y ∉ closure C := fun h => (hcl h).elim hxy hy
  obtain ⟨Lt, hLt⟩ := ContinuousMap.exists_restrict_eq hK.isClosed L
  have hLtK : ∀ z (hz : z ∈ K), Lt z = L ⟨z, hz⟩ := fun z hz => by
    rw [← hLt]; rfl
  let g : ℂ → ℂ := fun z => (z - x) / (z - y) * exp (-Lt z)
  have hg_cont : ContinuousOn g (closure C) := by
    have hxz : ContinuousOn (fun z : ℂ => z - x) (closure C) :=
      (continuous_id.sub continuous_const).continuousOn
    have hyz : ContinuousOn (fun z : ℂ => z - y) (closure C) :=
      (continuous_id.sub continuous_const).continuousOn
    have hdiv0 := ContinuousOn.div hxz hyz
      (fun z hz => sub_ne_zero.mpr (by rintro rfl; exact hycl hz))
    have hdiv : ContinuousOn (fun z : ℂ => (z - x) / (z - y)) (closure C) := hdiv0
    have hexp : ContinuousOn (fun z : ℂ => exp (-Lt z)) (closure C) :=
      (Complex.continuous_exp.comp Lt.continuous.neg).continuousOn
    exact hdiv.mul hexp
  have hgK : ∀ z ∈ K, g z = 1 := fun z hz => by
    simp only [g, hLtK z hz, ← hL ⟨z, hz⟩, ← exp_add, add_neg_cancel, exp_zero]
  classical
  let Φ : ℂ → ℂ := fun z => if z ∈ C then g z else 1
  have hΦ_cont : Continuous Φ := by
    rw [← continuousOn_univ]
    have hU : closure C ∪ Cᶜ = univ := by
      rw [eq_univ_iff_forall]; intro z
      by_cases h : z ∈ C
      · exact Or.inl (subset_closure h)
      · exact Or.inr h
    rw [← hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closure hCo.isClosed_compl
    · refine hg_cont.congr (fun z hz => ?_)
      by_cases h : z ∈ C
      · simp [Φ, h]
      · simp only [Φ, ite_eq_right h]
        exact (hgK z ((hcl hz).resolve_left h)).symm
    · exact (continuousOn_const (c := (1 : ℂ))).congr (fun z hz => by
        show Φ z = 1
        simp only [Φ, ite_eq_right (show z ∉ C from hz)])
  have hΦ0 : ∀ z, Φ z = 0 → z = x := fun z hz => by
    by_cases h : z ∈ C
    · simp only [Φ, ite_eq_left h, g, mul_eq_zero, exp_ne_zero, or_false, div_eq_zero_iff,
        sub_eq_zero] at hz
      rcases hz with hz | hz
      · exact hz
      · exact absurd (hz ▸ h) hxy
    · simp [Φ, h] at hz
  -- radii
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hCo x hxC
  set r := r₀ / 2 with hr
  have hrpos : 0 < r := by positivity
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  set R := |M| + ‖x‖ + r + 1 with hR
  have hrR : r < R := by have := abs_nonneg M; have := norm_nonneg x; linarith
  -- the homotopy of circles from radius `r` to radius `R`
  let ρ : 𝕀 → ℝ := fun s => r + s * (R - r)
  have hρ : ∀ s, r ≤ ρ s := fun s => by
    have := s.2.1; simp only [ρ]; nlinarith
  let H : C(𝕀 × 𝕀, ℂ) := ⟨fun p => Φ (x + (ρ p.2 : ℂ) * (circleLoop 0 1 1 p.1)), by
    simp only [ρ]; fun_prop⟩
  have hH : ∀ p, H p ≠ 0 := fun p h => by
    have := hΦ0 _ h
    have h2 : (ρ p.2 : ℂ) * circleLoop 0 1 1 p.1 = 0 := by linear_combination this
    rw [mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · have : ρ p.2 = 0 := by exact_mod_cast h2
      linarith [hρ p.2]
    · have := norm_circleLoop_sub 0 1 1 p.1; rw [h2] at this; norm_num at this
  have hcirc : ∀ (ρ' : ℝ) t, x + (ρ' : ℂ) * circleLoop 0 1 1 t = circleLoop x ρ' 1 t := by
    intro ρ' t; simp [circleLoop_apply]
  have w := windingNumber_eq_of_homotopy H hH (fun s => by
      simp [H, circleLoop_zero, circleLoop_one])
    (γ₀ := ⟨fun t => Φ (circleLoop x r 1 t), by fun_prop⟩)
    (γ₁ := ContinuousMap.const 𝕀 1)
    (fun t => by simp only [H, ρ, ContinuousMap.coe_mk]; rw [hcirc]; simp)
    (fun t => by
      have hρ1 : ρ 1 = R := by simp [ρ]
      have hnot : x + (R : ℂ) * circleLoop 0 1 1 t ∉ C := by
        intro hc
        have h1 := hM hc
        rw [mem_closedBall, dist_zero_right] at h1
        have h2 := norm_sub_le (x + (R : ℂ) * circleLoop 0 1 1 t) x
        rw [add_sub_cancel_left, norm_mul, norm_circleLoop_zero_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith), mul_one] at h2
        have := le_abs_self M
        linarith
      show (1 : ℂ) = Φ (x + ((ρ 1 : ℝ) : ℂ) * circleLoop 0 1 1 t)
      rw [hρ1]
      simp only [Φ, ite_eq_right hnot])
  rw [windingNumber_const] at w
  -- the winding along the small circle is `1`
  have hsmall : ∀ z ∈ closedBall x r, z ∈ C := fun z hz =>
    hball (closedBall_subset_ball (by linarith) hz)
  have hyr : ∀ z ∈ closedBall x r, z - y ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h; exact hxy (h ▸ hsmall z hz)
  have hgc0 := ContinuousOn.div (f := fun z : ℂ => exp (-Lt z)) (g := fun z : ℂ => z - y)
    (Complex.continuous_exp.comp Lt.continuous.neg).continuousOn
    (continuous_id.sub continuous_const).continuousOn hyr
  have hgc : ContinuousOn (fun z : ℂ => exp (-Lt z) / (z - y)) (closedBall x r) := hgc0
  have h1 := windingNumber_of_factor hrpos {x} (fun _ => 1) (by simp [hrpos])
    (g := fun z => exp (-Lt z) / (z - y)) hgc
    (fun z hz => div_ne_zero (exp_ne_zero _) (hyr z hz))
    ⟨fun t => Φ (circleLoop x r 1 t), by fun_prop⟩
    (fun t => by
      have hm : circleLoop x r 1 t ∈ C := hsmall _ (by
        rw [mem_closedBall, dist_eq_norm, norm_circleLoop_sub, abs_of_pos hrpos])
      simp only [ContinuousMap.coe_mk, Φ, ite_eq_left hm, g, Finset.prod_singleton, pow_one]
      ring)
  rw [w] at h1
  simp at h1

/-- Two points outside a large ball can be joined in the complement of the ball. -/
theorem mem_connectedComponentIn_of_norm_gt {K : Set ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : K ⊆ closedBall 0 M)
    {z w : ℂ} (hz : M < ‖z‖) (hw : M < ‖w‖) : w ∈ connectedComponentIn Kᶜ z := by
  have hzK : z ∈ Kᶜ := fun h => by have := hM h; simp at this; linarith
  have h2 : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt hM0 hz
  -- the point of the sphere of radius `‖w‖` in the direction of `z`
  set z' : ℂ := ((‖w‖ / ‖z‖ : ℝ) : ℂ) * z with hz'
  have hz'n : ‖z'‖ = ‖w‖ := by
    rw [hz', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel₀ _ hzpos.ne']
  have hseg : segment ℝ z z' ⊆ Kᶜ := by
    intro u hu hK
    have := hM hK
    rw [mem_closedBall, dist_zero_right] at this
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
    have e : (a : ℂ) * z + b * (((‖w‖ / ‖z‖ : ℝ) : ℂ) * z) =
        ((a + b * (‖w‖ / ‖z‖) : ℝ) : ℂ) * z := by push_cast; ring
    have hn : ‖a • z + b • z'‖ = a * ‖z‖ + b * ‖w‖ := by
      rw [Complex.real_smul, Complex.real_smul, hz', e, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, mul_assoc,
        div_mul_cancel₀ _ hzpos.ne']
    have hpos : 0 < a * (‖z‖ - M) + b * (‖w‖ - M) := by
      rcases ha.eq_or_lt with h | h
      · have hb1 : b = 1 := by linarith
        subst hb1; rw [← h]; linarith
      · have := mul_pos h (show 0 < ‖z‖ - M by linarith)
        have := mul_nonneg hb (show 0 ≤ ‖w‖ - M by linarith)
        linarith
    have : M < a * ‖z‖ + b * ‖w‖ := by nlinarith
    linarith
  have hsph : sphere (0 : ℂ) ‖w‖ ⊆ Kᶜ := fun u hu hK => by
    have := hM hK
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_sphere, dist_zero_right] at hu
    linarith
  have h1 : segment ℝ z z' ⊆ connectedComponentIn Kᶜ z :=
    (convex_segment z z').isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ z z')
      hseg
  have hz'C : z' ∈ connectedComponentIn Kᶜ z := h1 (right_mem_segment ℝ z z')
  have h3 : sphere (0 : ℂ) ‖w‖ ⊆ connectedComponentIn Kᶜ z' :=
    (isConnected_sphere h2 0 (norm_nonneg w)).isPreconnected.subset_connectedComponentIn
      (by rw [mem_sphere, dist_zero_right, hz'n]) hsph
  rw [connectedComponentIn_eq hz'C]
  exact h3 (by rw [mem_sphere, dist_zero_right])

/-- **Eilenberg's criterion**: for a compact `K ⊂ ℂ` and `x, y ∉ K`, the points `x` and `y` lie
in the same component of `ℂ ∖ K` if and only if `z ↦ (z - x)/(z - y)` has a continuous logarithm
on `K`. -/
theorem mem_connectedComponentIn_iff_exists_log {K : Set ℂ} (hK : IsCompact K) {x y : ℂ}
    (hx : x ∉ K) (hy : y ∉ K) :
    y ∈ connectedComponentIn Kᶜ x ↔ ∃ L : C(K, ℂ), ∀ z : K, exp (L z) = (z - x) / (z - y) := by
  constructor
  · intro hxy
    have hCo : IsOpen (connectedComponentIn Kᶜ x) := hK.isClosed.isOpen_compl.connectedComponentIn
    have hpc : IsPathConnected (connectedComponentIn Kᶜ x) :=
      (hCo.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr hx)
    have hj := hpc.joinedIn x (mem_connectedComponentIn hx) y hxy
    let p := hj.somePath
    have hp : ∀ t, p t ∉ K := fun t =>
      connectedComponentIn_subset _ _ (hj.somePath_mem t)
    have hne : ∀ (z : K) (w : ℂ), w ∉ K → (z : ℂ) - w ≠ 0 := fun z w hw h => by
      rw [sub_eq_zero] at h; exact hw (h ▸ z.2)
    let H : C(𝕀 × K, ℂ) := ⟨fun q => ((q.2 : ℂ) - p (unitInterval.symm q.1)) / ((q.2 : ℂ) - y),
      ((continuous_subtype_val.comp continuous_snd).sub
        (p.continuous.comp (unitInterval.continuous_symm.comp continuous_fst))).div
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
        (fun q => hne _ _ hy)⟩
    obtain ⟨L, hL⟩ := exists_log_of_homotopy_one H
      (fun q => div_ne_zero (hne _ _ (hp _)) (hne _ _ hy))
      (fun z => by
        simp only [H, ContinuousMap.coe_mk, unitInterval.symm_zero, Path.target]
        exact div_self (hne _ _ hy))
    refine ⟨⟨fun z => L (1, z), by fun_prop⟩, fun z => ?_⟩
    simp only [ContinuousMap.coe_mk, hL, H, unitInterval.symm_one, Path.source]
  · intro hlog
    by_contra hxy
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
    by_cases hb : Bornology.IsBounded (connectedComponentIn Kᶜ x)
    · exact not_exists_log_of_isBounded hK hx hy hb hxy hlog
    -- the component of `x` is unbounded, so the component of `y` is bounded
    have hyx : x ∉ connectedComponentIn Kᶜ y := fun h => by
      apply hxy
      rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn hy
    have hb' : Bornology.IsBounded (connectedComponentIn Kᶜ y) := by
      by_contra hb'
      obtain ⟨z, hz, hzM⟩ : ∃ z ∈ connectedComponentIn Kᶜ x, |M| < ‖z‖ := by
        by_contra h; push Not at h
        exact hb (isBounded_iff_forall_norm_le.mpr ⟨_, h⟩)
      obtain ⟨w, hw, hwM⟩ : ∃ w ∈ connectedComponentIn Kᶜ y, |M| < ‖w‖ := by
        by_contra h; push Not at h
        exact hb' (isBounded_iff_forall_norm_le.mpr ⟨_, h⟩)
      have hM' : K ⊆ closedBall 0 |M| := hM.trans (closedBall_subset_closedBall (le_abs_self M))
      have hzw := mem_connectedComponentIn_of_norm_gt (abs_nonneg M) hM' hzM hwM
      have e1 := connectedComponentIn_eq hz
      have e2 := connectedComponentIn_eq hw
      have e3 := connectedComponentIn_eq hzw
      exact hyx (by rw [e2, ← e3, ← e1]; exact mem_connectedComponentIn hx)
    obtain ⟨L, hL⟩ := hlog
    refine not_exists_log_of_isBounded hK hy hx hb' hyx ⟨-L, fun z => ?_⟩
    have hzx : (z : ℂ) - x ≠ 0 := fun h => hx (sub_eq_zero.mp h ▸ z.2)
    have hzy : (z : ℂ) - y ≠ 0 := fun h => hy (sub_eq_zero.mp h ▸ z.2)
    simp only [ContinuousMap.neg_apply, exp_neg, hL z, inv_div]

/-- **Janiszewski's theorem**: if `A` and `B` are compact subsets of the plane with preconnected
intersection and neither separates `x` from `y`, then `A ∪ B` does not separate `x` from `y`. -/
theorem janiszewski {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : IsPreconnected (A ∩ B)) {x y : ℂ} (hxA : x ∉ A) (hxB : x ∉ B) (hyA : y ∉ A)
    (hyB : y ∉ B) (hA' : y ∈ connectedComponentIn Aᶜ x) (hB' : y ∈ connectedComponentIn Bᶜ x) :
    y ∈ connectedComponentIn (A ∪ B)ᶜ x := by
  classical
  obtain ⟨LA, hLA⟩ := (mem_connectedComponentIn_iff_exists_log hA hxA hyA).mp hA'
  obtain ⟨LB, hLB⟩ := (mem_connectedComponentIn_iff_exists_log hB hxB hyB).mp hB'
  have : PreconnectedSpace (A ∩ B : Set ℂ) := isPreconnected_iff_preconnectedSpace.mp hAB
  obtain ⟨n, hn⟩ := continuous_log_unique (X := (A ∩ B : Set ℂ))
    (L₁ := fun z => LA ⟨z, z.2.1⟩) (L₂ := fun z => LB ⟨z, z.2.2⟩) (by fun_prop) (by fun_prop)
    (fun z => by rw [hLA, hLB])
  let ℓ : ℂ → ℂ := fun z =>
    if h : z ∈ A then LA ⟨z, h⟩ else if h' : z ∈ B then LB ⟨z, h'⟩ + n * (2 * π * I) else 0
  have hℓA : ContinuousOn ℓ A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict ℓ = LA := by
      funext z; simp [ℓ, Set.domRestrict_apply, z.2]
    rw [this]; exact LA.continuous
  have hℓB : ContinuousOn ℓ B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict ℓ = fun z => LB z + n * (2 * π * I) := by
      funext z
      simp only [Set.domRestrict_apply, ℓ]
      by_cases h : (z : ℂ) ∈ A
      · rw [dite_eq_left h]; exact hn ⟨z, h, z.2⟩
      · rw [dite_eq_right h, dite_eq_left z.2]
    rw [this]; fun_prop
  have hℓ := hℓA.union_of_isClosed hℓB hA.isClosed hB.isClosed
  rw [continuousOn_iff_continuous_domRestrict] at hℓ
  rw [mem_connectedComponentIn_iff_exists_log (hA.union hB) (by simp [hxA, hxB])
    (by simp [hyA, hyB])]
  refine ⟨⟨_, hℓ⟩, fun z => ?_⟩
  simp only [ContinuousMap.coe_mk, Set.domRestrict_apply, ℓ]
  by_cases h : (z : ℂ) ∈ A
  · rw [dite_eq_left h]; exact hLA ⟨z, h⟩
  · have hzB : (z : ℂ) ∈ B := z.2.resolve_left h
    rw [dite_eq_right h, dite_eq_left hzB, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    exact hLB ⟨z, hzB⟩

/-- **Arcs do not separate the plane**: if `γ : [0,1] → ℂ` is continuous and injective, any two
points off the arc `range γ` lie in the same component of its complement. -/
theorem arc_not_separates (γ : C(𝕀, ℂ)) (hγ : Function.Injective γ) {x y : ℂ}
    (hx : x ∉ range γ) (hy : y ∉ range γ) : y ∈ connectedComponentIn (range γ)ᶜ x := by
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  rw [mem_connectedComponentIn_iff_exists_log hK hx hy]
  have hne : ∀ (t : 𝕀) (w : ℂ), w ∉ range γ → γ t - w ≠ 0 := fun t w hw h =>
    hw ⟨t, sub_eq_zero.mp h⟩
  obtain ⟨Λ, hΛ⟩ := exists_continuous_log
    ⟨fun t => (γ t - x) / (γ t - y), by
      exact (γ.continuous.sub continuous_const).div (γ.continuous.sub continuous_const)
        (fun t => hne t y hy)⟩
    (fun t => div_ne_zero (hne t x hx) (hne t y hy))
  have he : Topology.IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  let φ := he.toHomeomorph
  refine ⟨⟨fun z => Λ (φ.symm z), by fun_prop⟩, fun z => ?_⟩
  have hz : (z : ℂ) = γ (φ.symm z) := by
    have := congrArg Subtype.val (φ.apply_symm_apply z)
    rw [← this]; rfl
  simp only [ContinuousMap.coe_mk]
  rw [hΛ]
  simp only [ContinuousMap.coe_mk]
  rw [← hz]

/-- The complement of an arc in the plane is connected. -/
theorem isConnected_compl_arc (γ : C(𝕀, ℂ)) (hγ : Function.Injective γ) :
    IsConnected (range γ)ᶜ := by
  obtain ⟨M, hM⟩ := (isCompact_range γ.continuous).isBounded.subset_closedBall 0
  have hx : ((|M| + 1 : ℝ) : ℂ) ∉ range γ := fun h => by
    have := hM h
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at this
    linarith [le_abs_self M]
  have heq : (range γ)ᶜ = connectedComponentIn (range γ)ᶜ ((|M| + 1 : ℝ) : ℂ) :=
    Subset.antisymm (fun y hy => arc_not_separates γ hγ hx hy) (connectedComponentIn_subset _ _)
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr hx

end MLC.Foundations.Wind

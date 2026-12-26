import Mlc.Research.YoccozPoint
import Mlc.Research.YoccozInner
import Mlc.Research.YoccozSum
import Mlc.Research.RepellingRays

/-!
# Lemma T at the parameters that are not renormalizable (the theorem of Yoccoz in the parameter plane)

Let `c ∈ M`, let `α` be a repelling fixed point of `f_c` at which the rays of one cycle of doubling land, at least two, and consider the puzzle of these rays.

**`nonempty_parameterRealization_of_yoccoz`**: Lemma T holds at `c` if

1. the critical point is in all the domains (the critical orbit does not fall on `α`),
2. no `z_j = f^j(0)`, `j ≥ 1`, is in all the pieces `P_n(0)`,
3. the critical orbit is not trapped (`CriticalTrapped`): infinitely many critical rings are genuine annuli.

Classically 1 and 2 say that `c` is not renormalizable, that all cycles are repelling, and that the critical orbit does not fall on `α`. That 1 and 2 imply
that all cycles are repelling is proved in `CyclesRepelling.lean`; the rest of this translation is not proved. The third hypothesis is an extra condition: it
can fail at a parameter that is not renormalizable, if the critical point is not recurrent (`docs/plans/preperiodic_rays.md`, section 2). `AlphaPuzzle.lean`
proves the theorem without it.

* **`InnerFamily.nonempty_parameterRealization`**: the same for the puzzle of any `InnerFamily` of graphs.
* **`InnerFamily.nonempty_parameterRealization_of_divergent`**: in place of 2 and 3 it is enough that the sum of the inverse degrees over the `n` with an
  inner piece of depth `m` at `f^n(0)` is infinite, for some `m`.
* `InnerFamily.exists_nhd`: if `⋂ closure 𝒫_n = {c₀}`, the component of `c₀` in `M ∩ closure 𝒫_n` is a neighbourhood of `c₀` in `M`, and its other points are
  inner points or parameters whose critical orbit falls on a repelling cycle of the graph (good parameters, `RayAtValue.goodParam`).

This is section 7 of `docs/plans/yoccoz_theorem_proof.md`, the last step of `docs/plans/yoccoz_theorem.md`. The theorem is classical (Yoccoz; Hubbard,
*Local connectivity of Julia sets and bifurcation loci: three theorems of J.-C. Yoccoz* (1993), sections 13 and 14.3,
<https://pi.math.cornell.edu/~hubbard/Yoccoz.pdf>). The proof here uses no holomorphic motion and no quasiconformal map in the parameter plane; nor does
that of Hubbard, who estimates lengths and areas.
-/

open Complex Filter Topology Set Metric
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

variable {c c₀ : ℂ} {a ρ : ℝ} {p : ℕ}

lemma isClosed_component {S : Set ℂ} (hS : IsClosed S) (x : ℂ) : IsClosed (connectedComponentIn S x) := by
  by_cases hx : x ∈ S
  · rw [← closure_subset_iff_isClosed]
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) hS)
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

namespace InnerFamily

variable {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (H : InnerFamily W Γ Θ)
include H

/-- A parameter of `M` on the frontier of a parameter piece, in `W`, is good: its critical orbit falls on a repelling cycle, if the points of the graph in
`K` do so after `l` steps. -/
lemma falls_of_frontier {q l : ℕ}
    (hrep : ∀ x ∈ W, x ∈ MandelbrotSet → ∀ z ∈ Γ x, green_function x z = 0 → (fc x)^[q] ((fc x)^[l] z) = (fc x)^[l] z ∧ 1 < ‖deriv ((fc x)^[q]) ((fc x)^[l] z)‖)
    (hρ : 0 < ρ) {n : ℕ} (hcM : c ∈ MandelbrotSet) (hcW : c ∈ W)
    (hf : c ∈ frontier (famParaPiece Γ ρ W n c₀)) : c ∈ tailP (n + l) q ∧ GoodParam c := by
  have hG0 : ∀ z ∈ K c, green_function c z = 0 := fun z hz => (green_function_eq_zero_iff_mem_K c z).2 hz
  have hz : green_function c ((fc c)^[n] c) = 0 := by rw [PuzzleBase.green_iterate, hG0 c (critical_value_mem_K hcM), mul_zero]
  have hΓ : (fc c)^[n] c ∈ Γ c := by
    by_contra hΓ
    rw [(H.isOpen_famParaPiece (ρ := ρ) (c₀ := c₀) n).frontier_eq] at hf
    refine hf.2 (H.mem_famParaPiece_of_closure hf.1 ⟨hcW, ?_, hΓ⟩)
    show green_function c ((fc c)^[n] c) < ρ
    rw [hz]; exact hρ
  obtain ⟨hfix, hr⟩ := hrep c hcW hcM _ hΓ hz
  have e : (fc c)^[n + l] c = (fc c)^[l] ((fc c)^[n] c) := by rw [add_comm, Function.iterate_add_apply]
  obtain ⟨θ, k, HR⟩ := exists_rayAtValue_of_falls_repelling hfix hr e
  exact ⟨mem_tailP hfix e, HR.goodParam⟩

/-- **Small neighbourhoods in `M`.** -/
theorem exists_nhd {q l : ℕ} (hq : 1 ≤ q)
    (hrep : ∀ x ∈ W, x ∈ MandelbrotSet → ∀ z ∈ Γ x, green_function x z = 0 → (fc x)^[q] ((fc x)^[l] z) = (fc x)^[l] z ∧ 1 < ‖deriv ((fc x)^[q]) ((fc x)^[l] z)‖)
    (hout : ∃ y ∈ MandelbrotSet, y ∉ W) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) (hcW : c₀ ∈ W)
    (hcn : ∀ n, (c₀, c₀) ∈ famDom Γ ρ n) (hI : ⋂ n, closure (famParaPiece Γ ρ W n c₀) = {c₀}) {ε : ℝ} (hε : 0 < ε) :
    ∃ X ⊆ MandelbrotSet, c₀ ∈ X ∧ IsPreconnected X ∧ X ⊆ ball c₀ ε ∧ (∃ O, IsOpen O ∧ c₀ ∈ O ∧ O ∩ MandelbrotSet ⊆ X) ∧
      ∀ x ∈ X, GoodParam x ∨ ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ MandelbrotSet ⊆ X := by
  have hWo := H.isOpen
  obtain ⟨y, hyM, hyW⟩ := hout
  -- a small piece
  obtain ⟨n, hn⟩ : ∃ n, closure (famParaPiece Γ ρ W n c₀) ⊆ ball c₀ ε ∩ W := by
    refine exists_subset_nhds_of_isCompact (V := fun n => closure (famParaPiece Γ ρ W n c₀))
      (Antitone.directed_ge fun m n hmn => closure_mono (H.famParaPiece_anti hρ hmn)) (H.isCompact_closure_famParaPiece hρ)
      ((isOpen_ball.inter hWo).mem_nhdsSet.2 ?_)
    rw [hI]; exact singleton_subset_iff.2 ⟨mem_ball_self hε, hcW⟩
  set P := famParaPiece Γ ρ W n c₀ with hP
  have hPo : IsOpen P := H.isOpen_famParaPiece n
  have hcP : c₀ ∈ P := mem_connectedComponentIn ⟨hcW, hcn n⟩
  set L := MandelbrotSet ∩ closure P with hL
  have hLc : IsClosed L := isClosed_mandelbrot.inter isClosed_closure
  set X := connectedComponentIn L c₀ with hX
  have hcL : c₀ ∈ L := ⟨hc₀, subset_closure hcP⟩
  have hXL : X ⊆ L := connectedComponentIn_subset _ _
  -- finitely many points on the frontier
  set T : Set ℂ := L ∩ frontier P with hT
  have hTf : T.Finite := (finite_tailP (n + l) hq).subset fun x hx => (H.falls_of_frontier hrep hρ hx.1.1 (hn hx.1.2).2 hx.2).1
  -- every component meets the frontier
  have hmeet : ∀ z ∈ L, ∃ t ∈ T, t ∈ connectedComponentIn L z := fun z hz => by
    by_contra hno
    push Not at hno
    have h1 := subset_of_component_disjoint_frontier isCompact_mandelbrot isConnected_mandelbrot_set.isPreconnected hPo hz
      (disjoint_left.2 fun w hw hwf => hno w ⟨connectedComponentIn_subset _ _ hw, hwf⟩ hw)
    exact hyW (hn (subset_closure (h1 hyM))).2
  -- the inner points
  have hint : ∀ x ∈ X, x ∉ frontier P → ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ MandelbrotSet ⊆ X := fun x hx hxf => by
    set R : Set ℂ := ⋃ t ∈ T \ X, connectedComponentIn L t with hR
    have hRc : IsClosed R := (hTf.sdiff).isClosed_biUnion fun t _ => isClosed_component hLc t
    have hxP : x ∈ P := by
      by_contra h
      exact hxf (by rw [hPo.frontier_eq]; exact ⟨(hXL hx).2, h⟩)
    refine ⟨P ∩ Rᶜ, hPo.inter hRc.isOpen_compl, ⟨hxP, fun hxR => ?_⟩, ?_⟩
    · simp only [hR, mem_iUnion] at hxR
      obtain ⟨t, ⟨ht, htX⟩, hxt⟩ := hxR
      refine htX ?_
      rw [hX, connectedComponentIn_eq hx, ← connectedComponentIn_eq hxt]
      exact mem_connectedComponentIn ht.1
    · rintro z ⟨⟨hzP, hzR⟩, hzM⟩
      have hzL : z ∈ L := ⟨hzM, subset_closure hzP⟩
      obtain ⟨t, ht, htz⟩ := hmeet z hzL
      by_cases htX : t ∈ X
      · rw [hX, connectedComponentIn_eq htX, ← connectedComponentIn_eq htz]
        exact mem_connectedComponentIn hzL
      · refine (hzR (mem_biUnion (show t ∈ T \ X from ⟨ht, htX⟩) ?_)).elim
        rw [← connectedComponentIn_eq htz]
        exact mem_connectedComponentIn hzL
  have hcf : c₀ ∉ frontier P := fun h => by rw [hPo.frontier_eq] at h; exact h.2 hcP
  refine ⟨X, fun x hx => (hXL hx).1, mem_connectedComponentIn hcL, isPreconnected_connectedComponentIn, fun x hx => (hn (hXL hx).2).1,
    hint c₀ (mem_connectedComponentIn hcL) hcf, fun x hx => ?_⟩
  by_cases hxf : x ∈ frontier P
  · exact Or.inl (H.falls_of_frontier hrep hρ (hXL hx).1 (hn (hXL hx).2).2 hxf).2
  · exact Or.inr (hint x hx hxf)

/-- **Open connected neighbourhoods.** -/
theorem exists_open_connected {q l : ℕ} (hq : 1 ≤ q)
    (hrep : ∀ x ∈ W, x ∈ MandelbrotSet → ∀ z ∈ Γ x, green_function x z = 0 → (fc x)^[q] ((fc x)^[l] z) = (fc x)^[l] z ∧ 1 < ‖deriv ((fc x)^[q]) ((fc x)^[l] z)‖)
    (hout : ∃ y ∈ MandelbrotSet, y ∉ W) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) (hcW : c₀ ∈ W)
    (hcn : ∀ n, (c₀, c₀) ∈ famDom Γ ρ n) (hI : ⋂ n, closure (famParaPiece Γ ρ W n c₀) = {c₀}) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ c₀ ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c₀ ε := by
  refine exists_open_connected_of_class (𝒞 := {c | c = c₀ ∨ GoodParam c}) (fun x hx δ hδ => ?_) (Or.inl rfl) ε hε
  rcases hx with rfl | hx
  · obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := H.exists_nhd hq hrep hout hρ hc₀ hcW hcn hI hδ
    exact ⟨X, h1, h2, h3, h4, h5, fun z hz => (h6 z hz).imp Or.inr id⟩
  · obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := GoodParam.exists_nhd hx hδ
    exact ⟨X, h1, h2, h3, h4, h5, fun z hz => (h6 z hz).imp Or.inr id⟩

lemma mem_famDom_of_zero (hρ : 0 < ρ) (hcW : c ∈ W) (hy : ∀ N, (0 : ℂ) ∈ (H.base hcW hρ).domain N) (n : ℕ) : (c, c) ∈ famDom Γ ρ n := by
  have h1 := hy (n + 1)
  rw [PuzzleBase.domain_succ, mem_preimage, fc_zero_eq] at h1
  exact h1

/-- **Lemma T for the puzzle of a family of graphs, by a divergent sum.** Let the critical point be in all the domains, and let the sum of the inverse degrees
over the `k` such that the closure of the piece of depth `m` at `f^{N+k+1}(0)` misses the graph be infinite. Finitely many points `Y` bound `W` in `M`, and
the points of the graph in `K` are on repelling cycles after `l` steps (`l = 0` for periodic rays). -/
theorem nonempty_parameterRealization_of_divergent {Y : Set ℂ} (hcl : closure W ∩ MandelbrotSet ⊆ W ∪ Y) (hY : Y.Finite) (hcY : c ∉ Y) (hW : RayClosed W)
    {q l : ℕ} (hq : 1 ≤ q)
    (hrep : ∀ x ∈ W, x ∈ MandelbrotSet → ∀ z ∈ Γ x, green_function x z = 0 → (fc x)^[q] ((fc x)^[l] z) = (fc x)^[l] z ∧ 1 < ‖deriv ((fc x)^[q]) ((fc x)^[l] z)‖)
    (hout : ∃ y ∈ MandelbrotSet, y ∉ W) (hρ : 0 < ρ) (hc : c ∈ MandelbrotSet) (hcW : c ∈ W) (hy : ∀ N, (0 : ℂ) ∈ (H.base hcW hρ).domain N)
    {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (hdiv : ∑' k : ℕ, (open scoped Classical in if closure ((H.base hcW hρ).piece m ((fc c)^[N + k + 1] 0)) ∩ (H.base hcW hρ).Γ = ∅ then
      ((2 : ℝ≥0∞) ^ critCount (H.base hcW hρ) N k c)⁻¹ else 0) = ⊤) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  classical
  set B := H.base hcW hρ with hBdef
  have hcn := H.mem_famDom_of_zero hρ hcW hy
  set D : ℕ → ℕ := fun k => 2 ^ critCount B N k c with hD
  have hdiv' : ∑' k : ℕ, (if ¬ FamTouch Γ ρ m c (critF (N + k) c) then ((D k : ℕ) : ℝ≥0∞)⁻¹ else 0) = ⊤ := by
    refine top_unique (hdiv ▸ tsum_le_tsum fun k => ?_)
    by_cases h1 : closure (B.piece m ((fc c)^[N + k + 1] 0)) ∩ B.Γ = ∅
    · have h3 : ¬ FamTouch Γ ρ m c (critF (N + k) c) := by
        rintro ⟨g, hg1, hg2, -⟩
        have e : (fc c)^[N + k + 1] 0 = critF (N + k) c := by unfold critF; rw [Function.iterate_succ_apply, fc_zero_eq]
        rw [e] at h1
        exact (eq_empty_iff_forall_notMem.1 h1 g) ⟨hg1, hg2⟩
      simp only [h1, h3, ite_true, not_false_eq_true, hD]
      push_cast; exact le_rfl
    · simp only [h1, ite_false]; exact zero_le
  have hI := H.iInter_closure_eq hcl hY hcY hρ hc hcW hcn hm N (D := D) (fun k => Nat.one_le_two_pow)
    (fun k w => H.encard_famParaPiece_le_critCount hW hρ hc hcW hcn N k w) hdiv'
  exact MLC.Research.nonempty_parameterRealization_of_openBasis (H.exists_open_connected hq hrep hout hρ hc hcW hcn hI) bud

/-- **The sum of the inverse degrees is infinite** for some `N`, if the critical point is in all the domains, no `f^j(0)`, `j ≥ 1`, is in all the pieces
`P_n(0)`, and the closures of infinitely many of the pieces of depth `m` at the points `f^j(0)` miss the graph. -/
theorem exists_divergent_sum (hρ : 0 < ρ) (hcW : c ∈ W) (hy : ∀ N, (0 : ℂ) ∈ (H.base hcW hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (H.base hcW hρ).piece n 0) {m : ℕ}
    (hgood : ∀ X, ∃ n, X ≤ n ∧ closure ((H.base hcW hρ).piece m ((fc c)^[n] 0)) ∩ (H.base hcW hρ).Γ = ∅) :
    ∃ N : ℕ, ∑' k : ℕ, (open scoped Classical in if closure ((H.base hcW hρ).piece m ((fc c)^[N + k + 1] 0)) ∩ (H.base hcW hρ).Γ = ∅ then
      ((2 : ℝ≥0∞) ^ critCount (H.base hcW hρ) N k c)⁻¹ else 0) = ⊤ := by
  set B := H.base hcW hρ with hBdef
  have hB : ∀ n x, x ∈ B.domain (n + 1) → c ∉ B.piece n (fc c x) → InjOn (fc c) (B.piece (n + 1) x) := fun n x hx hcx =>
    H.injOn_piece hcW hρ (H.mem_famDom_of_zero hρ hcW hy n) fun h0 => hcx (by
      have := mem_image_of_mem (fc c) h0
      rwa [B.image_piece_succ hx, fc_zero_eq] at this)
  obtain ⟨sd, hsd⟩ := B.exists_semiCritDepth hy hfin
  obtain ⟨hT, hA⟩ := B.tableau_rules hB hsd
  exact exists_divergent_count B hy hsd hT hA hgood

/-- **Lemma T for the puzzle of a family of graphs.** Let the critical point be in all the domains, let no `f^j(0)`, `j ≥ 1`, be in all the pieces
`P_n(0)`, and let the critical orbit be not trapped. Finitely many points `Y` bound `W` in `M`, and the points of the graph in `K` are on repelling cycles
after `l` steps (`l = 0` for periodic rays). -/
theorem nonempty_parameterRealization {Y : Set ℂ} (hcl : closure W ∩ MandelbrotSet ⊆ W ∪ Y) (hY : Y.Finite) (hcY : c ∉ Y) (hW : RayClosed W)
    {q l : ℕ} (hq : 1 ≤ q)
    (hrep : ∀ x ∈ W, x ∈ MandelbrotSet → ∀ z ∈ Γ x, green_function x z = 0 → (fc x)^[q] ((fc x)^[l] z) = (fc x)^[l] z ∧ 1 < ‖deriv ((fc x)^[q]) ((fc x)^[l] z)‖)
    (hout : ∃ y ∈ MandelbrotSet, y ∉ W) (hρ : 0 < ρ) (hc : c ∈ MandelbrotSet) (hcW : c ∈ W) (hy : ∀ N, (0 : ℂ) ∈ (H.base hcW hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (H.base hcW hρ).piece n 0) (hgood : ¬ CriticalTrapped (H.base hcW hρ)) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  obtain ⟨N, hN⟩ := H.exists_divergent_sum hρ hcW hy hfin ((not_criticalTrapped_iff _).1 hgood)
  exact H.nonempty_parameterRealization_of_divergent hcl hY hcY hW hq hrep hout hρ hc hcW hy le_rfl hN bud

end InnerFamily

/-! ## The puzzle of a ray datum -/

lemma puzzleBase_ext {B B' : PuzzleBase c} (h1 : B.Γ = B'.Γ) (h2 : B.ρ = B'.ρ) : B = B' := by
  cases B; cases B'; simp only at h1 h2; subst h1; subst h2; rfl

/-- The angles of the cycle of `q` are the angles of the star of an image `a` of `q`. -/
lemma starAngle_iff {q : ℚ} {m : ℤ} (hp : 1 ≤ p) (hm : (2 : ℚ) ^ p * q = q + m) {i : ℕ} {l : ℤ} (ha : a = 2 ^ i * (q : ℝ) + l) (φ : ℝ) :
    StarAngle a φ ↔ ∃ θ ∈ cycleAngles q p, ∃ n : ℤ, φ = (θ : ℝ) + n := by
  have hm' : (2 : ℝ) ^ p * (q : ℝ) = q + m := by exact_mod_cast hm
  have hpk : ∀ k : ℕ, ∃ n : ℤ, (2 : ℝ) ^ (p * k) * (q : ℝ) = q + n := fun k => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 2 ^ (p * k) * m, by rw [Nat.mul_succ, pow_add, mul_assoc, hm']; push_cast; linear_combination hn⟩
  have hfr : ∀ k : ℕ, ((Int.fract ((2 : ℚ) ^ k * q) : ℚ) : ℝ) = 2 ^ k * (q : ℝ) - ⌊(2 : ℚ) ^ k * q⌋ := fun k => by
    simp only [Int.fract]; push_cast; ring
  constructor
  · rintro ⟨j, k, rfl⟩
    obtain ⟨n, hn⟩ := hpk ((j + i) / p)
    have e : (2 : ℝ) ^ (j + i) * (q : ℝ) = 2 ^ ((j + i) % p) * q + 2 ^ ((j + i) % p) * n := by
      conv_lhs => rw [← Nat.mod_add_div (j + i) p, pow_add, mul_assoc, hn]
      ring
    refine ⟨_, mem_cycleAngles.2 ⟨(j + i) % p, Nat.mod_lt _ hp, rfl⟩, ⌊(2 : ℚ) ^ ((j + i) % p) * q⌋ + 2 ^ ((j + i) % p) * n + 2 ^ j * l + k, ?_⟩
    rw [hfr, ha]; push_cast
    rw [pow_add] at e
    linear_combination e
  · rintro ⟨θ, hθ, n, rfl⟩
    obtain ⟨k, -, rfl⟩ := mem_cycleAngles.1 hθ
    obtain ⟨n', hn'⟩ := hpk i
    have hle : i ≤ k + p * i := by nlinarith
    refine ⟨k + p * i - i, n - ⌊(2 : ℚ) ^ k * q⌋ - 2 ^ k * n' - 2 ^ (k + p * i - i) * l, ?_⟩
    have e : (2 : ℝ) ^ (k + p * i - i) * (2 ^ i * (q : ℝ)) = 2 ^ k * q + 2 ^ k * n' := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, pow_add, mul_assoc, hn']; ring
    rw [hfr, ha]; push_cast; linear_combination -e

/-- The graph of the ray datum is the graph of the star. -/
lemma rayData_graph_eq (hc : c ∈ MandelbrotSet) (d : RayData c (psiU c)) {q : ℚ} {m : ℤ} (hp : 1 ≤ p) (hm : (2 : ℚ) ^ p * q = q + m)
    (hΘ : d.Θ = cycleAngles q p) {i : ℕ} {l : ℤ} (ha : a = 2 ^ i * (q : ℝ) + l) {E : ℕ → ℝ → ℂ} (h : Star c a p E d.α) : d.Γ = alphaGraph a p c := by
  have hG : eG c = 1 := by unfold eG; rw [(green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc), Real.exp_zero]
  have hs : ∀ {s : ℝ}, 0 < s → eG c < Real.exp s := fun hs => by rw [hG]; exact Real.one_lt_exp_iff.2 hs
  ext z
  constructor
  · intro hz
    rcases d.mem_Γ_cases hz with rfl | ⟨θ, hθ, s, hs0, rfl⟩
    · rw [h.graph_eq]; exact Or.inl rfl
    · rw [extRay_eq_dynRay, h.dynRay_mem_graph (hs hs0), starAngle_iff hp hm ha]
      exact ⟨θ, hΘ ▸ hθ, 0, by simp⟩
  · intro hz
    rw [h.graph_eq] at hz
    rcases hz with rfl | ⟨j, s, hs1, rfl⟩
    · exact d.α_mem_Γ
    · have hs1' : eG c < s := by rwa [hG]
      obtain ⟨θ, hθ, n, hn⟩ := (starAngle_iff hp hm ha _).1 (⟨j, 0, by simp⟩ : StarAngle a (2 ^ j * a))
      rw [h.eq j s hs1', hn, dynRay_add_int c _ _ (by linarith)]
      have := d.extRay_mem_Γ (hΘ ▸ hθ) (Real.log_pos hs1)
      rwa [extRay_eq_dynRay, Real.exp_log (by linarith)] at this

/-- **The puzzle of a ray datum is the puzzle of a family of graphs** over a wake that contains `c`. -/
theorem exists_alphaPair_base_eq (hc : c ∈ MandelbrotSet) (d : RayData c (psiU c)) {q : ℚ} {m : ℤ} (hp : 1 ≤ p)
    (hm : (2 : ℚ) ^ p * q = q + m) (hΘ : d.Θ = cycleAngles q p) (h2 : 1 < d.Θ.card) (hrep : 1 < ‖2 * d.α‖) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase (isInvBottcher_psiU hc) hρ).domain N) :
    ∃ (a b : ℝ) (y : ℂ) (H : AlphaPair a b p y) (hstar : ∀ x ∈ wake a b y, ∃ E α, Star x a p E α) (hcW : c ∈ wake a b y),
      d.toBase (isInvBottcher_psiU hc) hρ = (H.innerFamily hstar).base hcW hρ := by
  have hψ := isInvBottcher_psiU hc
  have hm' : (2 : ℝ) ^ p * (q : ℝ) = q + m := by exact_mod_cast hm
  -- the ray `q` lands at `α`
  have hl : Lands c (q : ℝ) d.α := by
    have h1 := tendsto_dynRay_of_extRay (d.land (Int.fract ((2 : ℚ) ^ 0 * q)) (hΘ ▸ mem_cycleAngles.2 ⟨0, hp, rfl⟩))
    have h3 := Lands.add_int h1 ⌊q⌋
    have e : ((Int.fract ((2 : ℚ) ^ 0 * q) : ℚ) : ℝ) + (⌊q⌋ : ℝ) = q := by
      rw [pow_zero, one_mul, Int.fract]; push_cast; ring
    rwa [e] at h3
  -- two rays
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ l : ℤ, (2 : ℝ) ^ j * (q : ℝ) ≠ q + l := by
    by_contra hno
    push Not at hno
    have hsub : cycleAngles q p ⊆ {Int.fract q} := fun θ hθ => by
      obtain ⟨k, -, rfl⟩ := mem_cycleAngles.1 hθ
      obtain ⟨l, hl⟩ := hno k
      have hl' : (2 : ℚ) ^ k * q = q + l := by exact_mod_cast hl
      rw [Finset.mem_singleton, hl', Int.fract_add_intCast]
    have := Finset.card_le_card hsub
    rw [← hΘ, Finset.card_singleton] at this
    omega
  have hcα : c ≠ d.α := fun e => by
    have h1 : (fc c)^[1] 0 ∉ d.Γ := (hy 1).2
    have h3 : (fc c)^[1] 0 = d.α := (fc_zero_eq c).trans e
    rw [h3] at h1
    exact h1 d.α_mem_Γ
  obtain ⟨a, b, y, H, ⟨i, l, ha⟩, hcW⟩ := exists_alphaPair hc hp hm' d.fixed hrep hl hj hcα
  have hit : ∀ n, (fc c)^[n] d.α = d.α := fun n => Function.iterate_fixed d.fixed n
  have hla : Lands c a d.α := by rw [ha]; have := (hl.iterate hc i).add_int l; rwa [hit] at this
  have hall : ∀ n : ℕ, Lands c (2 ^ n * a) d.α := fun n => by have := hla.iterate hc n; rwa [hit] at this
  have hstar : ∀ x ∈ wake a b y, ∃ E α, Star x a p E α := fun x hx => H.exists_star_of_mem_wake hcW hall hx
  have hG : eG c = 1 := by unfold eG; rw [(green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc), Real.exp_zero]
  obtain ⟨E, α, S₀⟩ := hstar c hcW
  have hαe : α = d.α := by
    refine tendsto_nhds_unique (S₀.lands 0) ((hall 0).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (S₀.eq 0 s (by rw [hG]; exact hs)).symm
  have S : Star c a p E d.α := hαe ▸ S₀
  -- the two puzzles are the same
  exact ⟨a, b, y, H, hstar, hcW, puzzleBase_ext (rayData_graph_eq hc d hp hm hΘ ha S) rfl⟩

/-- **Lemma T at the parameters that are not renormalizable** (the theorem of Yoccoz in the parameter plane). Let the rays of the cycle of `q`, at least
two, land at the repelling fixed point `α` of `f_c`, `c ∈ M`. In the puzzle of these rays let the critical point be in all the domains, let no `f^j(0)`,
`j ≥ 1`, be in all the pieces `P_n(0)`, and let the critical orbit be not trapped. -/
theorem nonempty_parameterRealization_of_yoccoz (hc : c ∈ MandelbrotSet) (d : RayData c (psiU c)) {q : ℚ} {m : ℤ} (hp : 1 ≤ p)
    (hm : (2 : ℚ) ^ p * q = q + m) (hΘ : d.Θ = cycleAngles q p) (h2 : 1 < d.Θ.card) (hrep : 1 < ‖2 * d.α‖) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase (isInvBottcher_psiU hc) hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase (isInvBottcher_psiU hc) hρ).piece n 0)
    (hgood : ¬ CriticalTrapped (d.toBase (isInvBottcher_psiU hc) hρ)) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  obtain ⟨a, b, y, H, hstar, hcW, hB⟩ := exists_alphaPair_base_eq hc d hp hm hΘ h2 hrep hρ hy
  have F := H.innerFamily hstar
  rw [hB] at hy hfin hgood
  have hyw : y ∉ wake a b y := fun h => wake_subset_compl h (Or.inl rfl)
  have hyc : c ≠ y := fun e => hyw (e ▸ hcW : y ∈ wake a b y)
  have hWo := isOpen_wake H.land₁ H.land₂
  refine F.nonempty_parameterRealization (Y := {y}) (fun x hx => ?_) (finite_singleton y) (fun e => hyc (mem_singleton_iff.1 e)) H.rayClosed
    (q := 1) (l := 0) le_rfl (fun x hx hxM z hz hG0 => ?_) ⟨y, mem_mandelbrot_of_tendsto H.land₁, hyw⟩ hρ hc hcW hy hfin hgood bud
  · by_cases hxW : x ∈ wake a b y
    · exact Or.inl hxW
    · exact Or.inr (frontier_wake_inter_mandelbrot H.land₁ H.land₂ ⟨⟨hx.1, by rwa [hWo.interior_eq]⟩, hx.2⟩)
  · obtain ⟨E', α', h'⟩ := hstar x hx
    rw [h'.graph_eq] at hz
    rcases hz with rfl | ⟨i, s, hs, rfl⟩
    · exact ⟨h'.fixed, rep_iterate_fixed le_rfl h'.fixed h'.rep⟩
    · rw [h'.green i hs] at hG0
      exact absurd hG0 (Real.log_pos hs).ne'

end

end MLC.Quadratic

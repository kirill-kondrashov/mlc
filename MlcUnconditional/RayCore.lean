import MlcUnconditional.GapCopies
import MlcUnconditional.General

/-!
# The core, by rays, and what is left there

After `small_of_gap` the parameters without fast levels are left. Here they are described by their puzzle periods only, and what is left to prove at them is one statement on copies by rays. Nothing of the external project is imported.

* `RayCore c`: the puzzle periods of `c` have no bound, but for some `k` the next period after `p` is always less than `coreQ p k`.
* `locallyConnectedAt_of_not_core`: `M` is locally connected at all other parameters.
* `RayCopy.exists_carrier_subset`: a copy at `c` contains all copies at `c` of large period.
* `locallyConnectedAt_of_room`: **if copies `K_0 ⊇ K_1 ⊇ ⋯` at `c` have `κ_n · diam(K_{n+1})² ≤ area(K_n ∖ K_{n+2})` with `∑ κ_n = ∞`, then `M` is locally connected at `c`.**
* `exists_sparse`: if `M` is locally connected, the copies at `c` can be chosen such that each one is small with respect to the one before.
* `RayCoreLink`: at every parameter of the core there are copies with such a room, where the area is taken between the closures of two parameter pieces of the copies. This is `CoreLink` of `Links.lean` in the words of our own library.
* **`locallyConnectedSpace_iff_rayCoreLink`**: it is equivalent to the local connectivity of `M`.

So the statement as such is not easier than MLC. It is what is left. In comparison with `CoreLink` the core is larger: the nests with long windows of bounded satellite levels are in it, since the rigidity theorem of the external project is not used here.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

open Quadratic

noncomputable section

/-- The function `Q` of the fast levels. -/
def coreQ : ℕ → ℕ → ℕ := locallyConnectedAt_of_fast.choose

/-- **The core.** The puzzle periods have no bound, and they do not grow fast. -/
def RayCore (c : ℂ) : Prop :=
  (∀ D, ∃ q, D < q ∧ PuzzlePeriod c q) ∧ ∃ k, ∀ p q, p < q → PuzzlePeriod c q → (∀ q', PuzzlePeriod c q' → q' ≤ p ∨ q ≤ q') → q < coreQ p k

/-- **Off the core `M` is locally connected.** -/
theorem locallyConnectedAt_of_not_core {c : ℂ} (hc : c ∈ MandelbrotSet) (h : ¬ RayCore c) : Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  by_cases hD : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q
  · refine locallyConnectedAt_of_fast.choose_spec c hc fun k => ?_
    have h1 : ¬ ∀ p q, p < q → PuzzlePeriod c q → (∀ q', PuzzlePeriod c q' → q' ≤ p ∨ q ≤ q') → q < coreQ p k := fun h' => h ⟨hD, k, h'⟩
    push Not at h1
    obtain ⟨p, q, h2, h3, h4, h5⟩ := h1
    exact ⟨p, q, h2, h5, h3, h4⟩
  · push Not at hD
    obtain ⟨D, hD⟩ := hD
    obtain ⟨R⟩ := nonempty_parameterRealization_of_puzzlePeriods_le hc (D := D) (fun q hq => not_lt.1 fun h' => hD q h' hq) (Research.ReturnBudget.ofBound 1 one_pos)
    exact R.locallyConnectedAt hc (Research.ReturnBudget.ofBound_linearLossControl 1 one_pos)

/-- **The copies at one parameter are nested**, if the periods are far apart: every parameter piece of a copy contains a parameter piece of every copy of large period. -/
theorem _root_.MLC.Quadratic.RayCopy.exists_para_subset {c : ℂ} {q : ℕ} (C : RayCopy c q) (hc : c ∈ MandelbrotSet) : ∃ P, ∀ (q' : ℕ) (C' : RayCopy c q'), P < q' → ∀ N, ∃ n₀, ∀ n ≥ n₀, C'.para n ⊆ C.para N := by
  obtain ⟨k, σ, θ, p, hk, hp, hΓ, hθ, hper, hconv, hsys⟩ := C.sys
  refine ⟨p, fun q' C' hq' N => ?_⟩
  obtain ⟨n₀, hn₀⟩ := C'.subset_famParaDom hc (by omega) hp hq' hθ hper C.pos N
  refine ⟨n₀, fun n hn => ?_⟩
  have hF : GraphFamily C.W (sysGraph σ θ) (SysAngle θ) := by
    have hΘ : C.Θ = SysAngle θ := by
      obtain ⟨E, A, h, -⟩ := hsys c C.mem
      funext φ
      have h1 := C.fam.ray c C.mem φ _ (lt_add_one (eG c))
      rw [hΓ, h.dynRay_mem_graph (lt_add_one (eG c))] at h1
      exact propext h1.symm
    rw [← hΘ, ← hΓ]; exact C.fam.toGraphFamily
  have h1 := hn₀ n hn C.W hF (fun x hx => by obtain ⟨E, A, h, -⟩ := hsys x hx; exact ⟨E, A, h⟩) hconv ⟨c, C'.self_mem_para n, C.mem⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (C'.self_mem_para n) fun x hx => ?_
  have h2 := h1 hx
  rw [← hΓ] at h2
  exact h2

/-- So a copy contains the copies of large period. -/
theorem _root_.MLC.Quadratic.RayCopy.exists_carrier_subset {c : ℂ} {q : ℕ} (C : RayCopy c q) (hc : c ∈ MandelbrotSet) : ∃ P, ∀ (q' : ℕ) (C' : RayCopy c q'), P < q' → C'.carrier ⊆ C.carrier := by
  obtain ⟨P, hP⟩ := C.exists_para_subset hc
  refine ⟨P, fun q' C' hq' => subset_iInter fun N => ?_⟩
  obtain ⟨n₀, h⟩ := hP q' C' hq' N
  exact (iInter_subset _ n₀).trans (closure_mono (h n₀ le_rfl))

/-- One small copy for every `ε` is enough at `c`. -/
theorem locallyConnectedAt_of_small {c : ℂ} (hc : c ∈ MandelbrotSet) (h : ∀ ε > 0, ∃ (q : ℕ) (C : RayCopy c q), diam C.carrier < ε) : Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  intro U hU
  obtain ⟨O, hO, hOU⟩ := (mem_nhds_subtype _ _ _).1 hU
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨q, C, hC⟩ := h ε hε
  have hsub : C.carrier ⊆ ball c ε := fun x hx => mem_ball.2 ((dist_le_diam_of_mem C.isCompact.isBounded hx C.self_mem).trans_lt hC)
  obtain ⟨X, hXM, -, hXc, hXε, V, hV, hcV, hVX⟩ := C.exists_nhd hc hsub
  refine ⟨Subtype.val ⁻¹' X, mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hcV) fun x hx => hVX ⟨hx, x.2⟩, ?_, fun x hx => hOU (hεO (hXε hx))⟩
  refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hXM]

/-- **Room between the copies gives local connectivity.** -/
theorem locallyConnectedAt_of_room {c : ℂ} (hc : c ∈ MandelbrotSet) {q : ℕ → ℕ} (C : ∀ n, RayCopy c (q n)) (hC : Antitone fun n => (C n).carrier) {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (hdiv : ¬ Summable κ)
    (h : ∀ n, ENNReal.ofReal (κ n * diam (C (n + 1)).carrier ^ 2) ≤ volume ((C n).carrier \ (C (n + 2)).carrier)) : Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  have h1 := tendsto_zero_of_room hC (fun n => (C n).isCompact) (d := fun n => diam (C n).carrier) (fun m n hmn => diam_mono (hC hmn) (C m).isCompact.isBounded) (fun _ => diam_nonneg) hκ hdiv h
  refine locallyConnectedAt_of_small hc fun ε hε => ?_
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, C n, hn⟩

/-- **What is left, by rays.** At every parameter of the core there are nested copies `K_n`, parameter pieces `P_n` of them, and constants `κ_n ≥ 0` of divergent sum with `κ_n · diam(K_{n+1})² ≤ area(cl P_n ∖ cl P_{n+2})`. -/
def RayCoreLink : Prop :=
  ∀ c ∈ MandelbrotSet, RayCore c → ∃ (q : ℕ → ℕ) (C : ∀ n, RayCopy c (q n)) (m : ℕ → ℕ) (κ : ℕ → ℝ), (Antitone fun n => (C n).carrier) ∧ (Antitone fun n => closure ((C n).para (m n))) ∧
    (∀ n, 0 ≤ κ n) ∧ ¬ Summable κ ∧ ∀ n, ENNReal.ofReal (κ n * diam (C (n + 1)).carrier ^ 2) ≤ volume (closure ((C n).para (m n)) \ closure ((C (n + 2)).para (m (n + 2))))

/-- **A sparse sequence of copies, if `M` is locally connected**: each piece is in a disc that is small with respect to a disc in the piece before. -/
theorem exists_sparse (h : LocallyConnectedSpace MandelbrotSet) {c : ℂ} (hc : c ∈ MandelbrotSet) (hunb : ∀ D, ∃ q, D < q ∧ PuzzlePeriod c q) :
    ∃ (q : ℕ → ℕ) (C : ∀ n, RayCopy c (q n)) (m : ℕ → ℕ) (r : ℕ → ℝ), (Antitone fun n => (C n).carrier) ∧ ∀ n, 0 < r n ∧ ball c (r n) ⊆ (C n).para (m n) ∧ closure ((C (n + 1)).para (m (n + 1))) ⊆ ball c (r n / 8) := by
  have hN := rayNecklace_of_locallyConnectedSpace h c hc hunb
  -- a copy and a piece of it in a small disc, inside a given piece
  have step : ∀ x : (Σ q : ℕ, RayCopy c q) × ℕ, ∃ y : (Σ q : ℕ, RayCopy c q) × ℕ, ∃ r > 0, ball c r ⊆ x.1.2.para x.2 ∧ y.1.2.carrier ⊆ x.1.2.carrier ∧ closure (y.1.2.para y.2) ⊆ ball c (r / 8) := fun ⟨⟨q, C⟩, m⟩ => by
    obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (C.isOpen_para m) c (C.self_mem_para m)
    obtain ⟨P, hP⟩ := C.exists_carrier_subset hc
    obtain ⟨Q, hQ⟩ := hN (r / 8) (by positivity)
    obtain ⟨q', hq', hqP⟩ := hunb (max Q P)
    simp only [max_lt_iff] at hq'
    obtain ⟨C'⟩ := exists_rayCopy hc hqP
    have h2 : C'.carrier ⊆ ball c (r / 8) := fun x hx => mem_ball.2 ((dist_le_diam_of_mem C'.isCompact.isBounded hx C'.self_mem).trans_lt (hQ q' hq'.1.le C'))
    obtain ⟨n₁, hn₁⟩ : ∃ n, closure (C'.para n) ⊆ ball c (r / 8) :=
      exists_subset_nhds_of_isCompact C'.antitone.directed_ge (C'.fam.isCompact_closure_famParaPiece C'.pos) (isOpen_ball.mem_nhdsSet.2 h2)
    exact ⟨⟨⟨q', C'⟩, n₁⟩, r, hr, h1, hP q' C' hq'.2, hn₁⟩
  choose f r hr h1 h2 h3 using step
  obtain ⟨q₀, -, hq₀⟩ := hunb 0
  obtain ⟨C₀⟩ := exists_rayCopy hc hq₀
  let s : ℕ → (Σ q : ℕ, RayCopy c q) × ℕ := fun n => Nat.rec (⟨q₀, C₀⟩, 0) (fun _ x => f x) n
  exact ⟨fun n => (s n).1.1, fun n => (s n).1.2, fun n => (s n).2, fun n => r (s n), antitone_nat_of_succ_le fun n => h2 (s n), fun n => ⟨hr (s n), h1 (s n), h3 (s n)⟩⟩

/-- **It is equivalent to the local connectivity of `M`.** The proof uses nothing of the external project. -/
theorem locallyConnectedSpace_iff_rayCoreLink : LocallyConnectedSpace MandelbrotSet ↔ RayCoreLink := by
  constructor
  · intro h c hc hcore
    obtain ⟨q, C, m, r, hC, hr⟩ := exists_sparse h hc hcore.1
    have hanti : Antitone fun n => closure ((C n).para (m n)) := antitone_nat_of_succ_le fun n => by
      obtain ⟨h1, h2, h3⟩ := hr n
      exact (h3.trans ((ball_subset_ball (by linarith)).trans h2)).trans subset_closure
    refine ⟨q, C, m, fun _ => 1, hC, hanti, fun _ => zero_le_one, fun hsum => one_ne_zero ((summable_const_iff _).1 hsum), fun n => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hr n
    have e2 : (C (n + 1)).carrier ⊆ ball c (r n / 8) := (iInter_subset _ (m (n + 1))).trans h3
    exact room_of_ball h1 (h2.trans subset_closure) ((hanti (Nat.le_succ (n + 1))).trans h3) diam_nonneg ((diam_mono e2 isBounded_ball).trans ((diam_ball (by positivity)).trans (by linarith)))
  · intro h
    rw [Research.locallyConnectedSpace_iff_pointwise]
    rintro ⟨c, hc⟩
    by_cases hcore : RayCore c
    · obtain ⟨q, C, m, κ, hC, hP, hκ, hdiv, hroom⟩ := h c hc hcore
      have h1 := tendsto_zero_of_room hP (fun n => (C n).fam.isCompact_closure_famParaPiece (C n).pos (m n)) (d := fun n => diam (C n).carrier) (fun i j hij => diam_mono (hC hij) (C i).isCompact.isBounded) (fun _ => diam_nonneg) hκ hdiv hroom
      refine locallyConnectedAt_of_small hc fun ε hε => ?_
      obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
      exact ⟨_, C n, hn⟩
    · exact locallyConnectedAt_of_not_core hc hcore

end

end MLC.Necklace

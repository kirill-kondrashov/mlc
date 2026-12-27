import MlcUnconditional.Frame
import MlcUnconditional.PrimitiveNests

/-!
# The time at which the orbit is away from the graph

Let `F` be a frame at `c` (`Frame.lean`), with the graph `G ⊆ J`, the rays `P` and the first return `q`.

* `Frame.exists_marks`: the corners of `J` of the depths `≤ M` are the pieces of points `v j x` that move continuously with the parameter.
* `Frame.exists_depth`: one depth `M` and one disc about `c` in which the properties of the frame hold.
* **`Frame.exists_time`**: let `x` be a parameter near `c` at which the critical orbit leaves the critical nest of `G`, at a depth `h`, and comes back infinitely often to all critical pieces of `J`. Then there is a
  time `t ≥ h + q` such that `f_x^t(x)` is in no corner at a ray of `P`, and the number of critical returns up to `t` is at most `2M + q + 2`, for the pieces of `G`, or for the pieces of `J`; in the second case
  `f_x^t(x)` is in no corner at all.

The proof. Take the first time `T ≥ h + q` at which the orbit is in the critical piece of depth `M` of `G`. If it is not in a corner at a ray of `P`, this is the time, for `G`. Else follow the orbit until it
leaves these corners; as the critical piece of `J` is not such a corner, there is no critical return for `J` on the way. In both cases the returns before `h + q` are counted by the graph `G`.

The two cases are those of Dudko's Lemma 4.4 (arXiv:1004.0633): a point of the renormalization domain is away from the two vertices, or near one of them, and then it is followed until it leaves the vertex.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Necklace

open Quadratic Dictionary MLC.LitRen MLC.Lit

noncomputable section

namespace Frame

variable {c : ℂ} (F : Frame c)

/-- The pieces of the small graph and of the large graph. -/
abbrev pG (m : ℕ) (x z : ℂ) : Set ℂ := famPiece (sysGraph F.σ F.θ) 1 m x z
abbrev pJ (m : ℕ) (x z : ℂ) : Set ℂ := famPiece (sysGraph F.τ F.η) 1 m x z
abbrev cJ (m : ℕ) (x : ℂ) (j : F.J) : Set ℂ := corner (sysGraph F.τ F.η) (SysAngle F.η) 1 m x (F.η j)

lemma dom_sub {x : ℂ} (hx : x ∈ F.W) {n : ℕ} : {w | (x, w) ∈ famDom (sysGraph F.τ F.η) 1 n} ⊆ {w | (x, w) ∈ famDom (sysGraph F.σ F.θ) 1 n} := fun _ hw => ⟨hw.1, fun h => hw.2 (F.sub x hx h)⟩

lemma piece_sub {x : ℂ} (hx : x ∈ F.W) (n : ℕ) (z : ℂ) : F.pJ n x z ⊆ F.pG n x z := connectedComponentIn_mono z (F.dom_sub hx)

/-- The critical point is in all the domains, at an infinitely renormalizable parameter. -/
lemma dom_zero {x : ℂ} (hx : x ∈ F.W) (hxM : x ∈ MandelbrotSet) (h : (renPeriods x).Infinite) (N : ℕ) : (x, (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N := by
  obtain ⟨E, A, h₀⟩ := F.sysJ x hx
  have hG : ∀ n, green_function x ((fc x)^[n] 0) = 0 := fun n => by rw [PuzzleBase.green_iterate, (green_function_eq_zero_iff_mem_K x 0).2 (zero_mem_K hxM), mul_zero]
  refine mem_famDom_iff.2 ⟨by rw [(green_function_eq_zero_iff_mem_K x 0).2 (zero_mem_K hxM)]; positivity, fun hN => ?_⟩
  rw [h₀.graph_eq] at hN
  obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hN
  · have h1 := (Fbr.mcM81 h).2 N F.r F.hr
    refine h1 ?_
    show (f x)^[F.r] ((f x)^[N] 0) = (f x)^[N] 0
    have h2 : ∀ n, (fc x)^[n] (A i) = A (F.τ^[n] i) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, h₀.fixed, Function.iterate_succ_apply']
    rw [Dictionary.f_eq, e, h2, F.hτ]
  · have h1 := h₀.green i hs
    rw [← e, hG] at h1
    exact (Real.log_pos hs).ne h1

lemma dom_self {x : ℂ} (h : ∀ N, (x, (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N) (N : ℕ) : (x, x) ∈ famDom (sysGraph F.τ F.η) 1 N := value_mem_famDom h N

/-- **Marks.** The corners of the depths `≤ M` are the pieces of points that move continuously. -/
theorem exists_marks (M : ℕ) : ∃ v : F.J → ℂ → ℂ, ∀ j, ∀ x ∈ F.W, x ∈ MandelbrotSet → ContinuousAt (v j) x ∧ ∀ m ≤ M, (x, v j x) ∈ famDom (sysGraph F.τ F.η) 1 m ∧ F.cJ m x j = F.pJ m x (v j x) := by
  have G := F.FJ.toGraphFamily
  have h1 : ∀ j : F.J, ∃ η' s : ℝ, F.η j < η' ∧ (∀ u, F.η j < u → u ≤ η' → ¬ SysAngle F.η (2 ^ M * u)) ∧ 1 < s ∧ s < Real.exp (1 / 2 ^ M) := fun j => by
    obtain ⟨z, η', s, h1, h2, h3, h4, -⟩ := G.corner_nonempty F.hcW F.FJ.finite F.hcM one_pos M (F.η j)
    rw [show eG c = 1 from exp_green_zero_of_mem F.hcM] at h3
    exact ⟨η', s, h1, h2, h3, h4⟩
  choose η' s h1 h2 h3 h4 using h1
  refine ⟨fun j x => dynRay x (η' j) (s j), fun j x hx hxM => ?_⟩
  have hG : eG x = 1 := exp_green_zero_of_mem hxM
  have hs : eG x < s j := by rw [hG]; exact h3 j
  refine ⟨?_, fun m hm => ?_⟩
  · have hdom : (x, paraRayPt (η' j) (s j)) ∈ Quadratic.Dom := paraRayPt_mem_Omc hs
    have h5 : ContinuousAt (fun q : ℂ × ℂ => psiU q.1 q.2) (x, paraRayPt (η' j) (s j)) := continuousOn_psiU.continuousAt (isOpen_Dom.mem_nhds hdom)
    exact ContinuousAt.comp (g := fun q : ℂ × ℂ => psiU q.1 q.2) (f := fun y : ℂ => (y, paraRayPt (η' j) (s j))) h5 (continuousAt_id.prodMk continuousAt_const)
  · have hang : ∀ u, SysAngle F.η u → ∀ n : ℕ, SysAngle F.η (2 ^ n * u) := fun u hu n => by
      induction n with
      | zero => simpa using hu
      | succ n ih => rw [pow_succ', mul_assoc]; exact G.angle_double hx ih
    have hnear : ∀ u, F.η j < u → u ≤ η' j → ¬ SysAngle F.η (2 ^ m * u) := fun u h5 h6 h7 => h2 j u h5 h6 (by
      have := hang _ h7 (M - m)
      rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm] at this)
    have hsm : s j < Real.exp (1 / 2 ^ m) := (h4 j).trans_le (Real.exp_le_exp.2 (div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ one_le_two hm)))
    have hD : (x, dynRay x (η' j) (s j)) ∈ famDom (sysGraph F.τ F.η) 1 m := (G.dynRay_mem_iff hx hs).2 ⟨hsm, hnear _ (h1 j) le_rfl⟩
    exact ⟨hD, G.corner_eq hx ⟨η' j, s j, h1 j, hnear, hs, hsm, mem_connectedComponentIn hD⟩⟩

/-- **One depth and one disc.** -/
theorem exists_depth (hren : (renPeriods c).Infinite) : ∃ M, 1 ≤ M ∧ ∃ s > 0, closedBall c s ⊆ F.W ∧ ∀ x ∈ closedBall c s, x ∈ MandelbrotSet →
    (∀ j ∈ F.P, (0 : ℂ) ∉ F.cJ M x j) ∧ (∀ j ∈ F.P, ∀ k ∉ F.P, Disjoint (F.cJ (M - 1) x j) (F.cJ (M - 1) x k)) ∧
    (∀ r, 0 < r → r < F.q → (fc x)^[r] 0 ∉ F.pG M x 0) ∧ (fc x)^[F.q] 0 ∈ F.pG (M + F.q) x 0 := by
  classical
  have := F.fin
  have GJ := F.FJ.toGraphFamily
  have GG := F.FG.toGraphFamily
  have hantiJ : ∀ {m n : ℕ} (i : F.J), m ≤ n → F.cJ n c i ⊆ F.cJ m c i := fun {m n} i h => antitone_nat_of_succ_le (f := fun m => F.cJ m c i) (fun m => GJ.corner_succ_subset F.hcW one_pos) h
  have hd0 := F.dom_zero F.hcW F.hcM hren
  have hd0G : ∀ N, (c, (0 : ℂ)) ∈ famDom (sysGraph F.σ F.θ) 1 N := fun N => F.dom_sub F.hcW (hd0 N)
  obtain ⟨M₁, hM₁⟩ := F.inner
  obtain ⟨M₂, hM₂⟩ := F.apart
  obtain ⟨M₃, hM₃⟩ : ∃ M₃, ∀ r, 0 < r → r < F.q → (fc c)^[r] 0 ∉ F.pG M₃ c 0 := by
    have h1 : ∀ r, ∃ N, 0 < r → r < F.q → (fc c)^[r] 0 ∉ F.pG N c 0 := fun r => by
      by_cases h : 0 < r ∧ r < F.q
      · obtain ⟨N, hN⟩ := F.sep r h.1 h.2; exact ⟨N, fun _ _ => hN⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose g hg using h1
    refine ⟨(Finset.range F.q).sup g, fun r h1 h2 h3 => hg r h1 h2 ((GG.base F.hcW one_pos).mem_piece_of_le ?_ h3)⟩
    exact Finset.le_sup (f := g) (Finset.mem_range.2 h2)
  set M := M₁ + (M₂ + 1) + M₃ with hM
  obtain ⟨v, hv⟩ := F.exists_marks M
  have hvc := fun j => hv j c F.hcW F.hcM
  have hit0 : ∀ r : ℕ, Continuous fun x : ℂ => (x, (0 : ℂ), (fc x)^[r] 0) := fun r =>
    continuous_id.prodMk (continuous_const.prodMk ((continuous_iterate_joint r).comp (continuous_id.prodMk continuous_const)))
  have e1 : ∀ᶠ x in 𝓝 c, x ∈ F.W := F.hWo.mem_nhds F.hcW
  have e2 : ∀ᶠ x in 𝓝 c, ∀ j : F.J, j ∈ F.P → v j x ∉ F.pJ M x 0 := eventually_all.2 fun j => by
    by_cases hj : j ∈ F.P
    · have h1 : v j c ∉ F.pJ M c 0 := fun h => hM₁ j hj (hantiJ j (show M₁ ≤ M by omega) (by
        rw [((hvc j).2 M le_rfl).2]; exact (GJ.base F.hcW one_pos).mem_piece_symm h))
      have h2 := GJ.not_mem_piece_eventually F.hcW one_pos (n := M) (value_mem_famDom hd0 M) (hd0 M) ((hvc j).2 M le_rfl).1 h1
      have h3 : Tendsto (fun x : ℂ => (x, (0 : ℂ), v j x)) (𝓝 c) (𝓝 (c, 0, v j c)) := continuousAt_id.prodMk (continuousAt_const.prodMk (hvc j).1)
      exact (h3.eventually h2).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => absurd h hj
  have e3 : ∀ᶠ x in 𝓝 c, ∀ j k : F.J, j ∈ F.P → k ∉ F.P → v k x ∉ F.pJ (M - 1) x (v j x) := eventually_all.2 fun j => eventually_all.2 fun k => by
    by_cases hjk : j ∈ F.P ∧ k ∉ F.P
    · have a1 := (hvc j).2 (M - 1) (Nat.sub_le _ _)
      have a2 := (hvc k).2 (M - 1) (Nat.sub_le _ _)
      have h1 : v k c ∉ F.pJ (M - 1) c (v j c) := fun h => disjoint_left.1 (hM₂ j hjk.1 k hjk.2) (hantiJ j (show M₂ ≤ M - 1 by omega) (by rw [a1.2]; exact h))
        (hantiJ k (show M₂ ≤ M - 1 by omega) (by rw [a2.2]; exact mem_connectedComponentIn a2.1))
      have h2 := GJ.not_mem_piece_eventually F.hcW one_pos (n := M - 1) (value_mem_famDom hd0 _) a1.1 a2.1 h1
      have h3 : Tendsto (fun x : ℂ => (x, v j x, v k x)) (𝓝 c) (𝓝 (c, v j c, v k c)) := continuousAt_id.prodMk ((hvc j).1.prodMk (hvc k).1)
      exact (h3.eventually h2).mono fun x hx _ _ => hx
    · exact Eventually.of_forall fun x h h' => absurd ⟨h, h'⟩ hjk
  have e4 : ∀ᶠ x in 𝓝 c, ∀ r ∈ Finset.range F.q, 0 < r → (fc x)^[r] 0 ∉ F.pG M x 0 := (Filter.eventually_all_finset _).2 fun r hr => by
    by_cases h0 : 0 < r
    · have h1 : (fc c)^[r] 0 ∉ F.pG M c 0 := fun h => hM₃ r h0 (Finset.mem_range.1 hr) ((GG.base F.hcW one_pos).mem_piece_of_le (by omega) h)
      have h2 := GG.not_mem_piece_eventually F.hcW one_pos (n := M) (value_mem_famDom hd0G _) (hd0G M) (orbit_mem_domain (GG.base F.hcW one_pos) hd0G r M) h1
      exact (((hit0 r).tendsto c).eventually h2).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => absurd h h0
  have e5 : ∀ᶠ x in 𝓝 c, (fc x)^[F.q] 0 ∈ F.pG (M + F.q) x 0 := ((hit0 F.q).tendsto c).eventually (GG.mem_piece_eventually F.hcW one_pos (F.ret (M + F.q)))
  obtain ⟨s, hs, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨M, by omega, s, hs, fun x hx => (hball hx).1, fun x hx hxM => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hball hx
  have hvx := fun j => hv j x h1 hxM
  refine ⟨fun j hj h => h2 j hj ?_, fun j hj k hk => disjoint_left.2 fun z h6 h7 => h3 j k hj hk ?_, fun r h6 h7 => h4 r (Finset.mem_range.2 h7) h6, h5⟩
  · rw [((hvx j).2 M le_rfl).2] at h
    exact (GJ.base h1 one_pos).mem_piece_symm h
  · rw [((hvx j).2 (M - 1) (Nat.sub_le _ _)).2] at h6
    rw [((hvx k).2 (M - 1) (Nat.sub_le _ _)).2] at h7
    exact (GJ.base h1 one_pos).mem_piece_trans h6 ((GJ.base h1 one_pos).mem_piece_symm h7)

/-- **The time.** -/
theorem exists_time {x : ℂ} (hx : x ∈ F.W) {M : ℕ} (hM : 1 ≤ M) (hd0 : ∀ N, (x, (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N)
    (h1 : ∀ j ∈ F.P, (0 : ℂ) ∉ F.cJ M x j) (h2 : ∀ j ∈ F.P, ∀ k ∉ F.P, Disjoint (F.cJ (M - 1) x j) (F.cJ (M - 1) x k)) (h3 : ∀ r, 0 < r → r < F.q → (fc x)^[r] 0 ∉ F.pG M x 0)
    {h : ℕ} (h4 : (fc x)^[F.q] 0 ∈ F.pG h x 0) (h5 : (fc x)^[F.q] 0 ∉ F.pG (h + 1) x 0) (hret : ∀ X, ∃ T, X ≤ T ∧ (fc x)^[T] 0 ∈ F.pJ M x 0) :
    ∃ t, h + F.q ≤ t ∧ (∀ j ∈ F.P, critF t x ∉ F.cJ M x j) ∧
      (critCount (F.FG.toGraphFamily.base hx one_pos) 0 t x ≤ 2 * M + F.q + 2 ∨
        critCount (F.FJ.toGraphFamily.base hx one_pos) 0 t x ≤ 2 * M + F.q + 2 ∧ ∀ k ∉ F.P, critF t x ∉ F.cJ M x k) := by
  classical
  have GJ := F.FJ.toGraphFamily
  have GG := F.FG.toGraphFamily
  set B := GG.base hx one_pos with hB
  set B' := GJ.base hx one_pos with hB'
  have hsub : ∀ n z, B'.piece n z ⊆ B.piece n z := fun n z => F.piece_sub hx n z
  have hdG : ∀ N, (x, (0 : ℂ)) ∈ famDom (sysGraph F.σ F.θ) 1 N := fun N => F.dom_sub hx (hd0 N)
  have hinj : ∀ n y, y ∈ B.domain (n + 1) → (0 : ℂ) ∉ B.piece (n + 1) y → InjOn (fc x) (B.piece (n + 1) y) := fun n y _ hy => GG.injOn_piece hx one_pos (value_mem_famDom hdG n) hy
  have hq1 : 1 ≤ F.q := F.one_lt.le
  -- the first return after the orbit has left the nest
  have hex : ∃ T, h + F.q + 1 ≤ T ∧ (fc x)^[T] 0 ∈ B.piece M 0 := by obtain ⟨T, h6, h7⟩ := hret (h + F.q + 1); exact ⟨T, h6, hsub _ _ h7⟩
  obtain ⟨T₀, ⟨hT₀, hT₀m⟩, hT₀min⟩ : ∃ T, (h + F.q + 1 ≤ T ∧ (fc x)^[T] 0 ∈ B.piece M 0) ∧ ∀ T', T' < T → ¬ (h + F.q + 1 ≤ T' ∧ (fc x)^[T'] 0 ∈ B.piece M 0) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun T' hT' => Nat.find_min hex hT'⟩
  by_cases hA : ∃ j ∈ F.P, (fc x)^[T₀] 0 ∈ F.cJ M x j
  swap
  · -- away from the rays of `P`
    push Not at hA
    refine ⟨T₀ - 1, by omega, fun j hj hmem => hA j hj ?_, Or.inl ?_⟩
    · rwa [critF_eq_iterate, Nat.sub_add_cancel (by omega)] at hmem
    · exact critCount_le_of_subset B B hdG hinj (fun _ _ => Subset.rfl) hq1 h3 h4 h5 (by omega) fun r hr1 hr2 hmem => hT₀min r (by omega) ⟨by omega, hmem⟩
  -- next to a ray of `P`: follow the orbit
  have hex' : ∃ T, T₀ ≤ T ∧ ∀ j ∈ F.P, (fc x)^[T] 0 ∉ F.cJ M x j := by
    obtain ⟨T, h6, h7⟩ := hret T₀
    refine ⟨T, h6, fun j hj h8 => h1 j hj ?_⟩
    have h9 : F.cJ M x j = B'.piece M ((fc x)^[T] 0) := GJ.corner_eq hx h8
    rw [h9]; exact B'.mem_piece_symm h7
  obtain ⟨T, ⟨hT, hTn⟩, hTmin⟩ : ∃ T, (T₀ ≤ T ∧ ∀ j ∈ F.P, (fc x)^[T] 0 ∉ F.cJ M x j) ∧ ∀ T', T' < T → ¬ (T₀ ≤ T' ∧ ∀ j ∈ F.P, (fc x)^[T'] 0 ∉ F.cJ M x j) :=
    ⟨Nat.find hex', Nat.find_spec hex', fun T' hT' => Nat.find_min hex' hT'⟩
  have hin : ∀ T', T₀ ≤ T' → T' < T → ∃ j ∈ F.P, (fc x)^[T'] 0 ∈ F.cJ M x j := fun T' h6 h7 => by
    by_contra h8; push Not at h8; exact hTmin T' h7 ⟨h6, h8⟩
  have hTlt : T₀ < T := lt_of_le_of_ne hT fun e => by obtain ⟨j, hj, h6⟩ := hA; exact hTn j hj (e ▸ h6)
  have hT1 : T - 1 + 1 = T := by omega
  have hval : critF (T - 1) x = (fc x)^[T] 0 := by rw [critF_eq_iterate, hT1]
  refine ⟨T - 1, by omega, fun j hj => by rw [hval]; exact hTn j hj, Or.inr ⟨?_, fun k hk hmem => ?_⟩⟩
  · refine critCount_le_of_subset B B' hdG hinj hsub hq1 h3 h4 h5 (by omega) fun r hr1 hr2 hmem => ?_
    rcases lt_or_ge r T₀ with h6 | h6
    · exact hT₀min r h6 ⟨by omega, hsub _ _ hmem⟩
    · obtain ⟨j, hj, h7⟩ := hin r h6 (by omega)
      refine h1 j hj ?_
      have h9 : F.cJ M x j = B'.piece M ((fc x)^[r] 0) := GJ.corner_eq hx h7
      rw [h9]; exact B'.mem_piece_symm hmem
  · rw [hval] at hmem
    obtain ⟨j, hj, h7⟩ := hin (T - 1) (by omega) (by omega)
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h2
    have h8 := mem_image_of_mem (fc x) h7
    rw [GJ.image_corner hx one_pos ⟨_, h7⟩, ← Function.iterate_succ_apply' (fc x), Nat.succ_eq_add_one, hT1] at h8
    obtain ⟨l, hl⟩ := F.hη j
    rw [← GJ.corner_congr hx hl] at h8
    exact disjoint_left.1 (h2 _ (F.mapP j hj) k hk) h8 (GJ.corner_succ_subset hx one_pos hmem)

end Frame

end

end MLC.Necklace

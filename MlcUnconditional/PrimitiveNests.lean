import MlcUnconditional.PrimitiveGraph
import MlcUnconditional.EnergyFamily

/-!
# Large primitive copies do not accumulate on a nest with a primitive level

* `rel_const`: the relation "`f_x^k(x)` is in the piece of depth `e` of `0`" does not change over a parameter piece.
* **`domainsAt_of_primitive`**: near every point of the intersection of a nest with a primitive level the prime primitive copies have the parameter domains of `EnergyFamily.lean`.
* **`finite_large_of_satellite_nests`**, **`shrinks_of_satellite_nests`**: if every nest whose levels are all satellite shrinks, only finitely many prime copies have diameter `≥ δ`, and every nest with fast levels, of any type, shrinks.

This reduces the fast part of the problem for primitive levels (Problem 4.4) to the satellite nests (Problem 4.3). Without the size estimates of Jaswal. The result on the decorations is Dudko's (arXiv:1004.0633); the proof here is by energy
and by the count of the critical returns, for the nests with a primitive level only.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

open Quadratic Dictionary MLC.Bridge

noncomputable section

/-! ## The relations over a parameter piece -/

/-- The value of the orbit in the piece of `0`, over a parameter piece. -/
theorem rel_const {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (F : GraphFamily W Γ Θ) {ρ : ℝ} (hρ : 0 < ρ) {n e k : ℕ} (hek : e + k ≤ n) {c₀ b : ℂ} (hb : b ∈ famParaPiece Γ ρ W n c₀)
    (h : critF k b ∈ famPiece Γ ρ e b 0) : critF k c₀ ∈ famPiece Γ ρ e c₀ 0 := by
  set S := famParaPiece Γ ρ W n c₀ with hS
  have hc₀ : c₀ ∈ S := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hb⟩)
  have hSc : IsPreconnected S := isPreconnected_connectedComponentIn
  have hsub : ∀ x ∈ S, x ∈ W ∧ (x, x) ∈ famDom Γ ρ n := fun x hx => connectedComponentIn_subset _ _ hx
  have hmono : ∀ x ∈ S, ∀ m ≤ n + 1, (x, (0 : ℂ)) ∈ famDom Γ ρ m := fun x hx m hm => by
    have h1 := hsub x hx
    have h2 : (0 : ℂ) ∈ (F.base h1.1 hρ).domain (n + 1) := by
      rw [PuzzleBase.domain_succ]
      show fc x 0 ∈ (F.base h1.1 hρ).domain n
      rw [show fc x 0 = x by simp [fc_eq]]; exact h1.2
    exact (antitone_nat_of_succ_le fun m => (F.base h1.1 hρ).domain_succ_subset m) hm h2
  have hval : ∀ x ∈ S, (x, critF k x) ∈ famDom Γ ρ e := fun x hx => by
    rw [critF_mem_famDom]
    have h1 := hsub x hx
    exact (antitone_nat_of_succ_le fun m => (F.base h1.1 hρ).domain_succ_subset m) hek h1.2
  have hcont : Continuous fun x : ℂ => (x, (0 : ℂ), critF k x) := continuous_id.prodMk (continuous_const.prodMk (differentiable_critF k).continuous)
  by_contra hn
  obtain ⟨x, hx, h1, h2⟩ := hSc {x | ∃ U ∈ 𝓝 x, ∀ y ∈ U, critF k y ∈ famPiece Γ ρ e y 0} {x | ∃ U ∈ 𝓝 x, ∀ y ∈ U, critF k y ∉ famPiece Γ ρ e y 0}
    (isOpen_iff_mem_nhds.2 fun x ⟨U, hU, h⟩ => by
      filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, h⟩)
    (isOpen_iff_mem_nhds.2 fun x ⟨U, hU, h⟩ => by
      filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, h⟩)
    (fun x hx => by
      by_cases hr : critF k x ∈ famPiece Γ ρ e x 0
      · exact Or.inl ⟨_, (hcont.tendsto x).eventually (F.mem_piece_eventually (hsub x hx).1 hρ hr), fun y hy => hy⟩
      · refine Or.inr ⟨_, (hcont.tendsto x).eventually (F.not_mem_piece_eventually (hsub x hx).1 hρ ?_ (hmono x hx e (by omega)) (hval x hx) hr), fun y hy => hy⟩
        exact (antitone_nat_of_succ_le fun m => (F.base (hsub x hx).1 hρ).domain_succ_subset m) (by omega : e ≤ n) (hsub x hx).2)
    ⟨b, hb, _, (hcont.tendsto b).eventually (F.mem_piece_eventually (hsub b hb).1 hρ h), fun y hy => hy⟩
    ⟨c₀, hc₀, _, (hcont.tendsto c₀).eventually (F.not_mem_piece_eventually (hsub c₀ hc₀).1 hρ
      ((antitone_nat_of_succ_le fun m => (F.base (hsub c₀ hc₀).1 hρ).domain_succ_subset m) (by omega : e ≤ n) (hsub c₀ hc₀).2) (hmono c₀ hc₀ e (by omega)) (hval c₀ hc₀) hn), fun y hy => hy⟩
  obtain ⟨U, hU, h1⟩ := h1
  obtain ⟨U', hU', h2⟩ := h2
  exact h2 x (mem_of_mem_nhds hU') (h1 x (mem_of_mem_nhds hU))

lemma critF_eq_iterate (k : ℕ) (x : ℂ) : critF k x = (fc x)^[k + 1] 0 := by
  rw [Function.iterate_succ_apply, show fc x 0 = x by simp [fc_eq]]; rfl

/-! ## The renormalizations at a point of a copy -/

/-- The period of a renormalization is the period of a word whose copy contains the point. -/
lemma exists_word {x : M} {q : ℕ} (h : Renorm (x : ℂ) q) : ∃ u : List T.P, x ∈ T.copy u ∧ T.wordPeriod u = q := by
  obtain ⟨u, y, -, h1, h2⟩ := Lit.ren_copy litRen h
  exact ⟨u, ⟨y, Subtype.ext h2⟩, h1⟩

lemma wordPeriod_append (u v : List T.P) : T.wordPeriod (u ++ v) = T.wordPeriod u * T.wordPeriod v := by
  simp [TuningData.wordPeriod, List.map_append, List.prod_append]

/-! ## One parameter -/

section one
variable {W : Set ℂ} {x : ℂ} {ρ : ℝ} {k₀ : ℕ} {σ : Fin k₀ → Fin k₀} {θ : Fin k₀ → ℝ} {A : Fin k₀ → ℂ} {E : Fin k₀ → ℝ → ℂ} {p P k : ℕ} {J : Set ℂ}

lemma value_mem_famDom {Γ : ℂ → Set ℂ} (h : ∀ N, (x, (0 : ℂ)) ∈ famDom Γ ρ N) (N : ℕ) : (x, x) ∈ famDom Γ ρ N := by
  have h1 := h (N + 1)
  unfold famDom at h1 ⊢
  simp only [mem_ofPred_eq, Function.iterate_succ_apply] at h1 ⊢
  rwa [show fc x 0 = x by simp [fc_eq]] at h1

lemma landing_iterate (h : RaySystem x σ θ E A) (n : ℕ) (i : Fin k₀) : (fc x)^[n] (A i) = A (σ^[n] i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h.fixed, Function.iterate_succ_apply']

lemma lands_of_system (hx : x ∈ MandelbrotSet) (h : RaySystem x σ θ E A) (i : Fin k₀) : Lands x (θ i) (A i) := by
  refine (h.lands i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h.eq i s (by rw [show eG x = 1 from exp_green_zero_of_mem hx]; exact hs)

/-- **The escape.** At a point of a prime copy of a large period the critical pieces have no return of a period `q ≥ 1` that is smaller than the period of the copy. -/
theorem escape (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) {x : M} (hxW : (x : ℂ) ∈ W) (hρ : 0 < ρ) (hp : 1 ≤ p) (hk₀ : 1 ≤ k₀) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k)
    (hper : ∀ i, σ^[p] i = i) (h : RaySystem (x : ℂ) σ θ E A) (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) (hdom : ∀ N, ((x : ℂ), (0 : ℂ)) ∈ famDom (sysGraph σ θ) ρ N) {M' : ℕ}
    (hM : ¬ FamTouch (sysGraph σ θ) ρ M' (x : ℂ) 0) {i : T.P} (hi : x ∈ T.copy [i]) {q : ℕ} (hq1 : 1 ≤ q) (hqi : q < T.period i) : ¬ ∀ N, (fc (x : ℂ))^[q] 0 ∈ famPiece (sysGraph σ θ) ρ N x 0 := by
  intro hq
  have hxM : (x : ℂ) ∈ MandelbrotSet := (toQ x).2
  have hl := lands_of_system hxM h
  have hrep : ∀ i, 1 < ‖deriv ((fc (x : ℂ))^[p]) (A i)‖ := fun i =>
    (h.repelling_of_mem_graph (l := 0) hp (fun i => by simpa using hper i) (z := A i) (by rw [h.graph_eq]; exact ⟨i, Or.inl rfl⟩) (h.green_alpha i)).2
  have hex : ∃ q, 1 ≤ q ∧ ∀ N, (fc (x : ℂ))^[q] 0 ∈ famPiece (sysGraph σ θ) ρ N x 0 := ⟨q, hq1, hq⟩
  obtain ⟨r, ⟨hr1, hr⟩, hmin⟩ : ∃ q, (1 ≤ q ∧ ∀ N, (fc (x : ℂ))^[q] 0 ∈ famPiece (sysGraph σ θ) ρ N x 0) ∧ ∀ j, j < q → ¬ (1 ≤ j ∧ ∀ N, (fc (x : ℂ))^[j] 0 ∈ famPiece (sysGraph σ θ) ρ N x 0) := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hrq : r ≤ q := not_lt.1 fun h' => hmin q h' ⟨hq1, hq⟩
  have hr1' : 1 < r := lt_of_le_of_ne hr1 fun h' => not_ret_one F hxW hxM hρ hp hk₀ hθ hper hl hrep hdom hM (h' ▸ hr)
  have H : Ret (x : ℂ) r k₀ p σ θ A ρ := ⟨hxM, hr1', hk₀, hp, hρ, hθ, hper, hl, hrep, htwo, hr, fun j h1 h2 => by
    by_contra h'; push Not at h'; exact hmin j h2 ⟨h1, h'⟩⟩
  obtain ⟨u, hu, hur⟩ := exists_word H.renorm
  have hw1 : T.wordPeriod [i] = T.period i := by simp [TuningData.wordPeriod]
  rcases T.prefix_or_prefix hu hi with h1 | h1
  · rcases u with _ | ⟨a, u⟩
    · simp [TuningData.wordPeriod] at hur; omega
    · have h2 := h1.length_le
      have h3 : a :: u = [i] := h1.eq_of_length (by simp at h2 ⊢; omega)
      rw [h3, hw1] at hur; omega
  · obtain ⟨u', rfl⟩ := h1
    rw [wordPeriod_append, hw1] at hur
    have : 0 < T.wordPeriod u' := Nat.pos_of_ne_zero fun h' => by rw [h', mul_zero] at hur; omega
    nlinarith

end one

/-- The words of a nest that end with a primitive letter, at a point of the intersection. -/
lemma smallSet_of_word (w : List T.P) {i : T.P} (hi : ¬ T.satellite i) {x : M} (hx : x ∈ T.copy (w ++ [i])) : ∃ J, SmallSet (x : ℂ) (T.wordPeriod (w ++ [i])) J ∧
    ∀ U V, Lit.TopQL (x : ℂ) (T.wordPeriod (w ++ [i])) U V → (0 : ℂ) ∈ HC.Kf (f (x : ℂ))^[T.wordPeriod (w ++ [i])] U → HC.Kf (f (x : ℂ))^[T.wordPeriod (w ++ [i])] U = J := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨J, h1, h2, h3, h4, h5, h6⟩ := exists_smallSet w hi y
  exact ⟨J, ⟨Annul.wordPeriod_pos _, h1.isPreconnected, h2, h3, h4, h5⟩, h6⟩

lemma mem_famDom_zero (Γ : ℂ → Set ℂ) (ρ : ℝ) (q : ℂ × ℂ) : q ∈ famDom Γ ρ 0 ↔ green_function q.1 q.2 < ρ ∧ q.2 ∉ Γ q.1 := Iff.rfl

/-- **The graphs over the copies are in one compact set.** Copies `K i` lie in the parameter pieces of their centres `x i` of all depths, and the values of the centres at the times `t i` are in pieces that do
not touch the graph. Then the graphs of `F_i` over the copies, near `c`, are in one compact subset of the moving region over `M`. -/
theorem exists_compact_graphs {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (F : InnerFamily W Γ Θ) {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} {K : ι → Set ℂ} {x : ι → ℂ} {t : ι → ℕ} {M₂ : ℕ} {c : ℂ} {s : ℝ}
    (hKM : ∀ i, K i ⊆ MandelbrotSet) (hsW : closedBall c s ⊆ W) (hxM : ∀ i, x i ∈ MandelbrotSet) (ht : ∀ i, ¬ FamTouch Γ ρ M₂ (x i) (critF (t i) (x i))) (hin : ∀ i N, K i ⊆ famParaPiece Γ ρ W N (x i)) :
    ∃ A : Set (ℂ × ℂ), IsCompact A ∧ (∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q ∈ {q : ℂ × ℂ | q.1 ∈ W ∧ q ∈ famDom Γ ρ 0}) ∧ ∀ i, ∀ w ∈ K i, dist w c < s → (w, critF (t i) w) ∈ A := by
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮 : Set (ℂ × ℂ), ∀ q, q ∈ 𝒮 ↔ ∃ i, ∃ w ∈ K i, dist w c < s ∧ q = (w, critF (t i) w) := ⟨{q | ∃ i, ∃ w ∈ K i, dist w c < s ∧ q = (w, critF (t i) w)}, fun q => Iff.rfl⟩
  have hG0 : ∀ q ∈ 𝒮, green_function q.1 q.2 = 0 := fun q hq => by
    obtain ⟨i, w, hw, -, rfl⟩ := (h𝒮 q).1 hq
    show green_function w ((fc w)^[t i] w) = 0
    rw [PuzzleBase.green_iterate, show green_function w w = 0 from greenM_eq_zero_iff.2 (hKM i hw), mul_zero]
  have hbdd : 𝒮 ⊆ closedBall c s ×ˢ closedBall (0 : ℂ) (max (48 * (1 + (‖c‖ + s))) (Real.exp 0 + 1)) := fun q hq' => by
    have h1 := hG0 q hq'
    obtain ⟨i, w, hw, hws, rfl⟩ := (h𝒮 q).1 hq'
    have h2 : w ∈ closedBall c s := mem_closedBall.2 hws.le
    refine ⟨h2, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    refine (norm_le_of_green_le w h1.le).trans (max_le_max ?_ le_rfl)
    have h3 := norm_le_of_mem_closedBall h2
    linarith
  have hclb := closure_minimal hbdd (isClosed_closedBall.prod isClosed_closedBall)
  have hclM : closure 𝒮 ⊆ Prod.fst ⁻¹' MandelbrotSet := closure_minimal (fun q hq => by obtain ⟨i, w, hw, -, rfl⟩ := (h𝒮 q).1 hq; exact hKM i hw) (isClosed_mandelbrot.preimage continuous_fst)
  have hclG : closure 𝒮 ⊆ {q | green_function q.1 q.2 = 0} := closure_minimal hG0 (isClosed_eq continuous_green_joint continuous_const)
  refine ⟨closure 𝒮, ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hclb, ?_, fun i w hw hws => subset_closure ((h𝒮 _).2 ⟨i, w, hw, hws, rfl⟩)⟩
  intro q hwu
  have h1 : q.1 ∈ MandelbrotSet := mem_preimage.1 (hclM hwu)
  have h3 : q.1 ∈ W := hsW (mem_prod.1 (hclb hwu)).1
  have h4 : green_function q.1 q.2 = 0 := mem_ofPred_eq.mp (hclG hwu)
  refine ⟨h1, h3, (mem_famDom_zero Γ ρ q).2 ⟨by rw [h4]; exact hρ, fun hΓ => ?_⟩⟩
  have hev := F.touch_eventually h3 hρ h1 (m := M₂) hΓ (by rw [h4]; positivity)
  obtain ⟨q', h5, hq'⟩ := mem_closure_iff_nhds.1 hwu _ hev
  obtain ⟨i, w', hw', -, rfl⟩ := (h𝒮 q').1 hq'
  have h6 : (w', critF (t i) w') ∈ famDom Γ ρ M₂ := critF_mem_famDom.2 (connectedComponentIn_subset _ _ (hin i (M₂ + t i) hw')).2
  exact F.not_touch_of_not_touch hρ (hxM i) (ht i) (hin i (t i + M₂) hw') (h5 h6)

set_option maxHeartbeats 1600000 in
/-- **The parameter domains near a nest with a primitive level**, for the prime primitive copies. -/
theorem domainsAt_of_primitive {l : ℕ → T.P} {n₀ : ℕ} (hprim : ¬ T.satellite (l n₀)) {c : M} (hc : c ∈ ⋂ n, T.copy (T.pre l n)) : DomainsAt {i | ¬ T.satellite i} l c := by
  have hcM : (c : ℂ) ∈ MandelbrotSet := (toQ c).2
  have hit : T.Itin c l := mem_iInter.1 hc
  -- the words of the two levels
  set v := T.pre l n₀ with hv
  set i₀ := l n₀ with hi₀
  have hpre : T.pre l (n₀ + 1) = v ++ [i₀] := by rw [T.pre_add]; simp [TuningData.pre, hv, hi₀]
  have hcw : c ∈ T.copy (v ++ [i₀]) := hpre ▸ hit (n₀ + 1)
  obtain ⟨y, hy⟩ := id hcw
  have hy' : T.comp v (T.τ i₀ y) = c := by rw [← hy, T.comp_append]; rfl
  set n := T.wordPeriod v with hn
  set P := T.wordPeriod (v ++ [i₀]) with hP
  have hPn : P = n * T.period i₀ := Prim.wordPeriod_snoc v i₀
  have hn1 : 1 ≤ n := Annul.wordPeriod_pos v
  have hnP : n < P := by rw [hPn]; have := T.two_le_period i₀; nlinarith
  have hdvd : n ∣ P := ⟨_, hPn⟩
  -- the rays at the point `α`
  obtain ⟨θ₀, m, z, hm, ⟨j, hj⟩, hne, hlz, hfix⟩ := exists_alpha_ray v (T.τ i₀ y) (one_lt_mult_of_primitive hprim y)
  rw [hy'] at hlz hfix
  let σ : Fin m → Fin m := cycSucc m
  let θ : Fin m → ℝ := cycAngle θ₀ m
  let A : Fin m → ℂ := fun i => (fc (c : ℂ))^[(i : ℕ)] z
  have hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k := cycAngle_succ hj
  have hper : ∀ i, σ^[m] i = i := cycSucc_period
  have hl : ∀ i, Lands (c : ℂ) (θ i) (A i) := fun i => hlz.iterate hcM i
  have hland : ∀ N i, (fc (c : ℂ))^[N] (A i) = A (σ^[N] i) := iterate_land_of_lands hcM hθ hl
  have hrepAll := (Fbr.mcM81 (renPeriods_infinite hit)).1
  have hrep : ∀ i, 1 < ‖deriv ((fc (c : ℂ))^[m]) (A i)‖ := fun i => hrepAll m (by omega) _ (by rw [← Dictionary.f_eq] at *; exact (hland m i).trans (by rw [hper]))
  have hAn : ∀ i, (fc (c : ℂ))^[n] (A i) = A i := fun i => by
    show (fc (c : ℂ))^[n] ((fc (c : ℂ))^[(i : ℕ)] z) = (fc (c : ℂ))^[(i : ℕ)] z
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix]
  have hang : ∀ N i, ∃ k : ℤ, θ (σ^[N] i) = 2 ^ N * θ i + k := fun N i => by
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ := hθ (σ^[N] i)
      exact ⟨2 * k + k', by rw [Function.iterate_succ_apply', hk', hk]; push_cast; ring⟩
  have hne' : ∀ i, ∀ k : ℤ, θ (σ^[n] i) ≠ θ i + k := fun i k hk => by
    obtain ⟨k', hk'⟩ := hang n i
    have h1 : (2 : ℝ) ^ n * θ i = θ i + ((k - k' : ℤ) : ℝ) := by push_cast; linarith
    have h2 : (2 : ℝ) ^ m = 2 ^ (m - i : ℕ) * 2 ^ (i : ℕ) := by rw [← pow_add, Nat.sub_add_cancel i.2.le]
    have h3 : θ i = 2 ^ (i : ℕ) * θ₀ := rfl
    refine hne (2 ^ (m - i : ℕ) * (k - k') + j - 2 ^ n * j) ?_
    have h4 : (2 : ℝ) ^ (m - i : ℕ) * θ i = θ₀ + j := by rw [h3, ← mul_assoc, ← h2, hj]
    have h5 : (2 : ℝ) ^ n * (2 ^ (m - i : ℕ) * θ i) = 2 ^ (m - i : ℕ) * θ i + 2 ^ (m - i : ℕ) * ((k - k' : ℤ) : ℝ) := by
      rw [mul_left_comm, h1]; ring
    rw [h4] at h5
    push_cast at h5 ⊢
    linarith
  have htwo : ∀ i, σ^[m] i = i → ∃ j, σ^[m] j = j ∧ A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k := fun i _ => ⟨σ^[n] i, hper _, by rw [← hland, hAn], hne' i⟩
  have hρ : (0 : ℝ) < 1 := one_pos
  -- the small sets at `c`
  obtain ⟨J, S, hK⟩ := smallSet_of_word v hprim hcw
  have hPn' : ¬ P ∣ n := fun h => absurd (Nat.le_of_dvd hn1 h) (by omega)
  have h₀ := exists_raySystem hcM hθ hl hm hrep
  have hdom0 : ∀ N, ((c : ℂ), (0 : ℂ)) ∈ famDom (sysGraph σ θ) 1 N := fun N => S.subset_domain h₀ hρ hPn' hAn N S.zero
  have hcA : ∀ i, σ^[m] i = i → ∀ n ≤ 0, (fc (c : ℂ))^[n] c ≠ A i := fun i _ n hn0 e => by
    obtain rfl : n = 0 := by omega
    have h1 : (c : ℂ) ∉ sysGraph σ θ c := by simpa using (value_mem_famDom hdom0 0).2
    exact h1 (by rw [h₀.graph_eq]; exact ⟨i, Or.inl e⟩)
  obtain ⟨W, Y, hWo, -, hcW, hYf, hcl, hYM, -, hWr, hsys⟩ := exists_domain_of_preperiodic (l := 0) hcM hθ hm (fun i => by simpa using hper i) hl (fun i _ => hrep i) hcA htwo
  have F : InnerFamily W (sysGraph σ θ) (SysAngle θ) := raySystemInner hWo hsys (h₀.saturated_of_periodic hm hper)
  have G := F.toGraphFamily
  -- the landing points of the nearby parameters
  have hsysn : ∀ x ∈ W, ∃ E A', RaySystem x σ θ E A' ∧ (∀ i, (fc x)^[n] (A' i) = A' i) ∧ (∀ i, (fc x)^[m] (A' i) = A' i) ∧ ∀ i, ∃ j, A' j = A' i ∧ ∀ k : ℤ, θ j ≠ θ i + k := fun x hx => by
    obtain ⟨E, A', h, h'⟩ := hsys x hx
    have h1 : ∀ i, A' (σ^[n] i) = A' i := fun i => (h' _ _).2 (by rw [← hland, hAn])
    exact ⟨E, A', h, fun i => by rw [landing_iterate h, h1], fun i => by rw [landing_iterate h, hper], fun i => ⟨σ^[n] i, h1 i, hne' i⟩⟩
  have hm1 : 1 ≤ m := hm
  -- the critical pieces do not touch the graph
  have hren : ∀ q, 1 < q → Renorm (c : ℂ) q → q ∣ n ∨ P ≤ q := fun q _ h => by
    obtain ⟨u, hu, rfl⟩ := exists_word h
    rcases T.prefix_or_prefix hu hcw with h1 | ⟨u', h1⟩
    · rcases List.prefix_concat_iff.1 h1 with h2 | ⟨u', h2⟩
      · right; rw [h2]
      · left; exact ⟨T.wordPeriod u', by rw [← wordPeriod_append, h2]⟩
    · right
      refine Nat.le_of_dvd (Annul.wordPeriod_pos u) ⟨T.wordPeriod u', ?_⟩
      rw [← h1, wordPeriod_append]
  obtain ⟨M₁, hM₁, hMt⟩ := not_touch F hcW hcM hρ hm1 hm1 hθ hper hl hrep S hn1 hnP hdvd hAn hne' hren hK
  -- the first return
  have hretP : ∀ N, (fc (c : ℂ))^[P] 0 ∈ (G.base hcW hρ).piece N 0 := fun N => S.subset_piece h₀ hρ hPn' hAn N (S.maps S.zero)
  have hex : ∃ q, 1 ≤ q ∧ ∀ N, (fc (c : ℂ))^[q] 0 ∈ (G.base hcW hρ).piece N 0 := ⟨P, S.pos, hretP⟩
  obtain ⟨q, ⟨hq1, hq⟩, hmin⟩ : ∃ q, (1 ≤ q ∧ ∀ N, (fc (c : ℂ))^[q] 0 ∈ (G.base hcW hρ).piece N 0) ∧ ∀ j, j < q → ¬ (1 ≤ j ∧ ∀ N, (fc (c : ℂ))^[j] 0 ∈ (G.base hcW hρ).piece N 0) := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hqP : q ∣ P := ret_dvd (G.base hcW hρ) hdom0 hq1 hq (fun j h1 h2 h3 => hmin j h2 ⟨h1, h3⟩) hretP
  have hqle : q ≤ P := Nat.le_of_dvd S.pos hqP
  -- one depth that separates the other points
  obtain ⟨M₂, hM₂, hsep⟩ : ∃ M₂, M₁ ≤ M₂ ∧ ∀ r, 0 < r → r < q → (fc (c : ℂ))^[r] 0 ∉ (G.base hcW hρ).piece M₂ 0 := by
    have h1 : ∀ r, ∃ N, 0 < r → r < q → (fc (c : ℂ))^[r] 0 ∉ (G.base hcW hρ).piece N 0 := fun r => by
      by_cases h : 0 < r ∧ r < q
      · by_contra h2
        push Not at h2
        exact hmin r h.2 ⟨h.1, fun N => (h2 N).2.2⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose g hg using h1
    refine ⟨max M₁ ((Finset.range q).sup g), le_max_left _ _, fun r h1 h2 h3 => hg r h1 h2 ((G.base hcW hρ).mem_piece_of_le ?_ h3)⟩
    exact (Finset.le_sup (f := g) (Finset.mem_range.2 h2)).trans (le_max_right _ _)
  have hM₂1 : 1 ≤ M₂ := hM₁.trans hM₂
  have hMt₂ : ¬ FamTouch (sysGraph σ θ) 1 M₂ (c : ℂ) 0 := fun ⟨g, h1, h2, h3⟩ => hMt ⟨g, closure_mono ((G.base hcW hρ).piece_anti hM₂ (hdom0 _)) h1, h2, h3.trans_le (by
    exact div_le_div_of_nonneg_left hρ.le (by positivity) (pow_le_pow_right₀ one_le_two hM₂))⟩
  have hMc : ¬ FamTouch (sysGraph σ θ) 1 M₂ (c : ℂ) (critF (q - 1) c) := fun h => by
    refine hMt₂ (InnerFamily.famTouch_congr ?_ h)
    rw [critF_eq_iterate, Nat.sub_add_cancel hq1]; exact hq M₂
  -- what holds near `c`
  have hit0 : ∀ r : ℕ, Continuous fun x : ℂ => (x, (0 : ℂ), (fc x)^[r] 0) := fun r =>
    continuous_id.prodMk (continuous_const.prodMk ((continuous_iterate_joint r).comp (continuous_id.prodMk continuous_const)))
  have hnear : ∀ᶠ x in 𝓝 (c : ℂ), x ∈ W ∧ x ∈ famParaPiece (sysGraph σ θ) 1 W (q - 1 + M₂) (c : ℂ) ∧ (fc x)^[q] 0 ∈ famPiece (sysGraph σ θ) 1 (M₂ + P) x 0 ∧
      ∀ r ∈ Finset.range q, 0 < r → (fc x)^[r] 0 ∉ famPiece (sysGraph σ θ) 1 M₂ x 0 := by
    have e1 : ∀ᶠ x in 𝓝 (c : ℂ), x ∈ W := hWo.mem_nhds hcW
    have e2 : ∀ᶠ x in 𝓝 (c : ℂ), x ∈ famParaPiece (sysGraph σ θ) 1 W (q - 1 + M₂) (c : ℂ) := (G.isOpen_famParaPiece _).mem_nhds (mem_connectedComponentIn ⟨hcW, value_mem_famDom hdom0 _⟩)
    refine e1.and (e2.and
      ((((hit0 q).tendsto (c : ℂ)).eventually (G.mem_piece_eventually hcW hρ (hq (M₂ + P)))).and ((Filter.eventually_all_finset _).2 fun r hr => ?_)))
    by_cases h0 : 0 < r
    · have h1 := G.not_mem_piece_eventually hcW hρ (n := M₂) (value_mem_famDom hdom0 _) (hdom0 M₂) (orbit_mem_domain (G.base hcW hρ) hdom0 r M₂) (hsep r h0 (Finset.mem_range.1 hr))
      exact (((hit0 r).tendsto (c : ℂ)).eventually h1).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => absurd h h0
  obtain ⟨s, hs, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  have hntx : ∀ x ∈ closedBall (c : ℂ) s, ¬ FamTouch (sysGraph σ θ) 1 M₂ x 0 := fun x hx h => by
    obtain ⟨h1, h2, h3, -⟩ := hball hx
    refine F.not_touch_of_not_touch hρ hcM hMc h2 (InnerFamily.famTouch_congr ?_ h)
    rw [critF_eq_iterate, Nat.sub_add_cancel hq1]
    exact (G.base h1 hρ).mem_piece_symm ((G.base h1 hρ).mem_piece_of_le (by omega) h3)
  -- the copies that are left out
  set J₀ : Set T.P := {i | T.period i ≤ max m P} ∪ {i | (Subtype.val '' T.copy [i] ∩ Y).Nonempty} with hJ₀
  have hJf : J₀.Finite := by
    refine Set.Finite.union ?_ ?_
    · refine ((Finset.range (max m P + 1)).finite_toSet.biUnion (t := fun k => {i : T.P | T.period i = k}) fun k _ => finite_period k).subset fun i hi => ?_
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) rfl
    · classical
      refine Set.Finite.of_injOn (f := fun i : T.P => if h : (Subtype.val '' T.copy [i] ∩ Y).Nonempty then h.some else 0) (t := Y) (fun i hi => ?_) (fun i hi j hj e => ?_) hYf
      · have hi' : (Subtype.val '' T.copy [i] ∩ Y).Nonempty := hi
        simp only [dite_eq_left hi']; exact hi'.some_mem.2
      · have hi' : (Subtype.val '' T.copy [i] ∩ Y).Nonempty := hi
        have hj' : (Subtype.val '' T.copy [j] ∩ Y).Nonempty := hj
        simp only [dite_eq_left hi', dite_eq_left hj'] at e
        by_contra hij
        obtain ⟨a, ⟨a', ha'⟩, ha⟩ := hi'.some_mem.1
        obtain ⟨b, ⟨b', hb'⟩, hb⟩ := hj'.some_mem.1
        have hab : a = b := Subtype.ext (by rw [ha, hb, e])
        exact disjoint_left.1 (T.disj i j hij) ⟨a', ha'⟩ ⟨b', hb'.trans hab.symm⟩
  -- a copy that is not left out is in `W`, and is not cut
  have hat : ∀ i, ¬ T.satellite i → i ∉ J₀ → ∀ x ∈ T.copy [i], (x : ℂ) ∈ W → (∀ N, ((x : ℂ), (0 : ℂ)) ∈ famDom (sysGraph σ θ) 1 N) ∧
      ∀ k N, (fc (x : ℂ))^[T.period i * k] 0 ∈ famPiece (sysGraph σ θ) 1 N x 0 := fun i hi hiJ x hx hxW => by
    obtain ⟨J', S', -⟩ := smallSet_of_word [] hi (x := x) (by simpa using hx)
    have hw1 : T.wordPeriod ([] ++ [i]) = T.period i := by simp [TuningData.wordPeriod]
    rw [hw1] at S'
    have hpi : max m P < T.period i := not_le.1 fun h => hiJ (Or.inl h)
    obtain ⟨E, A', h, -, h2, -⟩ := hsysn x hxW
    have hd : ¬ T.period i ∣ m := fun h => absurd (Nat.le_of_dvd (by omega) h) (by have := le_max_left m P; omega)
    exact ⟨fun N => S'.subset_domain h hρ hd h2 N S'.zero, fun k N => S'.subset_piece h hρ hd h2 N (S'.iterate_mem k)⟩
  have hKW : ∀ i, i ∉ J₀ → (T.copy [i] ∩ ball c s).Nonempty → Subtype.val '' T.copy [i] ⊆ W := fun i hiJ ⟨x, hx, hxs⟩ => by
    have hKc : IsPreconnected (Subtype.val '' T.copy [i]) := (isPreconnected_copy [i]).image _ continuous_subtype_val.continuousOn
    refine hKc.subset_of_closure_inter_subset hWo ⟨x, ⟨x, hx, rfl⟩, (hball (ball_subset_closedBall hxs)).1⟩ ?_
    rintro _ ⟨hw, ⟨w, hwi, rfl⟩⟩
    rcases hcl ⟨hw, (toQ w).2⟩ with h | h
    · exact h
    · exact absurd (Or.inr ⟨w, ⟨w, hwi, rfl⟩, h⟩) hiJ
  -- the data of one copy
  have hdata : ∀ i, ¬ T.satellite i → i ∉ J₀ → (T.copy [i] ∩ ball c s).Nonempty → ∃ x ∈ T.copy [i], ∃ (hxW : (x : ℂ) ∈ W) (h t : ℕ), (∀ N, ((x : ℂ), (x : ℂ)) ∈ famDom (sysGraph σ θ) 1 N) ∧
      M₂ + P ≤ h ∧ (fc (x : ℂ))^[q] 0 ∉ famPiece (sysGraph σ θ) 1 (h + 1) x 0 ∧ (fc (x : ℂ))^[q] 0 ∈ famPiece (sysGraph σ θ) 1 h x 0 ∧ h + q ≤ t ∧
      ¬ FamTouch (sysGraph σ θ) 1 M₂ (x : ℂ) (critF t x) ∧ critCount (G.base hxW hρ) 0 t x ≤ 2 * M₂ + q + 2 ∧
      (∀ d, M₂ ≤ d → h + q = d + P → critF (P - 1) x ∉ famPiece (sysGraph σ θ) 1 (d + 1) x 0) := by
    intro i hi hiJ hiB
    have hW := hKW i hiJ hiB
    obtain ⟨x, hx, hxs⟩ := hiB
    have hxB : (x : ℂ) ∈ closedBall (c : ℂ) s := ball_subset_closedBall hxs
    have hxW : (x : ℂ) ∈ W := hW ⟨x, hx, rfl⟩
    obtain ⟨hd0, hret⟩ := hat i hi hiJ x hx hxW
    obtain ⟨-, -, hx3, hx4⟩ := hball hxB
    have hnt := hntx _ hxB
    have hpi : max m P < T.period i := not_le.1 fun h => hiJ (Or.inl h)
    have hPi : P < T.period i := (le_max_right _ _).trans_lt hpi
    set B := G.base hxW hρ with hB
    have hinj : ∀ n y, y ∈ B.domain (n + 1) → (0 : ℂ) ∉ B.piece (n + 1) y → InjOn (fc (x : ℂ)) (B.piece (n + 1) y) := fun n y _ hy => G.injOn_piece hxW hρ (value_mem_famDom hd0 n) hy
    have hr : ∀ r, 0 < r → r < q → (fc (x : ℂ))^[r] 0 ∉ B.piece M₂ 0 := fun r h1 h2 => hx4 r (Finset.mem_range.2 h2) h1
    -- the depth at which the orbit leaves the nest
    obtain ⟨E, A', hsx, -, -, h2x⟩ := hsysn x hxW
    have hesc := escape F hxW hρ hm1 hm1 hθ hper hsx h2x hd0 hnt hx hq1 (hqle.trans_lt hPi)
    push Not at hesc
    obtain ⟨h, hh1, hh2, hh3⟩ : ∃ h, M₂ + P ≤ h ∧ (fc (x : ℂ))^[q] 0 ∉ B.piece (h + 1) 0 ∧ (fc (x : ℂ))^[q] 0 ∈ B.piece h 0 := by
      classical
      have hf := Nat.find_spec hesc
      have hgt : M₂ + P < Nat.find hesc := by
        by_contra hle
        exact hf (B.mem_piece_of_le (not_lt.1 hle) hx3)
      refine ⟨Nat.find hesc - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hf, ?_⟩
      exact not_not.1 (Nat.find_min hesc (m := Nat.find hesc - 1) (by omega))
    -- the time
    have htime : ∃ t, h + q ≤ t ∧ ¬ FamTouch (sysGraph σ θ) 1 M₂ (x : ℂ) (critF t x) := by
      have hpos : 0 < T.period i := by omega
      refine ⟨T.period i * (h + q + 1) - 1, ?_, fun ht => hnt (InnerFamily.famTouch_congr ?_ ht)⟩
      · have : h + q + 1 ≤ T.period i * (h + q + 1) := Nat.le_mul_of_pos_left _ hpos
        omega
      · rw [critF_eq_iterate, Nat.sub_add_cancel (Nat.mul_pos hpos (by omega))]; exact hret _ _
    obtain ⟨t, ⟨ht1, ht2⟩, htmin⟩ : ∃ t, (h + q ≤ t ∧ ¬ FamTouch (sysGraph σ θ) 1 M₂ (x : ℂ) (critF t x)) ∧ ∀ t', t' < t → ¬ (h + q ≤ t' ∧ ¬ FamTouch (sysGraph σ θ) 1 M₂ (x : ℂ) (critF t' x)) := by
      classical
      exact ⟨Nat.find htime, Nat.find_spec htime, fun j hj => Nat.find_min htime hj⟩
    refine ⟨x, hx, hxW, h, t, value_mem_famDom hd0, hh1, hh2, hh3, ht1, ht2, ?_, fun d hd1 hd2 hmem => ?_⟩
    · refine critCount_le B hd0 hinj hq1 hr hh3 hh2 (by omega) fun r hr1 hr2 hmem => ?_
      have h1 := htmin (r - 1) (by omega)
      push Not at h1
      have h2 := h1 (by omega)
      rw [critF_eq_iterate, Nat.sub_add_cancel (by omega)] at h2
      exact hnt (InnerFamily.famTouch_congr hmem h2)
    · obtain ⟨k, hk⟩ := hqP
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by rcases k with _ | k; · simp at hk; omega
                                                       · rfl⟩
      have hdh : d + k * q = h := by rw [hk, Nat.mul_succ, mul_comm q k] at hd2; omega
      have hP1 : P - 1 + 1 = P := Nat.sub_add_cancel S.pos
      rw [critF_eq_iterate, hP1, hk, mul_comm] at hmem
      exact (not_mem_multiple B hd0 hinj hq1 hr k d hd1 (by rw [hdh]; exact hh3) (by rw [hdh]; exact hh2)).2 hmem
  -- the family
  refine ⟨s, hs, ball c s, ball_mem_nhds c hs, J₀, hJf, ?_⟩
  choose! x hx hxW h t hxd hh1 hh2 hh3 ht1 ht2 hcount hPx using fun i : {i // i ∈ {i | ¬ T.satellite i} ∧ i ∉ J₀ ∧ (T.copy [i] ∩ ball c s).Nonempty} => hdata i.1 i.2.1 i.2.2.1 i.2.2.2
  have hfam := paraFamily_of_pieces (N := 0) (B := 2 * M₂ + q + 2) G hWr hρ (x := fun i => (x i : ℂ)) (τ := t) (fun i => (toQ (x i)).2) hxW hxd hcount
  -- the whole copy is in the parameter piece
  have hin : ∀ i N, ∀ w ∈ T.copy [i.1], (w : ℂ) ∈ famParaPiece (sysGraph σ θ) 1 W N (x i) := fun i N w hw => by
    have hKc : IsPreconnected (Subtype.val '' T.copy [i.1]) := (isPreconnected_copy [i.1]).image _ continuous_subtype_val.continuousOn
    refine hKc.subset_connectedComponentIn ⟨x i, hx i, rfl⟩ ?_ ⟨w, hw, rfl⟩
    rintro _ ⟨w', hw', rfl⟩
    have h1 := hKW i.1 i.2.2.1 i.2.2.2 ⟨w', hw', rfl⟩
    exact ⟨h1, value_mem_famDom (hat i.1 i.2.1 i.2.2.1 w' hw' h1).1 N⟩
  -- the compact set
  obtain ⟨A₀, hA₀, hA₀T, hA₀g⟩ := exists_compact_graphs F hρ (s := s) (c := (c : ℂ)) (ι := {i // i ∈ {i | ¬ T.satellite i} ∧ i ∉ J₀ ∧ (T.copy [i] ∩ ball c s).Nonempty})
    (K := fun i => Subtype.val '' T.copy [i.1]) (x := fun i => (x i : ℂ)) (t := t) (M₂ := M₂) (by rintro i _ ⟨w, -, rfl⟩; exact (toQ w).2) (fun w hw => (hball hw).1) (fun i => (toQ (x i)).2) ht2
    (by rintro i N _ ⟨w, hw, rfl⟩; exact hin i N w hw)
  refine ⟨{q | q.1 ∈ W ∧ q ∈ famDom (sysGraph σ θ) 1 0}, fun i => famParaPiece (sysGraph σ θ) 1 W (0 + t i) (x i), t, 2 ^ (2 * M₂ + q + 2), A₀, hfam, hA₀, hA₀T,
    fun i w hw hws => ⟨hin i (0 + t i) w hw, hA₀g i w ⟨w, hw, rfl⟩ hws⟩, fun i a ha has hmem => ?_⟩
  · -- the intersection of the nest is not in the domains
    have haB : (a : ℂ) ∈ closedBall (c : ℂ) s := mem_closedBall.2 has.le
    have haW := (hball haB).1
    obtain ⟨Ja, Sa, -⟩ := smallSet_of_word v hprim (x := a) (hpre ▸ mem_iInter.1 ha (n₀ + 1))
    obtain ⟨E, A', hsa, h2, -, -⟩ := hsysn a haW
    obtain ⟨d, hd⟩ : ∃ d, h i + q = d + P := ⟨h i + q - P, by have := hh1 i; omega⟩
    refine hPx i d (by have := hh1 i; omega) hd (rel_const G hρ (n := 0 + t i) ?_ hmem ?_)
    · have := ht1 i; have := S.pos; omega
    · rw [critF_eq_iterate, Nat.sub_add_cancel S.pos]
      exact Sa.subset_piece hsa hρ hPn' h2 _ (Sa.maps Sa.zero)

/-! ## The theorem -/

/-- **Large primitive copies do not accumulate on a nest with a primitive level.** If infinitely many prime primitive copies have diameter `≥ δ`, there is a nest whose levels are all satellite and whose
intersection has diameter `≥ δ`. -/
theorem exists_satellite_nest {δ : ℝ} (hδ : 0 < δ) (h : {i : T.P | ¬ T.satellite i ∧ δ ≤ diam (T.copy [i])}.Infinite) :
    ∃ l : ℕ → T.P, (∀ n, T.satellite (l n)) ∧ ¬ Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  by_contra hcon
  push Not at hcon
  have hS : Separated {i | ¬ T.satellite i} := separated_of_domains fun l hl c hc => by
    obtain ⟨n, hn⟩ : ∃ n, ¬ T.satellite (l n) := by
      by_contra h'
      push Not at h'
      exact hl (hcon l h')
    exact domainsAt_of_primitive hn hc
  exact h (finite_large_of_separated hS hδ)

/-- **If the satellite nests shrink, only finitely many prime copies are large**, of any type. -/
theorem finite_large_of_satellite_nests (h : ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    {i : T.P | δ ≤ diam (T.copy [i])}.Finite := by
  have h1 : {i : T.P | ¬ T.satellite i ∧ δ ≤ diam (T.copy [i])}.Finite := by
    by_contra h'
    obtain ⟨l, h2, h3⟩ := exists_satellite_nest hδ h'
    exact h3 (h l h2)
  -- the satellite copies have diameter at most `9 / q`
  obtain ⟨Q, hQ⟩ := exists_nat_gt (9 / δ)
  have h2 : {i : T.P | T.satellite i ∧ δ ≤ diam (T.copy [i])}.Finite := by
    refine ((Finset.range (Q + 1)).finite_toSet.biUnion (t := fun k => {i : T.P | T.period i = k}) fun k _ => finite_period k).subset fun i hi => ?_
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))) rfl
    have hq : (0 : ℝ) < T.period i := by have := T.two_le_period i; exact_mod_cast (by omega : 0 < T.period i)
    have h3 := hi.2.trans (diam_satellite_le hi.1)
    rw [le_div_iff₀ hq] at h3
    rw [div_lt_iff₀ hδ] at hQ
    have h4 : (T.period i : ℝ) < Q := by nlinarith
    exact_mod_cast h4.le
  refine (h1.union h2).subset fun i hi => ?_
  by_cases h3 : T.satellite i
  · exact Or.inr ⟨h3, hi⟩
  · exact Or.inl ⟨h3, hi⟩

/-- **If the satellite nests shrink, all nests with fast levels shrink**, with levels of any type: there is a function `Q` such that a nest shrinks if for every `k` it has a level whose period is at least
`Q (the levels before) k`. So the fast part of the problem for the primitive levels (Problem 4.4) follows from the satellite nests (Problem 4.3). -/
theorem shrinks_of_satellite_nests (h : ∀ l : ℕ → T.P, (∀ n, T.satellite (l n)) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0)) :
    ∃ Q : List T.P → ℕ → ℕ, ∀ l : ℕ → T.P, (∀ k, ∃ m, Q (T.pre l m) k ≤ T.period (l m)) → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  obtain ⟨Q, hQ⟩ := shrinks_of_finite_large (S := univ) fun δ hδ => by simpa using finite_large_of_satellite_nests h hδ
  exact ⟨Q, fun l hl => hQ l fun k => (hl k).imp fun m hm => ⟨mem_univ _, hm⟩⟩

end

end MLC.Necklace
